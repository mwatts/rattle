#!/usr/bin/env python3
"""1,000-step full-stack crash/compaction deterministic simulation test for rattle_db."""

import random
import subprocess
import sys


class RefDB:
    def __init__(self):
        self.mem = {}
        self.runs = []  # [(run_id, level, dict)]
        self.next_id = 1
        self.snap = []  # strictly descending [(ts, val)]

    def put(self, k: int, v: int):
        self.mem[k] = v

    def get(self, k: int):
        if k in self.mem:
            return self.mem[k]
        for _, _, d in reversed(self.runs):
            if k in d:
                return d[k]
        return None

    def flush(self):
        if not self.mem:
            return None
        rid = self.next_id
        self.next_id += 1
        self.runs.append((rid, 0, dict(self.mem)))
        self.mem.clear()
        return rid

    def compact(self):
        if len(self.runs) < 2:
            return None
        _, _, newer = self.runs.pop()
        _, _, older = self.runs.pop()
        merged = dict(older)
        merged.update(newer)
        mid = self.next_id
        self.next_id += 1
        self.runs.append((mid, 1, merged))
        return mid

    def live_manifest_str(self) -> str:
        parts = [f"LIVE {len(self.runs)}"]
        for rid, lvl, _ in self.runs:
            parts.append(f"{rid}:{lvl}")
        return " ".join(parts)

    def snap_put(self, ts: int, val: int):
        out = []
        inserted = False
        for t, v in self.snap:
            if not inserted and t < ts:
                out.append((ts, val))
                out.append((t, v))
                inserted = True
            elif not inserted and t == ts:
                out.append((ts, val))
                inserted = True
            else:
                out.append((t, v))
        if not inserted:
            out.append((ts, val))
        self.snap = out

    def snap_read(self, read_ts: int):
        for t, v in self.snap:
            if t <= read_ts:
                return v
        return None

    def snap_gc(self, min_ts: int):
        out = []
        for t, v in self.snap:
            out.append((t, v))
            if t <= min_ts:
                break
        self.snap = out


def run_dst(cli_path: str, steps: int = 1000, seed: int = 20261219):
    rng = random.Random(seed)
    ref = RefDB()
    counts = {
        "put": 0,
        "get": 0,
        "flush": 0,
        "compact": 0,
        "recover": 0,
        "snap_put": 0,
        "snap_read": 0,
        "snap_gc": 0,
    }

    proc = subprocess.Popen(
        [cli_path],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )

    def send(cmd: str) -> str:
        assert proc.stdin is not None and proc.stdout is not None
        proc.stdin.write(cmd + "\n")
        proc.stdin.flush()
        line = proc.stdout.readline()
        if not line:
            stderr = proc.stderr.read() if proc.stderr else ""
            raise RuntimeError(f"CLI exited early on {cmd!r}: {stderr}")
        return line.strip()

    try:
        for step in range(steps):
            op = rng.choices(
                ["put", "get", "flush", "compact", "recover", "snap_put", "snap_read", "snap_gc"],
                weights=[30, 25, 10, 8, 5, 10, 7, 5],
            )[0]

            if op == "put":
                k = rng.randint(1, 30)
                v = rng.randint(1, 100000)
                ref.put(k, v)
                assert send(f"PUT {k} {v}") == "OK", f"step {step}: PUT failed"
                # Immediate db_get_after_put check.
                assert send(f"GET {k}") == f"VAL {v}", f"step {step}: db_get_after_put({k}) mismatch"
                counts["put"] += 1
            elif op == "get":
                k = rng.randint(1, 35)
                expected = ref.get(k)
                want = f"VAL {expected}" if expected is not None else "NONE"
                got = send(f"GET {k}")
                assert got == want, f"step {step}: GET {k} got {got!r}, want {want!r}"
                counts["get"] += 1
            elif op == "flush":
                before = {k: ref.get(k) for k in range(1, 31)}
                rid = ref.flush()
                got = send("FLUSH")
                if rid is None:
                    assert got == "EMPTY", f"step {step}: FLUSH expected EMPTY, got {got!r}"
                else:
                    want = f"FLUSHED {rid} RUNS {len(ref.runs)}"
                    assert got == want, f"step {step}: FLUSH got {got!r}, want {want!r}"
                    # Check db_flush_preserves_reads for a sample of keys.
                    for k in rng.sample(range(1, 31), 5):
                        ew = f"VAL {before[k]}" if before[k] is not None else "NONE"
                        assert send(f"GET {k}") == ew, f"step {step}: flush changed GET {k}"
                counts["flush"] += 1
            elif op == "compact":
                before = {k: ref.get(k) for k in range(1, 31)}
                mid = ref.compact()
                got = send("COMPACT")
                if mid is None:
                    assert got == "SKIP", f"step {step}: COMPACT expected SKIP, got {got!r}"
                else:
                    want = f"COMPACTED {mid} RUNS {len(ref.runs)}"
                    assert got == want, f"step {step}: COMPACT got {got!r}, want {want!r}"
                    # Check db_compact_preserves_reads for a sample of keys.
                    for k in rng.sample(range(1, 31), 5):
                        ew = f"VAL {before[k]}" if before[k] is not None else "NONE"
                        assert send(f"GET {k}") == ew, f"step {step}: compact changed GET {k}"
                counts["compact"] += 1
            elif op == "recover":
                got = send("RECOVER")
                want = ref.live_manifest_str()
                assert got == want, f"step {step}: RECOVER got {got!r}, want {want!r}"
                counts["recover"] += 1
            elif op == "snap_put":
                ts = rng.randint(1, 40)
                val = rng.randint(1, 10000)
                ref.snap_put(ts, val)
                assert send(f"SNAP_PUT {ts} {val}") == "OK"
                assert send(f"SNAP_READ {ts}") == f"VAL {val}"
                counts["snap_put"] += 1
            elif op == "snap_read":
                read_ts = rng.randint(0, 45)
                expected = ref.snap_read(read_ts)
                want = f"VAL {expected}" if expected is not None else "NONE"
                assert send(f"SNAP_READ {read_ts}") == want
                counts["snap_read"] += 1
            else:
                min_ts = rng.randint(0, 42)
                before = {t: ref.snap_read(t) for t in range(min_ts, 46)}
                ref.snap_gc(min_ts)
                assert send(f"SNAP_GC {min_ts}") == "OK"
                for t, expected in before.items():
                    want = f"VAL {expected}" if expected is not None else "NONE"
                    assert send(f"SNAP_READ {t}") == want
                counts["snap_gc"] += 1

        # Final recovery check against manifest WAL.
        got = send("RECOVER")
        want = ref.live_manifest_str()
        assert got == want, f"final RECOVER got {got!r}, want {want!r}"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"db_dst OK: {steps} steps passed "
        f"(put={counts['put']}, get={counts['get']}, flush={counts['flush']}, "
        f"compact={counts['compact']}, recover={counts['recover']}, "
        f"snap_put={counts['snap_put']}, snap_read={counts['snap_read']}, "
        f"snap_gc={counts['snap_gc']}, final_runs={len(ref.runs)})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-db_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
