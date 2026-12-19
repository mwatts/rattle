#!/usr/bin/env python3
"""500-step randomized deterministic simulation test for rattle_mvcc."""

import random
import subprocess
import sys


class RefMVCC:
    def __init__(self):
        self.chain = []  # strictly descending [(ts, val), ...]

    def put(self, ts: int, val: int):
        out = []
        inserted = False
        for t, v in self.chain:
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
        self.chain = out

    def read(self, read_ts: int):
        for t, v in self.chain:
            if t <= read_ts:
                return v
        return None

    def gc(self, min_active_ts: int):
        out = []
        for t, v in self.chain:
            out.append((t, v))
            if t <= min_active_ts:
                break
        self.chain = out

    def dump(self) -> str:
        parts = [f"LEN {len(self.chain)}"]
        for t, v in self.chain:
            parts.append(f"{t}:{v}")
        return " ".join(parts)


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    ref = RefMVCC()
    counts = {"put": 0, "read": 0, "gc": 0, "gc_checks": 0}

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
            op = rng.choices(["put", "read", "gc"], weights=[45, 35, 20])[0]
            if op == "put":
                ts = rng.randint(1, 40)
                val = rng.randint(1, 10000)
                ref.put(ts, val)
                got = send(f"PUT {ts} {val}")
                assert got == "OK", f"step {step}: PUT expected OK, got {got!r}"
                # Verify read_after_write_ts immediately.
                r_got = send(f"READ {ts}")
                assert r_got == f"VAL {val}", f"step {step}: read_after_write_ts({ts}) expected VAL {val}, got {r_got!r}"
                counts["put"] += 1
            elif op == "read":
                read_ts = rng.randint(0, 45)
                expected = ref.read(read_ts)
                want = f"VAL {expected}" if expected is not None else "NONE"
                got = send(f"READ {read_ts}")
                assert got == want, f"step {step}: READ {read_ts} expected {want!r}, got {got!r}"
                counts["read"] += 1
            else:
                min_ts = rng.randint(0, 42)
                # Snapshot all visible reads >= min_ts before GC.
                before = {t: ref.read(t) for t in range(min_ts, 46)}
                ref.gc(min_ts)
                got = send(f"GC {min_ts}")
                assert got == "OK", f"step {step}: GC expected OK, got {got!r}"
                # Verify gc_preserves_visible across every snapshot >= min_ts.
                for t, expected in before.items():
                    want = f"VAL {expected}" if expected is not None else "NONE"
                    r_got = send(f"READ {t}")
                    assert r_got == want, f"step {step}: gc_preserves_visible(min={min_ts}, read={t}) expected {want!r}, got {r_got!r}"
                    counts["gc_checks"] += 1
                counts["gc"] += 1

            # Check descending invariant & exact chain state.
            dump_got = send("DUMP")
            dump_want = ref.dump()
            assert dump_got == dump_want, f"step {step}: DUMP mismatch: got {dump_got!r}, want {dump_want!r}"
            for i in range(1, len(ref.chain)):
                assert ref.chain[i][0] < ref.chain[i - 1][0], f"step {step}: descending ts violated: {ref.chain}"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"mvcc_dst OK: {steps} steps passed "
        f"(put={counts['put']}, read={counts['read']}, gc={counts['gc']}, "
        f"gc_checks={counts['gc_checks']}, final_len={len(ref.chain)})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-mvcc_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
