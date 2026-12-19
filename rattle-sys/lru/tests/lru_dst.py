#!/usr/bin/env python3
"""500-step randomized LRU page-cache DST against collections.OrderedDict."""

from collections import OrderedDict
import random
import subprocess
import sys

LRU_CAP = 4


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    od = OrderedDict()  # front = MRU, back = LRU
    counts = {
        "hit": 0,
        "miss": 0,
        "put_ok": 0,
        "put_evict": 0,
        "init": 0,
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

    def dump_want() -> str:
        parts = [f"LEN {len(od)}"]
        for k, v in od.items():
            parts.append(f"{k}:{v}")
        return " ".join(parts)

    try:
        for step in range(steps):
            op = rng.choices(["put", "get", "init"], weights=[52, 45, 3])[0]
            if op == "get":
                k = rng.randint(1, 8)
                got = send(f"GET {k}")
                if k in od:
                    v = od[k]
                    od.move_to_end(k, last=False)
                    assert got == f"HIT {v}", f"step {step}: GET {k} got {got!r}, want HIT {v}"
                    assert next(iter(od)) == k, f"step {step}: MRU violated on hit"
                    counts["hit"] += 1
                else:
                    assert got == "MISS", f"step {step}: GET {k} got {got!r}, want MISS"
                    counts["miss"] += 1
            elif op == "put":
                k = rng.randint(1, 8)
                v = rng.randint(1, 10000)
                got = send(f"PUT {k} {v}")
                if k in od:
                    od[k] = v
                    od.move_to_end(k, last=False)
                    assert got == "OK", f"step {step}: PUT update {k} got {got!r}, want OK"
                    counts["put_ok"] += 1
                elif len(od) < LRU_CAP:
                    od[k] = v
                    od.move_to_end(k, last=False)
                    assert got == "OK", f"step {step}: PUT insert {k} got {got!r}, want OK"
                    counts["put_ok"] += 1
                else:
                    evicted_k, _ = od.popitem(last=True)
                    od[k] = v
                    od.move_to_end(k, last=False)
                    assert got == f"EVICT {evicted_k}", f"step {step}: PUT {k} got {got!r}, want EVICT {evicted_k}"
                    counts["put_evict"] += 1
                assert next(iter(od)) == k, f"step {step}: MRU violated on put"
            else:
                od.clear()
                assert send("INIT") == "OK", f"step {step}: INIT failed"
                counts["init"] += 1

            assert len(od) <= LRU_CAP
            assert send("DUMP") == dump_want(), f"step {step}: DUMP mismatch"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"lru_dst OK: {steps} steps passed "
        f"(hit={counts['hit']}, miss={counts['miss']}, put_ok={counts['put_ok']}, "
        f"put_evict={counts['put_evict']}, init={counts['init']}, final_len={len(od)})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-lru_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
