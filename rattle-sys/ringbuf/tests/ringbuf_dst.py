#!/usr/bin/env python3
"""500-step randomized FIFO SPSC ring buffer DST against collections.deque."""

from collections import deque
import random
import subprocess
import sys

RB_CAP = 8


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    q = deque()
    counts = {
        "push_ok": 0,
        "push_full": 0,
        "pop_ok": 0,
        "pop_empty": 0,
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

    try:
        for step in range(steps):
            op = rng.choices(["push", "pop", "init"], weights=[50, 47, 3])[0]
            if op == "push":
                val = rng.randint(0, 100000)
                got = send(f"PUSH {val}")
                if len(q) < RB_CAP:
                    assert got == "OK", f"step {step}: PUSH expected OK, got {got!r}"
                    q.append(val)
                    counts["push_ok"] += 1
                else:
                    assert got == "FULL", f"step {step}: PUSH expected FULL, got {got!r}"
                    counts["push_full"] += 1
            elif op == "pop":
                got = send("POP")
                if q:
                    expected = q.popleft()
                    assert got == f"VAL {expected}", f"step {step}: POP expected VAL {expected}, got {got!r}"
                    counts["pop_ok"] += 1
                else:
                    assert got == "EMPTY", f"step {step}: POP expected EMPTY, got {got!r}"
                    counts["pop_empty"] += 1
            else:
                q.clear()
                assert send("INIT") == "OK", f"step {step}: INIT failed"
                counts["init"] += 1

            assert 0 <= len(q) <= RB_CAP
            len_got = send("LEN")
            assert len_got == f"LEN {len(q)}", f"step {step}: LEN got {len_got!r}, want LEN {len(q)}"

        # Drain remaining elements to confirm exact FIFO ordering.
        while q:
            expected = q.popleft()
            assert send("POP") == f"VAL {expected}", f"drain mismatch for {expected}"
        assert send("POP") == "EMPTY"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"ringbuf_dst OK: {steps} steps passed "
        f"(push_ok={counts['push_ok']}, push_full={counts['push_full']}, "
        f"pop_ok={counts['pop_ok']}, pop_empty={counts['pop_empty']}, "
        f"init={counts['init']})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-ringbuf_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
