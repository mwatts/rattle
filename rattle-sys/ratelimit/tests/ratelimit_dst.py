#!/usr/bin/env python3
"""500-step randomized token-bucket rate limiter DST."""

import random
import subprocess
import sys


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    cap = 100
    tokens = 100
    counts = {"init": 0, "refill": 0, "take_allow": 0, "take_deny": 0}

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
            op = rng.choices(["refill", "take", "init"], weights=[38, 56, 6])[0]
            prev = tokens
            if op == "init":
                cap = rng.randint(1, 200)
                tokens = cap
                assert send(f"INIT {cap}") == "OK"
                counts["init"] += 1
            elif op == "refill":
                add = rng.randint(0, cap + 50)
                tokens = min(tokens + add, cap)
                got = send(f"REFILL {add}")
                assert got == f"TOK {tokens}", f"step {step}: REFILL got {got!r}, want TOK {tokens}"
                assert tokens >= prev, f"step {step}: refill decreased tokens"
                counts["refill"] += 1
            else:
                cost = rng.randint(0, cap + 20)
                got = send(f"TAKE {cost}")
                if tokens >= cost:
                    tokens -= cost
                    assert got == f"ALLOW {tokens}", f"step {step}: TAKE got {got!r}, want ALLOW {tokens}"
                    assert tokens == prev - cost
                    counts["take_allow"] += 1
                else:
                    assert got == f"DENY {tokens}", f"step {step}: TAKE deny got {got!r}, want DENY {tokens}"
                    assert tokens == prev
                    counts["take_deny"] += 1

            assert 0 <= tokens <= cap, f"step {step}: tokens={tokens} > cap={cap}"
            assert send("STATE") == f"T {tokens} C {cap}"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"ratelimit_dst OK: {steps} steps passed "
        f"(refill={counts['refill']}, take_allow={counts['take_allow']}, "
        f"take_deny={counts['take_deny']}, init={counts['init']}, "
        f"final_tokens={tokens}, final_cap={cap})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-ratelimit_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
