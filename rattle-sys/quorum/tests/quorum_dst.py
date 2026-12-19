#!/usr/bin/env python3
"""500-step randomized distributed quorum read/write DST (N=5, R=3, W=3)."""

import random
import subprocess
import sys

N_REPLICAS = 5
R_QUORUM = 3
W_QUORUM = 3


def popcount5(mask: int) -> int:
    return sum((mask >> i) & 1 for i in range(N_REPLICAS))


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    versions = [0] * N_REPLICAS
    vals = [0] * N_REPLICAS
    last_committed_ver = 0
    counts = {
        "write_ok": 0,
        "write_no_q": 0,
        "read_ok": 0,
        "read_no_q": 0,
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
            op = rng.choices(["write", "read", "init"], weights=[48, 49, 3])[0]
            if op == "write":
                mask = rng.randint(0, 31)
                # Mostly newer versions, occasionally stale to test monotonicity.
                if rng.random() < 0.8:
                    ver = last_committed_ver + 1
                else:
                    ver = max(0, last_committed_ver - rng.randint(0, 2))
                val = rng.randint(1, 100000)
                got = send(f"WRITE {mask} {ver} {val}")
                if popcount5(mask) >= W_QUORUM:
                    assert got == "OK", f"step {step}: WRITE got {got!r}"
                    for i in range(N_REPLICAS):
                        if ((mask >> i) & 1) and ver >= versions[i]:
                            versions[i] = ver
                            vals[i] = val
                    if ver > last_committed_ver:
                        last_committed_ver = ver
                    counts["write_ok"] += 1
                else:
                    assert got == "NO_QUORUM", f"step {step}: WRITE no-q got {got!r}"
                    counts["write_no_q"] += 1
            elif op == "read":
                mask = rng.randint(0, 31)
                got = send(f"READ {mask}")
                if popcount5(mask) >= R_QUORUM:
                    best_ver = 0
                    best_val = 0
                    have = False
                    for i in range(N_REPLICAS):
                        if (mask >> i) & 1:
                            if not have or versions[i] >= best_ver:
                                best_ver = versions[i]
                                best_val = vals[i]
                                have = True
                    want = f"VER {best_ver} VAL {best_val}"
                    assert got == want, f"step {step}: READ got {got!r}, want {want!r}"
                    # Quorum intersection invariant: read MUST see >= last_committed_ver!
                    assert best_ver >= last_committed_ver, (
                        f"step {step}: quorum read saw stale ver {best_ver} < {last_committed_ver}"
                    )
                    counts["read_ok"] += 1
                else:
                    assert got == "NO_QUORUM", f"step {step}: READ no-q got {got!r}"
                    counts["read_no_q"] += 1
            else:
                versions = [0] * N_REPLICAS
                vals = [0] * N_REPLICAS
                last_committed_ver = 0
                assert send("INIT") == "OK"
                counts["init"] += 1

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"quorum_dst OK: {steps} steps passed "
        f"(write_ok={counts['write_ok']}, write_no_q={counts['write_no_q']}, "
        f"read_ok={counts['read_ok']}, read_no_q={counts['read_no_q']}, "
        f"init={counts['init']}, final_ver={last_committed_ver})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-quorum_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
