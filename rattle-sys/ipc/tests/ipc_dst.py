#!/usr/bin/env python3
"""500-step randomized capability-checked microkernel IPC channel DST."""

from collections import deque
import random
import subprocess
import sys

IPC_CAP = 8


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    send_cap = 0
    recv_cap = 0
    q = deque()
    counts = {
        "grant": 0,
        "send_ok": 0,
        "send_deny": 0,
        "recv_ok": 0,
        "recv_none": 0,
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
            op = rng.choices(
                ["grant", "send", "recv", "init"],
                weights=[14, 43, 40, 3],
            )[0]

            if op == "grant":
                send_cap = rng.choice([0, 11, 22])
                recv_cap = rng.choice([0, 33, 44])
                assert send(f"GRANT {send_cap} {recv_cap}") == "OK"
                counts["grant"] += 1
            elif op == "send":
                cap = rng.choice([0, 11, 22, 99])
                msg = rng.randint(1, 100000)
                got = send(f"SEND {cap} {msg}")
                if send_cap != 0 and cap == send_cap and len(q) < IPC_CAP:
                    assert got == "OK", f"step {step}: authorized SEND got {got!r}"
                    q.append(msg)
                    counts["send_ok"] += 1
                else:
                    assert got == "DENY", f"step {step}: unauthorized/full SEND got {got!r}"
                    counts["send_deny"] += 1
            elif op == "recv":
                cap = rng.choice([0, 33, 44, 99])
                got = send(f"RECV {cap}")
                if recv_cap != 0 and cap == recv_cap and q:
                    expected = q.popleft()
                    assert got == f"MSG {expected}", f"step {step}: RECV got {got!r}, want MSG {expected}"
                    counts["recv_ok"] += 1
                else:
                    assert got == "NONE", f"step {step}: unauthorized/empty RECV got {got!r}"
                    counts["recv_none"] += 1
            else:
                send_cap = 0
                recv_cap = 0
                q.clear()
                assert send("INIT") == "OK"
                counts["init"] += 1

            assert 0 <= len(q) <= IPC_CAP
            assert send("LEN") == f"LEN {len(q)}", f"step {step}: LEN mismatch"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"ipc_dst OK: {steps} steps passed "
        f"(grant={counts['grant']}, send_ok={counts['send_ok']}, "
        f"send_deny={counts['send_deny']}, recv_ok={counts['recv_ok']}, "
        f"recv_none={counts['recv_none']}, init={counts['init']}, final_len={len(q)})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-ipc_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
