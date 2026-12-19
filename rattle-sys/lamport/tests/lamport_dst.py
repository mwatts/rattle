#!/usr/bin/env python3
"""500-step randomized 4-node Lamport logical clock DST."""

import random
import subprocess
import sys


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    clocks = [0, 0, 0, 0]
    in_flight = []  # [(dst_node, msg_ts)]
    counts = {"tick": 0, "send": 0, "recv": 0, "hb": 0, "init": 0}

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
            op = rng.choices(["tick", "send", "recv", "hb", "init"], weights=[30, 28, 28, 12, 2])[0]
            if op == "tick":
                n = rng.randint(0, 3)
                prev = clocks[n]
                clocks[n] = prev + 1
                got = send(f"TICK {n}")
                assert got == f"TS {clocks[n]}", f"step {step}: TICK {n} got {got!r}"
                assert clocks[n] > prev
                counts["tick"] += 1
            elif op == "send":
                src = rng.randint(0, 3)
                dst = rng.randint(0, 3)
                prev = clocks[src]
                clocks[src] = prev + 1
                got = send(f"TICK {src}")
                assert got == f"TS {clocks[src]}", f"step {step}: SEND tick {src} got {got!r}"
                in_flight.append((dst, clocks[src]))
                counts["send"] += 1
            elif op == "recv":
                if in_flight:
                    idx = rng.randrange(len(in_flight))
                    dst, msg_ts = in_flight.pop(idx)
                else:
                    dst = rng.randint(0, 3)
                    msg_ts = rng.randint(0, max(clocks) + 3)
                prev = clocks[dst]
                clocks[dst] = max(prev, msg_ts) + 1
                got = send(f"RECV {dst} {msg_ts}")
                assert got == f"TS {clocks[dst]}", f"step {step}: RECV got {got!r}"
                assert clocks[dst] > prev and clocks[dst] > msg_ts
                counts["recv"] += 1
            elif op == "hb":
                a = rng.randint(0, max(clocks) + 2)
                b = rng.randint(0, max(clocks) + 2)
                got = send(f"HB {a} {b}")
                want = "TRUE" if a < b else "FALSE"
                assert got == want, f"step {step}: HB {a} {b} got {got!r}, want {want!r}"
                counts["hb"] += 1
            else:
                clocks = [0, 0, 0, 0]
                in_flight.clear()
                assert send("INIT") == "OK"
                counts["init"] += 1

            assert send("STATE") == f"C {clocks[0]} {clocks[1]} {clocks[2]} {clocks[3]}"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"lamport_dst OK: {steps} steps passed "
        f"(tick={counts['tick']}, send={counts['send']}, recv={counts['recv']}, "
        f"hb={counts['hb']}, init={counts['init']}, final_max={max(clocks)})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-lamport_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
