#!/usr/bin/env python3
"""500-step randomized group-commit WAL batcher DST."""

import random
import subprocess
import sys


class RefGC:
    def __init__(self):
        self.committed = 0
        self.next_lsn = 1
        self.pending = []
        self.durable = set()

    def init(self):
        self.committed = 0
        self.next_lsn = 1
        self.pending = []
        self.durable = set()

    def enqueue(self):
        lsn = self.next_lsn
        self.pending.append(lsn)
        self.next_lsn += 1
        return lsn

    def flush(self):
        n = len(self.pending)
        if n == 0:
            return 0
        for lsn in self.pending:
            self.durable.add(lsn)
        self.pending.clear()
        self.committed = self.next_lsn - 1
        return n

    def restart(self):
        self.pending.clear()
        self.next_lsn = self.committed + 1

    def state_str(self) -> str:
        return f"C {self.committed} N {self.next_lsn} P {len(self.pending)}"


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    ref = RefGC()
    counts = {
        "enqueue": 0,
        "flush_nonempty": 0,
        "flush_empty": 0,
        "restart": 0,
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
                ["enqueue", "flush", "restart", "init"],
                weights=[55, 30, 12, 3],
            )[0]

            prev_c = ref.committed
            prev_n = ref.next_lsn
            if op == "enqueue":
                lsn = ref.enqueue()
                got = send("ENQUEUE")
                assert got == f"LSN {lsn}", f"step {step}: ENQUEUE got {got!r}, want LSN {lsn}"
                assert ref.next_lsn >= prev_n
                assert ref.committed == prev_c
                counts["enqueue"] += 1
            elif op == "flush":
                n = ref.flush()
                got = send("FLUSH")
                want = f"FLUSHED {n} COMMIT {ref.committed}"
                assert got == want, f"step {step}: FLUSH got {got!r}, want {want!r}"
                assert ref.committed >= prev_c
                assert len(ref.pending) == 0
                if n > 0:
                    counts["flush_nonempty"] += 1
                else:
                    counts["flush_empty"] += 1
            elif op == "restart":
                prev_durable = set(ref.durable)
                ref.restart()
                got = send("RESTART")
                want = f"RESTARTED COMMIT {ref.committed} NEXT {ref.next_lsn}"
                assert got == want, f"step {step}: RESTART got {got!r}, want {want!r}"
                assert ref.durable == prev_durable
                assert all(lsn <= ref.committed for lsn in ref.durable)
                counts["restart"] += 1
            else:
                ref.init()
                assert send("INIT") == "OK", f"step {step}: INIT failed"
                counts["init"] += 1

            assert ref.committed < ref.next_lsn, f"step {step}: committed_lsn < next_lsn violated"
            assert send("STATE") == ref.state_str(), f"step {step}: STATE mismatch"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"wal_group_dst OK: {steps} steps passed "
        f"(enqueue={counts['enqueue']}, flush_nonempty={counts['flush_nonempty']}, "
        f"flush_empty={counts['flush_empty']}, restart={counts['restart']}, "
        f"init={counts['init']}, final_commit={ref.committed})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-wal_group_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
