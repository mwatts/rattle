#!/usr/bin/env python3
"""500-step randomized checkpoint and WAL truncation DST."""

import random
import subprocess
import sys


class RefCP:
    def __init__(self):
        self.cp_lsn = 0
        self.committed = 0
        self.wal = []

    def init(self):
        self.cp_lsn = 0
        self.committed = 0
        self.wal = []

    def append(self, lsn: int):
        self.wal.append(lsn)
        if lsn > self.committed:
            self.committed = lsn

    def advance(self, target: int) -> int:
        clamped = min(target, self.committed)
        if clamped > self.cp_lsn:
            self.cp_lsn = clamped
        return self.cp_lsn

    def truncate(self) -> int:
        kept = [x for x in self.wal if x > self.cp_lsn]
        dropped = len(self.wal) - len(kept)
        self.wal = kept
        return dropped

    def dump(self) -> str:
        tail = " ".join(str(x) for x in self.wal)
        return f"CP {self.cp_lsn} C {self.committed} W {tail}" if tail else f"CP {self.cp_lsn} C {self.committed} W"


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    ref = RefCP()
    next_lsn = 1
    counts = {"append": 0, "advance": 0, "truncate": 0, "init": 0}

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
                ["append", "advance", "truncate", "init"],
                weights=[45, 28, 24, 3],
            )[0]

            prev_cp = ref.cp_lsn
            if op == "append":
                lsn = next_lsn
                next_lsn += 1
                ref.append(lsn)
                got = send(f"APPEND {lsn}")
                assert got == f"OK C {ref.committed}", f"step {step}: APPEND got {got!r}"
                counts["append"] += 1
            elif op == "advance":
                target = rng.randint(0, next_lsn + 5)
                cp = ref.advance(target)
                got = send(f"ADVANCE {target}")
                assert got == f"CP {cp}", f"step {step}: ADVANCE got {got!r}, want CP {cp}"
                assert ref.cp_lsn >= prev_cp, f"step {step}: checkpoint decreased"
                assert ref.cp_lsn <= ref.committed, f"step {step}: checkpoint past committed"
                counts["advance"] += 1
            elif op == "truncate":
                expected_survive = [x for x in ref.wal if x > ref.cp_lsn]
                dropped = ref.truncate()
                got = send("TRUNCATE")
                want = f"DROPPED {dropped} LEN {len(ref.wal)}"
                assert got == want, f"step {step}: TRUNCATE got {got!r}, want {want!r}"
                assert ref.wal == expected_survive, f"step {step}: recovery entries lost!"
                assert all(x > ref.cp_lsn for x in ref.wal), f"step {step}: stale entry survived!"
                counts["truncate"] += 1
            else:
                ref.init()
                next_lsn = 1
                assert send("INIT") == "OK", f"step {step}: INIT failed"
                counts["init"] += 1

            if step % 10 == 0:
                got_d = send("DUMP")
                want_d = ref.dump()
                assert got_d == want_d, f"step {step}: DUMP got {got_d!r}, want {want_d!r}"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"checkpoint_dst OK: {steps} steps passed "
        f"(append={counts['append']}, advance={counts['advance']}, "
        f"truncate={counts['truncate']}, init={counts['init']}, "
        f"final_cp={ref.cp_lsn}, final_committed={ref.committed})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-checkpoint_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
