#!/usr/bin/env python3
"""500-step randomized shared/exclusive (reader-writer) lock manager DST."""

import random
import subprocess
import sys


class RefLock:
    def __init__(self):
        self.readers = 0
        self.writer_id = 0

    def init(self):
        self.readers = 0
        self.writer_id = 0

    def acquire_shared(self) -> bool:
        if self.writer_id == 0:
            self.readers += 1
            return True
        return False

    def acquire_exclusive(self, wid: int) -> bool:
        if wid > 0 and self.writer_id == 0 and self.readers == 0:
            self.writer_id = wid
            return True
        return False

    def release_shared(self) -> bool:
        if self.readers > 0:
            self.readers -= 1
            return True
        return False

    def release_exclusive(self, wid: int) -> bool:
        if wid > 0 and self.writer_id == wid:
            self.writer_id = 0
            return True
        return False

    def state_str(self) -> str:
        return f"R {self.readers} W {self.writer_id}"


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    ref = RefLock()
    counts = {
        "acq_s_ok": 0,
        "acq_s_busy": 0,
        "acq_x_ok": 0,
        "acq_x_busy": 0,
        "rel_s": 0,
        "rel_x": 0,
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
                ["acq_s", "acq_x", "rel_s", "rel_x", "init"],
                weights=[28, 24, 24, 21, 3],
            )[0]

            if op == "acq_s":
                ok = ref.acquire_shared()
                got = send("ACQ_S")
                want = "OK" if ok else "BUSY"
                assert got == want, f"step {step}: ACQ_S got {got!r}, want {want!r}"
                counts["acq_s_ok" if ok else "acq_s_busy"] += 1
            elif op == "acq_x":
                wid = rng.randint(0, 4)
                ok = ref.acquire_exclusive(wid)
                got = send(f"ACQ_X {wid}")
                want = "OK" if ok else "BUSY"
                assert got == want, f"step {step}: ACQ_X {wid} got {got!r}, want {want!r}"
                counts["acq_x_ok" if ok else "acq_x_busy"] += 1
            elif op == "rel_s":
                ok = ref.release_shared()
                got = send("REL_S")
                want = "OK" if ok else "ERR"
                assert got == want, f"step {step}: REL_S got {got!r}, want {want!r}"
                counts["rel_s"] += 1
            elif op == "rel_x":
                wid = rng.randint(0, 4)
                ok = ref.release_exclusive(wid)
                got = send(f"REL_X {wid}")
                want = "OK" if ok else "ERR"
                assert got == want, f"step {step}: REL_X {wid} got {got!r}, want {want!r}"
                counts["rel_x"] += 1
            else:
                ref.init()
                assert send("INIT") == "OK", f"step {step}: INIT failed"
                counts["init"] += 1

            # Assert mutual exclusion at every single step.
            if ref.writer_id != 0:
                assert ref.readers == 0, f"step {step}: mutual exclusion violated: {ref.state_str()}"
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
        f"lock_dst OK: {steps} steps passed "
        f"(acq_s_ok={counts['acq_s_ok']}, acq_s_busy={counts['acq_s_busy']}, "
        f"acq_x_ok={counts['acq_x_ok']}, acq_x_busy={counts['acq_x_busy']}, "
        f"rel_s={counts['rel_s']}, rel_x={counts['rel_x']}, init={counts['init']})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-lock_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
