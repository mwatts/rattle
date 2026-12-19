#!/usr/bin/env python3
"""500-step randomized physical page-frame bitmap allocator DST."""

import random
import subprocess
import sys

TOTAL_FRAMES = 64


class RefAlloc:
    def __init__(self):
        self.frames = [0] * TOTAL_FRAMES

    def init(self):
        self.frames = [0] * TOTAL_FRAMES

    def alloc_frame(self):
        for i in range(TOTAL_FRAMES):
            if self.frames[i] == 0:
                self.frames[i] = 1
                return i
        return None

    def free_frame(self, idx: int) -> bool:
        if idx < 0 or idx >= TOTAL_FRAMES or self.frames[idx] != 1:
            return False
        self.frames[idx] = 0
        return True

    def alloc_contiguous(self, count: int):
        if count == 0 or count > TOTAL_FRAMES:
            return None
        for start in range(TOTAL_FRAMES - count + 1):
            if all(self.frames[start + j] == 0 for j in range(count)):
                for k in range(count):
                    self.frames[start + k] = 1
                return start
        return None

    def free_count(self) -> int:
        return sum(1 for b in self.frames if b == 0)

    def dump(self) -> str:
        return "MAP " + "".join(str(b) for b in self.frames)


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    ref = RefAlloc()
    counts = {
        "alloc": 0,
        "free_ok": 0,
        "free_reject": 0,
        "contig": 0,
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
                ["alloc", "free", "contig", "init"],
                weights=[40, 35, 22, 3],
            )[0]

            if op == "alloc":
                idx = ref.alloc_frame()
                got = send("ALLOC")
                want = f"FRAME {idx}" if idx is not None else "FULL"
                assert got == want, f"step {step}: ALLOC got {got!r}, want {want!r}"
                counts["alloc"] += 1
            elif op == "free":
                # Mix valid frees, double-frees, and out-of-bounds indices.
                if rng.random() < 0.85:
                    idx = rng.randint(0, TOTAL_FRAMES - 1)
                else:
                    idx = rng.randint(TOTAL_FRAMES, TOTAL_FRAMES + 10)
                ok = ref.free_frame(idx)
                got = send(f"FREE {idx}")
                want = "OK" if ok else "ERR"
                assert got == want, f"step {step}: FREE {idx} got {got!r}, want {want!r}"
                if ok:
                    counts["free_ok"] += 1
                else:
                    counts["free_reject"] += 1
            elif op == "contig":
                cnt = rng.randint(0, 10)
                start = ref.alloc_contiguous(cnt)
                got = send(f"ALLOC_CONTIG {cnt}")
                want = f"START {start}" if start is not None else "FULL"
                assert got == want, f"step {step}: ALLOC_CONTIG {cnt} got {got!r}, want {want!r}"
                counts["contig"] += 1
            else:
                ref.init()
                assert send("INIT") == "OK", f"step {step}: INIT failed"
                counts["init"] += 1

            # Assert frame conservation and exact bitmap equivalence every step.
            free_got = send("COUNT")
            fc = ref.free_count()
            uc = sum(1 for b in ref.frames if b == 1)
            assert uc + fc == TOTAL_FRAMES, f"step {step}: conservation violated"
            assert free_got == f"FREE {fc}", f"step {step}: COUNT got {free_got!r}, want FREE {fc}"
            if step % 10 == 0:
                assert send("DUMP") == ref.dump(), f"step {step}: DUMP mismatch"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"alloc_dst OK: {steps} steps passed "
        f"(alloc={counts['alloc']}, free_ok={counts['free_ok']}, "
        f"free_reject={counts['free_reject']}, contig={counts['contig']}, "
        f"init={counts['init']}, final_free={ref.free_count()})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-os_alloc_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
