#!/usr/bin/env python3
"""500-step randomized fixed-block slab / free-list allocator DST."""

import random
import subprocess
import sys

SLAB_CAP = 16


class RefSlab:
    def __init__(self):
        self.used = [0] * SLAB_CAP
        self.free_list = list(range(SLAB_CAP - 1, -1, -1))

    def init(self):
        self.used = [0] * SLAB_CAP
        self.free_list = list(range(SLAB_CAP - 1, -1, -1))

    def alloc(self):
        if not self.free_list:
            return None
        idx = self.free_list.pop()
        assert 0 <= idx < SLAB_CAP and self.used[idx] == 0
        self.used[idx] = 1
        return idx

    def free(self, idx: int) -> bool:
        if idx < 0 or idx >= SLAB_CAP or self.used[idx] != 1:
            return False
        self.used[idx] = 0
        self.free_list.append(idx)
        return True

    def used_count(self) -> int:
        return sum(self.used)


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    ref = RefSlab()
    counts = {"alloc_ok": 0, "alloc_full": 0, "free_ok": 0, "free_reject": 0, "init": 0}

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
            op = rng.choices(["alloc", "free", "init"], weights=[50, 47, 3])[0]
            if op == "alloc":
                idx = ref.alloc()
                got = send("ALLOC")
                want = f"SLOT {idx}" if idx is not None else "FULL"
                assert got == want, f"step {step}: ALLOC got {got!r}, want {want!r}"
                counts["alloc_ok" if idx is not None else "alloc_full"] += 1
            elif op == "free":
                if rng.random() < 0.85:
                    idx = rng.randint(0, SLAB_CAP - 1)
                else:
                    idx = rng.randint(SLAB_CAP, SLAB_CAP + 8)
                ok = ref.free(idx)
                got = send(f"FREE {idx}")
                want = "OK" if ok else "ERR"
                assert got == want, f"step {step}: FREE {idx} got {got!r}, want {want!r}"
                counts["free_ok" if ok else "free_reject"] += 1
            else:
                ref.init()
                assert send("INIT") == "OK", f"step {step}: INIT failed"
                counts["init"] += 1

            uc = ref.used_count()
            fc = len(ref.free_list)
            assert uc + fc == SLAB_CAP, f"step {step}: conservation violated: {uc}+{fc}!={SLAB_CAP}"
            assert send("USED") == f"USED {uc}", f"step {step}: USED mismatch"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"heap_dst OK: {steps} steps passed "
        f"(alloc_ok={counts['alloc_ok']}, alloc_full={counts['alloc_full']}, "
        f"free_ok={counts['free_ok']}, free_reject={counts['free_reject']}, "
        f"init={counts['init']}, final_used={ref.used_count()})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-heap_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
