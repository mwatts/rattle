#!/usr/bin/env python3
"""500-step randomized deterministic OS round-robin scheduler DST."""

import random
import subprocess
import sys


class RefSched:
    def __init__(self):
        self.ready = []
        self.blocked = []

    def init(self):
        self.ready = []
        self.blocked = []

    def spawn(self, pid: int) -> bool:
        if pid in self.ready or pid in self.blocked:
            return False
        self.ready.append(pid)
        return True

    def tick(self):
        if not self.ready:
            return None
        p = self.ready.pop(0)
        self.ready.append(p)
        return p

    def block(self, pid: int) -> bool:
        if pid not in self.ready:
            return False
        self.ready.remove(pid)
        self.blocked.append(pid)
        return True

    def wake(self, pid: int) -> bool:
        if pid not in self.blocked:
            return False
        self.blocked.remove(pid)
        self.ready.append(pid)
        return True

    def dump(self) -> str:
        r = " ".join(str(p) for p in self.ready)
        b = " ".join(str(p) for p in self.blocked)
        left = f"R {r}" if r else "R"
        right = f"B {b}" if b else "B"
        return f"{left} | {right}"


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    ref = RefSched()
    counts = {
        "spawn_ok": 0,
        "spawn_dup": 0,
        "tick": 0,
        "block": 0,
        "wake": 0,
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
                ["spawn", "tick", "block", "wake", "init"],
                weights=[30, 32, 18, 17, 3],
            )[0]

            prev_all = set(ref.ready) | set(ref.blocked)
            if op == "spawn":
                pid = rng.randint(1, 20)
                ok = ref.spawn(pid)
                got = send(f"SPAWN {pid}")
                want = "OK" if ok else "DUP"
                assert got == want, f"step {step}: SPAWN {pid} got {got!r}, want {want!r}"
                if ok:
                    assert set(ref.ready) | set(ref.blocked) == prev_all | {pid}
                    counts["spawn_ok"] += 1
                else:
                    assert set(ref.ready) | set(ref.blocked) == prev_all
                    counts["spawn_dup"] += 1
            elif op == "tick":
                prev_ready = list(ref.ready)
                p = ref.tick()
                got = send("TICK")
                want = f"RUN {p}" if p is not None else "IDLE"
                assert got == want, f"step {step}: TICK got {got!r}, want {want!r}"
                if prev_ready:
                    assert ref.ready == prev_ready[1:] + [prev_ready[0]], f"step {step}: FIFO violated"
                assert set(ref.ready) | set(ref.blocked) == prev_all
                counts["tick"] += 1
            elif op == "block":
                pid = rng.randint(1, 20)
                ok = ref.block(pid)
                got = send(f"BLOCK {pid}")
                want = "OK" if ok else "MISS"
                assert got == want, f"step {step}: BLOCK {pid} got {got!r}, want {want!r}"
                assert set(ref.ready) | set(ref.blocked) == prev_all
                counts["block"] += 1
            elif op == "wake":
                pid = rng.randint(1, 20)
                ok = ref.wake(pid)
                got = send(f"WAKE {pid}")
                want = "OK" if ok else "MISS"
                assert got == want, f"step {step}: WAKE {pid} got {got!r}, want {want!r}"
                assert set(ref.ready) | set(ref.blocked) == prev_all
                counts["wake"] += 1
            else:
                ref.init()
                assert send("INIT") == "OK", f"step {step}: INIT failed"
                counts["init"] += 1

            # Assert unique PIDs across ready + blocked every step.
            combined = ref.ready + ref.blocked
            assert len(combined) == len(set(combined)), f"step {step}: duplicate PID in {combined}"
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
        f"sched_dst OK: {steps} steps passed "
        f"(spawn_ok={counts['spawn_ok']}, spawn_dup={counts['spawn_dup']}, "
        f"tick={counts['tick']}, block={counts['block']}, wake={counts['wake']}, "
        f"init={counts['init']}, final_ready={len(ref.ready)}, final_blocked={len(ref.blocked)})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-os_sched_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
