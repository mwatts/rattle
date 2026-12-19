#!/usr/bin/env python3
"""500-step randomized multi-snapshot Copy-on-Write (CoW) store DST."""

import random
import subprocess
import sys


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    snaps = [{}]
    counts = {"set": 0, "get_hit": 0, "get_miss": 0, "snap": 0, "reset": 0}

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
            op = rng.choices(["set", "get", "snap", "reset"], weights=[42, 42, 13, 3])[0]
            if op == "set":
                src = rng.randint(0, len(snaps) - 1)
                k = rng.randint(1, 16)
                v = rng.randint(1, 100000)
                old_src = dict(snaps[src])
                new_snap = dict(snaps[src])
                new_snap[k] = v
                new_id = len(snaps)
                snaps.append(new_snap)
                got = send(f"SET {src} {k} {v}")
                assert got == f"SNAP {new_id}", f"step {step}: SET got {got!r}, want SNAP {new_id}"
                # Verify get_after_set on new snapshot AND snapshot_immutable on old snapshot.
                assert send(f"GET {new_id} {k}") == f"VAL {v}"
                old_want = f"VAL {old_src[k]}" if k in old_src else "NONE"
                assert send(f"GET {src} {k}") == old_want, f"step {step}: source snapshot mutated!"
                counts["set"] += 1
            elif op == "get":
                sid = rng.randint(0, len(snaps) - 1)
                k = rng.randint(1, 20)
                got = send(f"GET {sid} {k}")
                if k in snaps[sid]:
                    assert got == f"VAL {snaps[sid][k]}", f"step {step}: GET got {got!r}"
                    counts["get_hit"] += 1
                else:
                    assert got == "NONE", f"step {step}: GET got {got!r}"
                    counts["get_miss"] += 1
            elif op == "snap":
                src = rng.randint(0, len(snaps) - 1)
                new_id = len(snaps)
                snaps.append(dict(snaps[src]))
                got = send(f"SNAP {src}")
                assert got == f"SNAP {new_id}", f"step {step}: SNAP got {got!r}"
                counts["snap"] += 1
            else:
                snaps = [{}]
                assert send("RESET") == "OK"
                counts["reset"] += 1

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"cow_dst OK: {steps} steps passed "
        f"(set={counts['set']}, get_hit={counts['get_hit']}, "
        f"get_miss={counts['get_miss']}, snap={counts['snap']}, "
        f"reset={counts['reset']}, final_snaps={len(snaps)})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-cow_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
