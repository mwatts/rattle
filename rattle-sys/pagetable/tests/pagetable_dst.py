#!/usr/bin/env python3
"""500-step randomized W^X virtual-to-physical page table DST."""

import random
import subprocess
import sys

PERM_READ = 1
PERM_WRITE = 2
PERM_EXEC = 4


def wx_ok(perms: int) -> bool:
    return (perms & PERM_WRITE) == 0 or (perms & PERM_EXEC) == 0


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    pt = {}  # vpn -> (ppn, perms)
    counts = {
        "map_ok": 0,
        "map_wx_deny": 0,
        "trans_hit": 0,
        "trans_fault": 0,
        "unmap_ok": 0,
        "unmap_miss": 0,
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
            op = rng.choices(["map", "trans", "unmap", "init"], weights=[45, 32, 20, 3])[0]
            vpn = rng.randint(0, 20)

            if op == "map":
                ppn = rng.randint(100, 999)
                perms = rng.randint(0, 7)
                got = send(f"MAP {vpn} {ppn} {perms}")
                if wx_ok(perms):
                    assert got == "OK", f"step {step}: MAP W^X-valid got {got!r}"
                    pt[vpn] = (ppn, perms)
                    counts["map_ok"] += 1
                    assert send(f"TRANS {vpn}") == f"PPN {ppn}"
                else:
                    assert got == "WX_DENY", f"step {step}: MAP RWX got {got!r}"
                    counts["map_wx_deny"] += 1
            elif op == "trans":
                got = send(f"TRANS {vpn}")
                if vpn in pt:
                    ppn, _ = pt[vpn]
                    assert got == f"PPN {ppn}", f"step {step}: TRANS {vpn} got {got!r}"
                    counts["trans_hit"] += 1
                else:
                    assert got == "FAULT", f"step {step}: TRANS {vpn} got {got!r}"
                    counts["trans_fault"] += 1
            elif op == "unmap":
                got = send(f"UNMAP {vpn}")
                if vpn in pt:
                    assert got == "OK", f"step {step}: UNMAP {vpn} got {got!r}"
                    del pt[vpn]
                    counts["unmap_ok"] += 1
                    assert send(f"TRANS {vpn}") == "FAULT"
                else:
                    assert got == "MISS", f"step {step}: UNMAP {vpn} got {got!r}"
                    counts["unmap_miss"] += 1
            else:
                pt.clear()
                assert send("INIT") == "OK"
                counts["init"] += 1

            # Assert W^X invariant holds on every mapped entry.
            for mapped_vpn, (_, p) in pt.items():
                assert wx_ok(p), f"step {step}: W^X violated on vpn {mapped_vpn}, perms={p}"
            assert send("LEN") == f"LEN {len(pt)}", f"step {step}: LEN mismatch"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"pagetable_dst OK: {steps} steps passed "
        f"(map_ok={counts['map_ok']}, map_wx_deny={counts['map_wx_deny']}, "
        f"trans_hit={counts['trans_hit']}, trans_fault={counts['trans_fault']}, "
        f"unmap_ok={counts['unmap_ok']}, unmap_miss={counts['unmap_miss']}, "
        f"init={counts['init']}, final_mapped={len(pt)})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-pagetable_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
