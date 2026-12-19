#!/usr/bin/env python3
"""500-step randomized in-memory VFS (inode & directory table) DST."""

import random
import subprocess
import sys


def run_dst(cli_path: str, steps: int = 500, seed: int = 20261219):
    rng = random.Random(seed)
    fs = {}
    counts = {
        "create_ok": 0,
        "create_exists": 0,
        "lookup_hit": 0,
        "lookup_miss": 0,
        "write_ok": 0,
        "write_miss": 0,
        "unlink_ok": 0,
        "unlink_miss": 0,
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
                ["create", "lookup", "write", "unlink", "init"],
                weights=[30, 26, 22, 20, 2],
            )[0]
            name = rng.randint(1, 20)

            if op == "create":
                data = rng.randint(1, 100000)
                got = send(f"CREATE {name} {data}")
                if name not in fs:
                    assert got == "OK", f"step {step}: CREATE {name} got {got!r}"
                    fs[name] = data
                    counts["create_ok"] += 1
                    assert send(f"LOOKUP {name}") == f"VAL {data}"
                else:
                    assert got == "EXISTS", f"step {step}: CREATE dup {name} got {got!r}"
                    counts["create_exists"] += 1
            elif op == "lookup":
                got = send(f"LOOKUP {name}")
                if name in fs:
                    assert got == f"VAL {fs[name]}", f"step {step}: LOOKUP {name} got {got!r}"
                    counts["lookup_hit"] += 1
                else:
                    assert got == "ENOENT", f"step {step}: LOOKUP {name} got {got!r}"
                    counts["lookup_miss"] += 1
            elif op == "write":
                data = rng.randint(1, 100000)
                got = send(f"WRITE {name} {data}")
                if name in fs:
                    assert got == "OK", f"step {step}: WRITE {name} got {got!r}"
                    fs[name] = data
                    counts["write_ok"] += 1
                else:
                    assert got == "ENOENT", f"step {step}: WRITE miss {name} got {got!r}"
                    counts["write_miss"] += 1
            elif op == "unlink":
                got = send(f"UNLINK {name}")
                if name in fs:
                    assert got == "OK", f"step {step}: UNLINK {name} got {got!r}"
                    del fs[name]
                    counts["unlink_ok"] += 1
                    assert send(f"LOOKUP {name}") == "ENOENT"
                else:
                    assert got == "ENOENT", f"step {step}: UNLINK miss {name} got {got!r}"
                    counts["unlink_miss"] += 1
            else:
                fs.clear()
                assert send("INIT") == "OK"
                counts["init"] += 1

            assert send("LEN") == f"LEN {len(fs)}", f"step {step}: LEN mismatch"

        assert proc.stdin is not None
        proc.stdin.write("QUIT\n")
        proc.stdin.flush()
        proc.wait(timeout=5)
        assert proc.returncode == 0, f"non-zero exit: {proc.returncode}"
    finally:
        if proc.poll() is None:
            proc.kill()

    print(
        f"vfs_dst OK: {steps} steps passed "
        f"(create_ok={counts['create_ok']}, create_exists={counts['create_exists']}, "
        f"lookup_hit={counts['lookup_hit']}, lookup_miss={counts['lookup_miss']}, "
        f"write_ok={counts['write_ok']}, write_miss={counts['write_miss']}, "
        f"unlink_ok={counts['unlink_ok']}, unlink_miss={counts['unlink_miss']}, "
        f"init={counts['init']}, final_files={len(fs)})"
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"usage: {sys.argv[0]} <path-to-vfs_cli>", file=sys.stderr)
        sys.exit(2)
    run_dst(sys.argv[1])
