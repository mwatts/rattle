#!/usr/bin/env python3
"""500-step randomized compaction and corruption DST harness for lsm_cli."""

import os
import random
import subprocess
import sys
import tempfile


def run_cli(cli_bin, args, expect_code=0):
    proc = subprocess.run([cli_bin, *args], capture_output=True, text=True)
    if proc.returncode != expect_code:
        raise AssertionError(
            f"lsm_cli {args} exited {proc.returncode} (expected {expect_code}):\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout


def parse_dump(stdout):
    pairs = []
    prev = None
    for line in stdout.splitlines():
        ks, vs = line.split("=", 1)
        k, v = int(ks), int(vs)
        if prev is not None and k <= prev:
            raise AssertionError(f"run not strictly sorted: {prev} then {k}")
        prev = k
        pairs.append((k, v))
    return pairs


def encode_args(d):
    return [f"{k}={v}" for k, v in sorted(d.items())]


def rand_run(rng, key_max=80, max_len=25):
    size = rng.randint(0, max_len)
    keys = rng.sample(range(key_max), min(size, key_max))
    return {k: rng.randint(0, 1_000_000) for k in keys}


def main():
    cli_bin = sys.argv[1] if len(sys.argv) > 1 else "./bazel-bin/lsm/cli/lsm_cli"
    if not os.path.exists(cli_bin):
        raise SystemExit(f"lsm_cli binary not found: {cli_bin}")

    rng = random.Random(20261218)
    total_steps = 500
    counts = {
        "roundtrip": 0,
        "merge": 0,
        "corrupt_rejected": 0,
        "truncate_rejected": 0,
    }

    with tempfile.TemporaryDirectory(prefix="rattle_lsm_dst_") as tmpdir:
        r_old = os.path.join(tmpdir, "older.run")
        r_new = os.path.join(tmpdir, "newer.run")
        r_out = os.path.join(tmpdir, "merged.run")
        r_bad = os.path.join(tmpdir, "corrupt.run")

        for step in range(total_steps):
            choice = rng.random()

            if choice < 0.25:
                d = rand_run(rng)
                run_cli(cli_bin, ["encode", r_old, *encode_args(d)])
                assert run_cli(cli_bin, ["verify", r_old]).strip() == "OK"
                got = parse_dump(run_cli(cli_bin, ["dump", r_old]))
                assert got == sorted(d.items()), (step, got, sorted(d.items()))
                counts["roundtrip"] += 1

            elif choice < 0.72:
                older = rand_run(rng)
                newer = rand_run(rng)
                run_cli(cli_bin, ["encode", r_old, *encode_args(older)])
                run_cli(cli_bin, ["encode", r_new, *encode_args(newer)])
                run_cli(cli_bin, ["merge", r_old, r_new, r_out])
                assert run_cli(cli_bin, ["verify", r_out]).strip() == "OK"
                got = parse_dump(run_cli(cli_bin, ["dump", r_out]))
                expected_map = dict(older)
                expected_map.update(newer)  # newer wins on duplicate keys
                expected = sorted(expected_map.items())
                assert got == expected, (step, got, expected)
                counts["merge"] += 1

            elif choice < 0.88:
                d = rand_run(rng)
                run_cli(cli_bin, ["encode", r_old, *encode_args(d)])
                with open(r_old, "rb") as f:
                    raw = bytearray(f.read())
                flip_at = rng.randrange(len(raw))
                raw[flip_at] ^= 1 << rng.randrange(8)
                with open(r_bad, "wb") as f:
                    f.write(raw)
                assert run_cli(cli_bin, ["verify", r_bad], expect_code=1).strip() == "CORRUPT"
                assert run_cli(cli_bin, ["dump", r_bad], expect_code=1).strip() == "CORRUPT"
                counts["corrupt_rejected"] += 1

            else:
                d = rand_run(rng)
                run_cli(cli_bin, ["encode", r_old, *encode_args(d)])
                with open(r_old, "rb") as f:
                    raw = f.read()
                cut = rng.randrange(len(raw))
                with open(r_bad, "wb") as f:
                    f.write(raw[:cut])
                assert run_cli(cli_bin, ["verify", r_bad], expect_code=1).strip() == "CORRUPT"
                assert run_cli(cli_bin, ["dump", r_bad], expect_code=1).strip() == "CORRUPT"
                counts["truncate_rejected"] += 1

    print(
        f"lsm_dst OK: {total_steps} steps passed "
        f"(roundtrip={counts['roundtrip']}, merge={counts['merge']}, "
        f"corrupt_rejected={counts['corrupt_rejected']}, truncate_rejected={counts['truncate_rejected']})"
    )


if __name__ == "__main__":
    main()
