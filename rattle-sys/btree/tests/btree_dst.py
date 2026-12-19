#!/usr/bin/env python3
"""500-step randomized DST harness for btree_cli."""

import os
import random
import subprocess
import sys


def run_cli(cli_bin, args, expect_code=0):
    proc = subprocess.run([cli_bin, *args], capture_output=True, text=True)
    if proc.returncode != expect_code:
        raise AssertionError(
            f"btree_cli {args} exited {proc.returncode} (expected {expect_code}):\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout


def parse_pairs(lines):
    out = []
    prev = None
    for line in lines:
        ks, vs = line.split("=", 1)
        k, v = int(ks), int(vs)
        if prev is not None and k <= prev:
            raise AssertionError(f"keys not strictly sorted: {prev} then {k}")
        prev = k
        out.append((k, v))
    return out


def encode_map(model):
    return [f"{k}={v}" for k, v in model.items()]


def main():
    cli_bin = sys.argv[1] if len(sys.argv) > 1 else "./bazel-bin/btree/cli/btree_cli"
    if not os.path.exists(cli_bin):
        raise SystemExit(f"btree_cli binary not found: {cli_bin}")

    rng = random.Random(20261218)
    total_steps = 500
    model = {}

    counts = {
        "insert_new": 0,
        "insert_update": 0,
        "get_hit": 0,
        "get_miss": 0,
        "split_ok": 0,
        "split_small": 0,
        "range": 0,
    }

    for step in range(total_steps):
        choice = rng.random()

        if choice < 0.45:
            # Keep keys bounded so we exercise both new inserts and updates.
            k = rng.randint(0, 60)
            v = rng.randint(0, 100000)
            is_new = k not in model
            existing = encode_map(model)
            out = run_cli(cli_bin, ["insert", f"{k}={v}", *existing]).splitlines()
            assert out, f"step {step}: empty insert output"
            expected_status = "inserted" if is_new else "updated"
            assert out[0] == expected_status, (step, out[0], expected_status)
            model[k] = v
            got = parse_pairs(out[1:])
            expected = sorted(model.items())
            assert got == expected, (step, got, expected)
            # Reset occasionally when node grows large so CLI args stay compact and we exercise small splits.
            if len(model) > 30:
                model = dict(expected[:10])
            counts["insert_new" if is_new else "insert_update"] += 1

        elif choice < 0.68:
            k = rng.randint(0, 65)
            out = run_cli(cli_bin, ["get", str(k), *encode_map(model)]).strip()
            if k in model:
                assert out == f"{k}={model[k]}", (step, k, out, model[k])
                counts["get_hit"] += 1
            else:
                assert out == "NOT_FOUND", (step, k, out)
                counts["get_miss"] += 1

        elif choice < 0.84:
            items = sorted(model.items())
            out = run_cli(cli_bin, ["split", *encode_map(model)]).splitlines()
            if len(items) < 3:
                assert out == ["TOO_SMALL"], (step, out)
                counts["split_small"] += 1
            else:
                mid = len(items) // 2
                pk, pv = items[mid]
                assert out[0] == f"promoted {pk}={pv}", (step, out[0], (pk, pv))
                assert out[1] == "left", (step, out)
                right_idx = out.index("right")
                left = parse_pairs(out[2:right_idx])
                right = parse_pairs(out[right_idx + 1 :])
                assert left == items[:mid], (step, left, items[:mid])
                assert right == items[mid + 1 :], (step, right, items[mid + 1 :])
                assert left + [(pk, pv)] + right == items, "key loss on split"
                counts["split_ok"] += 1

        else:
            lo = rng.randint(0, 65)
            hi = rng.randint(0, 65)
            out = run_cli(cli_bin, ["range", str(lo), str(hi), *encode_map(model)]).splitlines()
            got = parse_pairs(out)
            expected = [(k, v) for k, v in sorted(model.items()) if lo <= k <= hi]
            assert got == expected, (step, lo, hi, got, expected)
            counts["range"] += 1

    print(
        f"btree_dst OK: {total_steps} steps passed "
        f"(insert_new={counts['insert_new']}, insert_update={counts['insert_update']}, "
        f"get_hit={counts['get_hit']}, get_miss={counts['get_miss']}, "
        f"split_ok={counts['split_ok']}, split_small={counts['split_small']}, "
        f"range={counts['range']})"
    )


if __name__ == "__main__":
    main()
