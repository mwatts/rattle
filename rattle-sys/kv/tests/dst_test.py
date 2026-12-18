#!/usr/bin/env python3
"""Deterministic Simulation Testing (DST) & Crash Fault-Injection harness for kv_cli."""

import os
import random
import subprocess
import sys
import tempfile


def run_cli(cli_bin, args):
    proc = subprocess.run([cli_bin, *args], capture_output=True, text=True)
    if proc.returncode != 0:
        raise AssertionError(
            f"kv_cli {args} failed (exit {proc.returncode}):\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout


def parse_dump(stdout):
    pairs = {}
    prev_key = None
    for line in stdout.splitlines():
        if "=" not in line:
            raise AssertionError(f"malformed dump line: {line!r}")
        k, v = line.split("=", 1)
        if prev_key is not None and k <= prev_key:
            raise AssertionError(f"dump not strictly sorted/distinct: {prev_key!r} then {k!r}")
        prev_key = k
        pairs[k] = v
    return pairs


def apply_op(state, op):
    kind = op[0]
    if kind == "put":
        state[op[1]] = op[2]
    elif kind == "del":
        state.pop(op[1], None)
    else:
        raise ValueError(kind)


def replay_ops(base_state, ops):
    st = dict(base_state)
    for op in ops:
        apply_op(st, op)
    return st


def main():
    cli_bin = sys.argv[1] if len(sys.argv) > 1 else "./bazel-bin/kv/cli/kv_cli"
    if not os.path.exists(cli_bin):
        raise SystemExit(f"kv_cli binary not found: {cli_bin}")

    rng = random.Random(20261218)
    total_steps = 360
    keys = [f"k{i:02d}" for i in range(24)]

    oracle = {}
    epoch_base = {}
    epoch_ops = []  # operations in the active WAL file since last compaction

    counts = {
        "put": 0,
        "del": 0,
        "get": 0,
        "compact": 0,
        "crash_truncate": 0,
        "crash_bitflip": 0,
    }

    with tempfile.TemporaryDirectory(prefix="rattle_kv_dst_") as tmpdir:
        db_path = os.path.join(tmpdir, "db.wal")
        crash_path = os.path.join(tmpdir, "crash.wal")

        for step in range(total_steps):
            choice = rng.random()

            if choice < 0.40 or not os.path.exists(db_path):
                # PUT
                k = rng.choice(keys)
                v = f"val_{step}_{rng.randint(0, 99999)}"
                out = run_cli(cli_bin, ["put", db_path, k, v])
                assert out.strip() == "ok", out
                oracle[k] = v
                epoch_ops.append(("put", k, v))
                counts["put"] += 1

            elif choice < 0.60:
                # DEL
                k = rng.choice(keys)
                out = run_cli(cli_bin, ["del", db_path, k])
                assert out.strip() == "ok", out
                oracle.pop(k, None)
                epoch_ops.append(("del", k))
                counts["del"] += 1

            elif choice < 0.78:
                # GET
                k = rng.choice(keys)
                out = run_cli(cli_bin, ["get", db_path, k]).strip()
                expected = oracle.get(k, "NOT_FOUND")
                assert out == expected, f"step {step} get({k}): got {out!r}, expected {expected!r}"
                counts["get"] += 1

            elif choice < 0.85:
                # COMPACT
                out = run_cli(cli_bin, ["compact", db_path])
                assert out.startswith("compacted "), out
                dumped = parse_dump(run_cli(cli_bin, ["dump", db_path]))
                assert dumped == oracle, f"step {step} post-compact dump mismatch"
                # Re-sync epoch_ops to exact compacted WAL frame order
                with open(db_path, "rb") as f:
                    comp_raw = f.read()
                epoch_base = {}
                epoch_ops = []
                pos = 0
                while pos + 8 <= len(comp_raw):
                    flen = int.from_bytes(comp_raw[pos : pos + 4], "little")
                    payload = comp_raw[pos + 8 : pos + 8 + flen]
                    assert payload[0] == 1
                    klen = int.from_bytes(payload[1:5], "little")
                    k = payload[5 : 5 + klen].decode("utf-8")
                    v = payload[5 + klen :].decode("utf-8")
                    epoch_ops.append(("put", k, v))
                    pos += 8 + flen
                assert pos == len(comp_raw)
                counts["compact"] += 1

            elif choice < 0.93:
                # CRASH_TRUNCATE: copy WAL, truncate at random byte offset, verify recovered state is a valid prefix
                with open(db_path, "rb") as f:
                    raw = f.read()
                cut = rng.randint(0, len(raw))
                with open(crash_path, "wb") as f:
                    f.write(raw[:cut])
                recovered = parse_dump(run_cli(cli_bin, ["dump", crash_path]))
                valid_prefixes = [replay_ops(epoch_base, epoch_ops[:k]) for k in range(len(epoch_ops) + 1)]
                assert any(recovered == vp for vp in valid_prefixes), (
                    f"step {step} crash_truncate cut={cut}: {recovered} not a valid prefix"
                )
                counts["crash_truncate"] += 1

            else:
                # CRASH_BITFLIP: flip a byte inside a valid frame and verify recovery stops cleanly before it
                with open(db_path, "rb") as f:
                    raw = bytearray(f.read())
                if len(raw) > 0:
                    frames = []
                    pos = 0
                    while pos + 8 <= len(raw):
                        flen = int.from_bytes(raw[pos : pos + 4], "little")
                        if pos + 8 + flen > len(raw):
                            break
                        frames.append((pos, pos + 8 + flen))
                        pos += 8 + flen
                    assert len(frames) == len(epoch_ops), (len(frames), len(epoch_ops))
                    if frames:
                        target_idx = rng.randrange(len(frames))
                        fstart, fend = frames[target_idx]
                        flip_at = rng.randrange(fstart, fend)
                        raw[flip_at] ^= 0x40
                        with open(crash_path, "wb") as f:
                            f.write(raw)
                        recovered = parse_dump(run_cli(cli_bin, ["dump", crash_path]))
                        expected_prefix = replay_ops(epoch_base, epoch_ops[:target_idx])
                        assert recovered == expected_prefix, (
                            f"step {step} bitflip frame={target_idx}@{flip_at}: "
                            f"got {recovered}, expected {expected_prefix}"
                        )
                counts["crash_bitflip"] += 1

        # Final full dump verification
        final_dump = parse_dump(run_cli(cli_bin, ["dump", db_path]))
        assert final_dump == oracle, (final_dump, oracle)

    print(
        f"dst_test OK: {total_steps} steps passed "
        f"(put={counts['put']}, del={counts['del']}, get={counts['get']}, "
        f"compact={counts['compact']}, crash_truncate={counts['crash_truncate']}, "
        f"crash_bitflip={counts['crash_bitflip']}, live_keys={len(oracle)})"
    )


if __name__ == "__main__":
    main()
