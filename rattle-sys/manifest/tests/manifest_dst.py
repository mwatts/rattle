#!/usr/bin/env python3
"""500-step randomized crash DST harness for manifest_cli."""

import os
import random
import subprocess
import sys
import tempfile


def run_cli(cli_bin, args, expect_code=0):
    proc = subprocess.run([cli_bin, *args], capture_output=True, text=True)
    if proc.returncode != expect_code:
        raise AssertionError(
            f"manifest_cli {args} exited {proc.returncode} (expected {expect_code}):\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout


def parse_dump(stdout):
    vs = {}
    for line in stdout.splitlines():
        rs, ls = line.split("=", 1)
        rid, lvl = int(rs), int(ls)
        assert rid not in vs, f"duplicate run_id {rid} in dump"
        vs[rid] = lvl
    return vs


def parse_frames(raw):
    frames = []
    pos = 0
    while pos + 8 <= len(raw):
        flen = int.from_bytes(raw[pos : pos + 4], "little")
        if pos + 8 + flen > len(raw):
            break
        frames.append((pos, pos + 8 + flen))
        pos += 8 + flen
    return frames, pos


def main():
    cli_bin = sys.argv[1] if len(sys.argv) > 1 else "./bazel-bin/manifest/cli/manifest_cli"
    if not os.path.exists(cli_bin):
        raise SystemExit(f"manifest_cli binary not found: {cli_bin}")

    rng = random.Random(20261218)
    total_steps = 500

    with tempfile.TemporaryDirectory(prefix="rattle_manifest_dst_") as tmpdir:
        mpath = os.path.join(tmpdir, "MANIFEST.wal")
        crash_path = os.path.join(tmpdir, "crash.wal")

        vs = {}
        history = [{}]  # history[i] = state after i committed edits
        next_id = 1

        counts = {
            "add_run": 0,
            "compact": 0,
            "crash_truncate": 0,
            "crash_bitflip": 0,
        }

        for step in range(total_steps):
            choice = rng.random()

            if choice < 0.42 or len(vs) < 2:
                rid = next_id
                next_id += 1
                lvl = rng.randint(0, 3)
                out = run_cli(cli_bin, ["add_run", mpath, str(rid), str(lvl)]).strip()
                assert out.startswith("committed "), out
                vs[rid] = lvl
                history.append(dict(vs))
                counts["add_run"] += 1

            elif choice < 0.72:
                k = rng.randint(1, min(4, len(vs)))
                rems = rng.sample(sorted(vs.keys()), k)
                new_id = next_id
                next_id += 1
                new_lvl = rng.randint(1, 4)
                out = run_cli(
                    cli_bin, ["compact", mpath, str(new_id), str(new_lvl), *[str(r) for r in rems]]
                ).strip()
                assert out.startswith("committed "), out
                for r in rems:
                    vs.pop(r, None)
                vs[new_id] = new_lvl
                history.append(dict(vs))
                counts["compact"] += 1

            elif choice < 0.86:
                with open(mpath, "rb") as f:
                    raw = f.read()
                cut = rng.randint(0, len(raw))
                with open(crash_path, "wb") as f:
                    f.write(raw[:cut])
                recovered = parse_dump(run_cli(cli_bin, ["dump", crash_path]))
                assert recovered in history, (
                    f"step {step} crash_truncate(cut={cut}) produced torn state {recovered}"
                )
                counts["crash_truncate"] += 1

            else:
                with open(mpath, "rb") as f:
                    raw = bytearray(f.read())
                frames, consumed = parse_frames(raw)
                assert consumed == len(raw)
                assert len(frames) == len(history) - 1
                target_idx = rng.randrange(len(frames))
                fstart, fend = frames[target_idx]
                flip_at = rng.randrange(fstart, fend)
                raw[flip_at] ^= 0x40
                with open(crash_path, "wb") as f:
                    f.write(raw)
                recovered = parse_dump(run_cli(cli_bin, ["dump", crash_path]))
                assert recovered == history[target_idx], (
                    f"step {step} bitflip frame={target_idx}@{flip_at}: "
                    f"got {recovered}, expected {history[target_idx]}"
                )
                counts["crash_bitflip"] += 1

        final_vs = parse_dump(run_cli(cli_bin, ["dump", mpath]))
        assert final_vs == history[-1], (final_vs, history[-1])

    print(
        f"manifest_dst OK: {total_steps} steps passed "
        f"(add_run={counts['add_run']}, compact={counts['compact']}, "
        f"crash_truncate={counts['crash_truncate']}, crash_bitflip={counts['crash_bitflip']}, "
        f"final_runs={len(final_vs)})"
    )


if __name__ == "__main__":
    main()
