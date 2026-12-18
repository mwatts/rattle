#!/usr/bin/env python3
"""External crash and torn-write fault-injection harness for wal_cli."""

import os
import shutil
import subprocess
import sys
import tempfile


def run_cli(cli_bin, args):
    proc = subprocess.run([cli_bin, *args], capture_output=True, text=True)
    if proc.returncode != 0:
        raise AssertionError(
            f"wal_cli {args} failed with exit {proc.returncode}:\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout


def parse_recover_output(stdout):
    lines = stdout.splitlines()
    if not lines:
        raise AssertionError("wal_cli recover produced empty output")
    footer = lines[-1]
    records = lines[:-1]
    parts = footer.split()
    if len(parts) != 2 or not parts[0].startswith("valid_bytes=") or not parts[1].startswith("dropped_bytes="):
        raise AssertionError(f"unexpected recover footer: {footer!r}")
    valid_bytes = int(parts[0].split("=", 1)[1])
    dropped_bytes = int(parts[1].split("=", 1)[1])
    return records, valid_bytes, dropped_bytes


def main():
    cli_bin = sys.argv[1] if len(sys.argv) > 1 else "./bazel-bin/wal/cli/wal_cli"
    if not os.path.exists(cli_bin):
        raise SystemExit(f"wal_cli binary not found: {cli_bin}")

    expected_records = [f"rec-{i}" for i in range(1, 11)]
    record_frame_sizes = [8 + len(r.encode("utf-8")) for r in expected_records]
    cumulative_boundaries = [0]
    for sz in record_frame_sizes:
        cumulative_boundaries.append(cumulative_boundaries[-1] + sz)

    with tempfile.TemporaryDirectory(prefix="rattle_wal_crash_") as tmpdir:
        base_log = os.path.join(tmpdir, "wal.log")

        # 1. Append rec-1 .. rec-10 using wal_cli
        for rec in expected_records:
            out = run_cli(cli_bin, ["append", base_log, rec])
            assert f"appended_bytes={8 + len(rec.encode('utf-8'))}" in out, out

        with open(base_log, "rb") as f:
            full_bytes = f.read()
        file_len = len(full_bytes)
        assert file_len == cumulative_boundaries[-1], (file_len, cumulative_boundaries[-1])

        # Verify clean full recovery
        recs, valid_b, dropped_b = parse_recover_output(run_cli(cli_bin, ["recover", base_log]))
        assert recs == expected_records, (recs, expected_records)
        assert valid_b == file_len and dropped_b == 0, (valid_b, dropped_b, file_len)

        # 2. Byte-by-byte torn-write test across EVERY byte offset 0..=file_len
        torn_log = os.path.join(tmpdir, "torn.log")
        for offset in range(file_len + 1):
            with open(torn_log, "wb") as f:
                f.write(full_bytes[:offset])
            recs, valid_b, dropped_b = parse_recover_output(run_cli(cli_bin, ["recover", torn_log]))

            expected_count = sum(1 for b in cumulative_boundaries[1:] if b <= offset)
            expected_prefix = expected_records[:expected_count]
            expected_valid = cumulative_boundaries[expected_count]

            assert recs == expected_prefix, (
                f"offset={offset}: expected prefix {expected_prefix}, got {recs}"
            )
            assert valid_b == expected_valid, (
                f"offset={offset}: expected valid_bytes={expected_valid}, got {valid_b}"
            )
            assert dropped_b == offset - expected_valid, (
                f"offset={offset}: expected dropped_bytes={offset - expected_valid}, got {dropped_b}"
            )

        # 3. Single-byte bit-flip corruption test inside record #5 (index 4):
        #    test flipping a byte in length header, CRC header, and payload.
        rec5_start = cumulative_boundaries[4]
        rec5_end = cumulative_boundaries[5]
        corrupt_offsets = [
            ("len_header", rec5_start + 0),
            ("crc_header", rec5_start + 4),
            ("payload", rec5_start + 8),
        ]
        corrupt_log = os.path.join(tmpdir, "corrupt.log")
        for label, flip_idx in corrupt_offsets:
            assert rec5_start <= flip_idx < rec5_end
            mutated = bytearray(full_bytes)
            mutated[flip_idx] ^= 0x01
            with open(corrupt_log, "wb") as f:
                f.write(mutated)
            recs, valid_b, dropped_b = parse_recover_output(run_cli(cli_bin, ["recover", corrupt_log]))
            assert recs == expected_records[:4], (
                f"{label} flip at {flip_idx}: expected {expected_records[:4]}, got {recs}"
            )
            assert valid_b == rec5_start, (valid_b, rec5_start)
            assert dropped_b == file_len - rec5_start, (dropped_b, file_len - rec5_start)

        # 4. Tail-truncate + subsequent append test
        trunc_log = os.path.join(tmpdir, "trunc.log")
        cut_point = cumulative_boundaries[6] + 5  # 6 full records + 5 torn bytes of record #7
        with open(trunc_log, "wb") as f:
            f.write(full_bytes[:cut_point])

        trunc_out = run_cli(cli_bin, ["truncate", trunc_log])
        assert f"valid_bytes={cumulative_boundaries[6]}" in trunc_out, trunc_out
        assert "dropped_bytes=5" in trunc_out, trunc_out
        assert "records=6" in trunc_out, trunc_out
        assert os.path.getsize(trunc_log) == cumulative_boundaries[6]

        run_cli(cli_bin, ["append", trunc_log, "rec-after-truncate"])
        recs, valid_b, dropped_b = parse_recover_output(run_cli(cli_bin, ["recover", trunc_log]))
        assert recs == expected_records[:6] + ["rec-after-truncate"], recs
        assert dropped_b == 0 and valid_b == os.path.getsize(trunc_log), (valid_b, dropped_b)

    print(
        f"crash_test OK: {file_len + 1} byte-truncation offsets, "
        f"{len(corrupt_offsets)} record-#5 bit-flip sites, and tail-truncate+append passed"
    )


if __name__ == "__main__":
    main()
