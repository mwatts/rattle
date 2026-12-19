#!/usr/bin/env python3
"""500-step randomized fuzz and corruption DST harness for page_cli."""

import os
import random
import struct
import subprocess
import sys
import tempfile

PAGE_SIZE = 4096
HEADER_SIZE = 16
SLOT_SIZE = 8
PAGE_MAGIC = 0x52504147


def run_cli(cli_bin, args, expect_code=0):
    proc = subprocess.run([cli_bin, *args], capture_output=True, text=True)
    if proc.returncode != expect_code:
        raise AssertionError(
            f"page_cli {args} exited {proc.returncode} (expected {expect_code}):\n"
            f"stdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout


def parse_dump(stdout):
    lines = stdout.splitlines()
    assert lines, "empty dump output"
    hdr = lines[0]
    assert hdr.startswith("header "), f"bad header line: {hdr!r}"
    parts = hdr.split()
    slot_count = int(parts[1].split("=")[1])
    free_end = int(parts[2].split("=")[1])
    live = {}
    for line in lines[1:]:
        idx_s, val = line.split("=", 1)
        idx = int(idx_s)
        assert idx not in live, f"duplicate slot {idx}"
        live[idx] = val
    return slot_count, free_end, live


class PageModel:
    """Reference model matching rattle_page's 4 KiB slotted page layout."""

    def __init__(self):
        self.slots = []  # list of str | None
        self.free_end = PAGE_SIZE

    def insert(self, payload: str):
        plen = len(payload.encode("utf-8"))
        need_dir = HEADER_SIZE + (len(self.slots) + 1) * SLOT_SIZE
        if plen > self.free_end or self.free_end - plen < need_dir:
            return None
        slot = len(self.slots)
        self.free_end -= plen
        self.slots.append(payload)
        return slot

    def get(self, slot: int):
        if 0 <= slot < len(self.slots):
            return self.slots[slot]
        return None

    def delete(self, slot: int) -> bool:
        if 0 <= slot < len(self.slots) and self.slots[slot] is not None:
            self.slots[slot] = None
            return True
        return False

    def compact(self):
        used = sum(len(v.encode("utf-8")) for v in self.slots if v is not None)
        self.free_end = PAGE_SIZE - used

    def live_map(self):
        return {i: v for i, v in enumerate(self.slots) if v is not None}


def check_raw_bounds(path, expected_slot_count, expected_free_end):
    with open(path, "rb") as f:
        raw = f.read()
    assert len(raw) == PAGE_SIZE, f"page size {len(raw)} != {PAGE_SIZE}"
    magic, _crc, slot_count, free_end = struct.unpack_from("<IIII", raw, 0)
    assert magic == PAGE_MAGIC, f"bad magic {magic:#x}"
    assert slot_count == expected_slot_count, (slot_count, expected_slot_count)
    assert free_end == expected_free_end, (free_end, expected_free_end)
    assert HEADER_SIZE + slot_count * SLOT_SIZE <= free_end <= PAGE_SIZE
    intervals = []
    for i in range(slot_count):
        off, length = struct.unpack_from("<II", raw, HEADER_SIZE + i * SLOT_SIZE)
        if off == 0:
            assert length == 0, f"tombstone slot {i} has nonzero len {length}"
        else:
            assert free_end <= off and off + length <= PAGE_SIZE, (i, off, length, free_end)
            intervals.append((off, off + length, i))
    intervals.sort()
    for a, b in zip(intervals, intervals[1:]):
        assert a[1] <= b[0], f"overlapping payloads: {a} and {b}"


def main():
    cli_bin = sys.argv[1] if len(sys.argv) > 1 else "./bazel-bin/page/cli/page_cli"
    if not os.path.exists(cli_bin):
        raise SystemExit(f"page_cli binary not found: {cli_bin}")

    rng = random.Random(20261218)
    total_steps = 500
    alphabet = "abcdefghijklmnopqrstuvwxyz0123456789_"

    with tempfile.TemporaryDirectory(prefix="rattle_page_dst_") as tmpdir:
        page_path = os.path.join(tmpdir, "page.bin")
        corrupt_path = os.path.join(tmpdir, "corrupt.bin")

        # 1. Initialize empty page.
        out = run_cli(cli_bin, ["init", page_path]).strip()
        assert out == "initialized", out
        assert run_cli(cli_bin, ["verify", page_path]).strip() == "OK"
        model = PageModel()
        check_raw_bounds(page_path, 0, PAGE_SIZE)

        counts = {
            "insert_ok": 0,
            "insert_full": 0,
            "get": 0,
            "delete_ok": 0,
            "delete_miss": 0,
            "compact": 0,
            "corrupt_rejected": 0,
        }

        # 2. 500 randomized steps against reference model.
        for step in range(total_steps):
            choice = rng.random()

            if choice < 0.42:
                # Insert small, medium, or large payloads to exercise page-full handling.
                r = rng.random()
                if r < 0.12:
                    plen = rng.randint(500, 1200)
                elif r < 0.20:
                    plen = 0
                else:
                    plen = rng.randint(1, 120)
                payload = "".join(rng.choice(alphabet) for _ in range(plen))
                expected = model.insert(payload)
                out = run_cli(cli_bin, ["insert", page_path, payload]).strip()
                if expected is None:
                    assert out == "FULL", f"step {step}: expected FULL, got {out!r}"
                    counts["insert_full"] += 1
                else:
                    assert out == f"inserted slot={expected}", (
                        f"step {step}: expected slot={expected}, got {out!r}"
                    )
                    counts["insert_ok"] += 1

            elif choice < 0.62:
                if model.slots and rng.random() < 0.85:
                    slot = rng.randrange(len(model.slots))
                else:
                    slot = rng.randint(0, len(model.slots) + 5)
                expected = model.get(slot)
                out = run_cli(cli_bin, ["get", page_path, str(slot)])
                if out.endswith("\n"):
                    out = out[:-1]
                if expected is None:
                    assert out == "NOT_FOUND", f"step {step} get({slot}): got {out!r}"
                else:
                    assert out == expected, f"step {step} get({slot}): got {out!r}, expected {expected!r}"
                counts["get"] += 1

            elif choice < 0.78:
                if model.slots and rng.random() < 0.80:
                    slot = rng.randrange(len(model.slots))
                else:
                    slot = rng.randint(0, len(model.slots) + 5)
                expected = model.delete(slot)
                out = run_cli(cli_bin, ["delete", page_path, str(slot)]).strip()
                if expected:
                    assert out == f"deleted slot={slot}", f"step {step} delete({slot}): got {out!r}"
                    counts["delete_ok"] += 1
                else:
                    assert out == "NOT_FOUND", f"step {step} delete({slot}): got {out!r}"
                    counts["delete_miss"] += 1

            elif choice < 0.88:
                model.compact()
                out = run_cli(cli_bin, ["compact", page_path]).strip()
                assert out == f"compacted slots={len(model.slots)} free_end={model.free_end}", (
                    f"step {step} compact: got {out!r}"
                )
                counts["compact"] += 1

            else:
                # Corrupt a random byte in the page and verify rejection.
                with open(page_path, "rb") as f:
                    raw = bytearray(f.read())
                flip_at = rng.randrange(PAGE_SIZE)
                raw[flip_at] ^= 1 << rng.randrange(8)
                with open(corrupt_path, "wb") as f:
                    f.write(raw)
                vout = run_cli(cli_bin, ["verify", corrupt_path], expect_code=1).strip()
                assert vout == "CORRUPT", f"step {step} verify corrupt@{flip_at}: got {vout!r}"
                gout = run_cli(cli_bin, ["get", corrupt_path, "0"], expect_code=1).strip()
                assert gout == "CORRUPT", f"step {step} get corrupt@{flip_at}: got {gout!r}"
                counts["corrupt_rejected"] += 1

            # Verify dump & raw layout invariants every 25 steps (and at end).
            if step % 25 == 0 or step == total_steps - 1:
                sc, fe, live = parse_dump(run_cli(cli_bin, ["dump", page_path]))
                assert sc == len(model.slots), (step, sc, len(model.slots))
                assert fe == model.free_end, (step, fe, model.free_end)
                assert live == model.live_map(), (step, live, model.live_map())
                check_raw_bounds(page_path, len(model.slots), model.free_end)

        # 3. Verify page-full + delete + compact reclamation explicitly.
        reclaim_path = os.path.join(tmpdir, "reclaim.bin")
        run_cli(cli_bin, ["init", reclaim_path])
        big_a = "A" * 2000
        big_b = "B" * 2000
        assert run_cli(cli_bin, ["insert", reclaim_path, big_a]).strip() == "inserted slot=0"
        assert run_cli(cli_bin, ["insert", reclaim_path, big_b]).strip() == "inserted slot=1"
        assert run_cli(cli_bin, ["insert", reclaim_path, "C" * 100]).strip() == "FULL"
        assert run_cli(cli_bin, ["delete", reclaim_path, "0"]).strip() == "deleted slot=0"
        # Still full before compaction because slot 0's space is not yet reclaimed.
        assert run_cli(cli_bin, ["insert", reclaim_path, "C" * 100]).strip() == "FULL"
        cout = run_cli(cli_bin, ["compact", reclaim_path]).strip()
        assert cout == f"compacted slots=2 free_end={PAGE_SIZE - 2000}", cout
        assert run_cli(cli_bin, ["get", reclaim_path, "0"]).strip() == "NOT_FOUND"
        assert run_cli(cli_bin, ["get", reclaim_path, "1"]).strip() == big_b
        # Now fits easily after compaction!
        assert run_cli(cli_bin, ["insert", reclaim_path, "C" * 1000]).strip() == "inserted slot=2"
        assert run_cli(cli_bin, ["get", reclaim_path, "2"]).strip() == "C" * 1000
        assert run_cli(cli_bin, ["verify", reclaim_path]).strip() == "OK"

    print(
        f"page_dst OK: {total_steps} steps passed "
        f"(insert_ok={counts['insert_ok']}, insert_full={counts['insert_full']}, "
        f"get={counts['get']}, delete_ok={counts['delete_ok']}, "
        f"delete_miss={counts['delete_miss']}, compact={counts['compact']}, "
        f"corrupt_rejected={counts['corrupt_rejected']})"
    )


if __name__ == "__main__":
    main()
