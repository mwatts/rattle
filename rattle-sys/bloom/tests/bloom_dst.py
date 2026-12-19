#!/usr/bin/env python3
"""500-step randomized Bloom filter DST harness for bloom_cli."""

import os
import random
import subprocess
import sys
import tempfile

BLOOM_BYTES = 32
CRC32C_POLY = 0x82F63B78


def crc32c(data: bytes) -> int:
    c = 0xFFFFFFFF
    for b in data:
        c ^= b
        for _ in range(8):
            if c & 1:
                c = (c >> 1) ^ CRC32C_POLY
            else:
                c >>= 1
    return c ^ 0xFFFFFFFF


def hash_positions(key: bytes):
    h = crc32c(key)
    p0 = h & 0xFF
    p1 = (h >> 8) & 0xFF
    p2 = (p0 + p1) & 0xFF
    return p0, p1, p2


class BloomModel:
    def __init__(self):
        self.bytes = bytearray(BLOOM_BYTES)
        self.inserted = set()

    def insert(self, key: bytes):
        for p in hash_positions(key):
            self.bytes[p // 8] |= 1 << (p % 8)
        self.inserted.add(key)

    def may_contain(self, key: bytes) -> bool:
        return all((self.bytes[p // 8] & (1 << (p % 8))) != 0 for p in hash_positions(key))

    def union(self, other: "BloomModel"):
        for i in range(BLOOM_BYTES):
            self.bytes[i] |= other.bytes[i]
        self.inserted |= other.inserted


def run_cli(cli_bin, args):
    proc = subprocess.run([cli_bin, *args], capture_output=True, text=True)
    if proc.returncode != 0:
        raise AssertionError(
            f"bloom_cli {args} exited {proc.returncode}:\nstdout:\n{proc.stdout}\nstderr:\n{proc.stderr}"
        )
    return proc.stdout.strip()


def main():
    cli_bin = sys.argv[1] if len(sys.argv) > 1 else "./bazel-bin/bloom/cli/bloom_cli"
    if not os.path.exists(cli_bin):
        raise SystemExit(f"bloom_cli binary not found: {cli_bin}")

    rng = random.Random(20261218)
    total_steps = 500
    alphabet = "abcdefghijklmnopqrstuvwxyz0123456789"

    def rand_key():
        return "".join(rng.choice(alphabet) for _ in range(rng.randint(1, 16)))

    counts = {
        "insert": 0,
        "query_present": 0,
        "query_absent": 0,
        "false_positives": 0,
        "false_negatives": 0,
        "union": 0,
    }

    with tempfile.TemporaryDirectory(prefix="rattle_bloom_dst_") as tmpdir:
        paths = [os.path.join(tmpdir, "a.bf"), os.path.join(tmpdir, "b.bf")]
        models = [BloomModel(), BloomModel()]
        for p in paths:
            assert run_cli(cli_bin, ["init", p]) == "initialized"

        for step in range(total_steps):
            choice = rng.random()

            if choice < 0.35:
                idx = rng.randrange(2)
                # Keep sets reasonably sized so the 256-bit filter isn't 100% saturated.
                if len(models[idx].inserted) >= 40:
                    assert run_cli(cli_bin, ["init", paths[idx]]) == "initialized"
                    models[idx] = BloomModel()
                k = rand_key()
                assert run_cli(cli_bin, ["insert", paths[idx], k]) == "inserted"
                models[idx].insert(k.encode("utf-8"))
                counts["insert"] += 1

            elif choice < 0.85:
                idx = rng.randrange(2)
                if models[idx].inserted and rng.random() < 0.5:
                    k = rng.choice(sorted(models[idx].inserted)).decode("utf-8")
                    present = True
                else:
                    k = rand_key()
                    present = k.encode("utf-8") in models[idx].inserted
                expected = models[idx].may_contain(k.encode("utf-8"))
                out = run_cli(cli_bin, ["query", paths[idx], k])
                got = out == "MAY_CONTAIN"
                assert got == expected, f"step {step} query({k}): got {out}, expected {expected}"
                if present:
                    counts["query_present"] += 1
                    if not got:
                        counts["false_negatives"] += 1
                else:
                    counts["query_absent"] += 1
                    if got:
                        counts["false_positives"] += 1

            else:
                dst, src = (0, 1) if rng.random() < 0.5 else (1, 0)
                assert run_cli(cli_bin, ["union", paths[dst], paths[src]]) == "unioned"
                models[dst].union(models[src])
                with open(paths[dst], "rb") as f:
                    raw = f.read()
                assert raw == bytes(models[dst].bytes), f"step {step}: union bytes mismatch"
                counts["union"] += 1

        # Verify exact bitset equivalence for both filters at end.
        for idx in range(2):
            with open(paths[idx], "rb") as f:
                raw = f.read()
            assert raw == bytes(models[idx].bytes), f"final filter {idx} mismatch"

    assert counts["false_negatives"] == 0, counts
    fp_rate = counts["false_positives"] / max(1, counts["query_absent"])
    print(
        f"bloom_dst OK: {total_steps} steps passed "
        f"(insert={counts['insert']}, query_present={counts['query_present']}, "
        f"query_absent={counts['query_absent']}, false_negatives={counts['false_negatives']}, "
        f"false_positives={counts['false_positives']}, fp_rate={fp_rate:.4f}, union={counts['union']})"
    )


if __name__ == "__main__":
    main()
