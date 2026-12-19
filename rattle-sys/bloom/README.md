# `rattle_bloom` — Verified 256-bit Bloom Filter

A formally verified 256-bit (32-byte) Bloom filter in Rattle with AnTT proofs, using `k = 3` Kirsch-Mitzenmacher double-hash positions derived from `rattle_sys::crc32c::crc32c`.

## Hash Positions

For `h = crc32c(key)`:
- `p0 = h & 0xFF` (`h % 256`)
- `p1 = (h >> 8) & 0xFF` (`(h / 256) % 256`)
- `p2 = (p0 + p1) & 0xFF` (`(p0 + p1) % 256`)

## Verified `#[total]` Operations (`bloom/src/lib.rt`)

- `bloom_init` — zeroes all 32 bytes (`replicate 32 0`).
- `bloom_insert` — sets bits `p0`, `p1`, `p2` for `key`, guaranteeing `no_false_negatives` and monotonicity for all previously inserted keys.
- `bloom_may_contain` — tests bits `p0`, `p1`, `p2` for `key`.
- `bloom_union` — bitwise OR merge of two 32-byte filters, preserving membership from both inputs.
- `set_bit`, `get_bit` — verified single-bit operations over `[u8; 32]`.

## AnTT Specifications & Theorems

- `no_false_negatives` (`bloom_insert-returns-clause-no_false_negatives` + `bloom/proofs/Lib.antt`) — after inserting `key`, `bloom_may_contain_spec` returns `true` for `key`.
- `bloom_insert_preserves` (`bloom_insert-returns-clause-preserves`) — inserting any key never clears a previously matching key's membership.
- `bloom_union_preserves_left` & `bloom_union_preserves_right` (`bloom/proofs/Lib.antt`) — union preserves all matching keys from both left and right filters.
- Checked cleanly under AnTT with no admitted proofs, unchecked overrides, or custom postulates.

## Build & Test

```bash
bazel build //bloom:rattle_bloom //bloom/cli:bloom_cli
python3 bloom/tests/bloom_dst.py ./bazel-bin/bloom/cli/bloom_cli
```

`bloom/tests/bloom_dst.py` runs a 500-step randomized deterministic simulation test inserting, querying, and unioning keys against an exact Python bitset reference model, asserting **0 false negatives** and reporting the empirical false-positive rate.
