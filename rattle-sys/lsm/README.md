# `rattle_lsm` — Verified Immutable Sorted Runs & 2-Way Merge Compactor

Formally verified immutable sorted LSM runs with CRC32C trailer checksums and 2-way merge compaction in Rattle with AnTT proofs, reusing `//:rattle_sys` (`codec::{encode_u32, decode_u32, encode_u64, decode_u64}` and `crc32c::crc32c`).

## Binary Run Format

```text
[magic: u32 LE = 0x524C534D]
[count: u32 LE]
count strictly-sorted entries:
  [key: u64 LE][val: u64 LE]   (16 bytes per entry)
[crc32c: u32 LE]               (CRC32C over bytes [0 .. len - 4))
```

## Verified `#[total]` Operations (`lsm/src/lib.rt`)

- `run_encode` — encodes parallel strictly-sorted `(keys, vals)` into a checksummed immutable run.
- `run_verify_checksum` — verifies magic word and trailing CRC32C checksum over `[0 .. len - 4)`.
- `run_decode` — validates magic, CRC32C trailer, exact byte length, and strict ascending key order before returning `Some(RunData)`.
- `merge_runs` — 2-way merge of two strictly sorted runs where `newer` wins on duplicate keys.
- `is_sorted_keys` — `O(n)` strict ascending key order validator.

## AnTT Specifications & Theorems

- `SortedKeys` (`lsm/specs/Lib.antt`) — strict ascending key invariant.
- `verify_encode_run_checksum` (`lsm/proofs/Lib.antt`) — every encoded run passes `verify_run_checksum_spec` (`run_verify_checksum` round-trip).
- `merge_preserves_sorted` / `merge_runs-returns-clause-sorted` — merging two sorted runs always produces a strictly sorted run.
- `merge_preserves_latest` / `merge_runs-returns-clause-latest` — looking up any key in the merged run returns `newer`'s value if present, otherwise `older`'s value.
- Checked cleanly under AnTT with no admitted proofs, unchecked overrides, or custom postulates.

## Build & Test

```bash
bazel build //lsm:rattle_lsm //lsm/cli:lsm_cli
python3 lsm/tests/lsm_dst.py ./bazel-bin/lsm/cli/lsm_cli
```

`lsm/tests/lsm_dst.py` runs a 500-step randomized compaction and corruption deterministic simulation test covering encode/decode round-trips, 2-way merge against a Python reference model (`newer` wins), bit-flip corruption rejection, and truncation rejection.
