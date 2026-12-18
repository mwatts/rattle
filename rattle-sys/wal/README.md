# rattle_wal

Verified crash-consistent write-ahead log (WAL) library, CLI, and torn-write fault-injection harness layered on `rattle_sys`.

## Components

- `BUILD.bazel` — Defines `rattle_library(name = "rattle_wal")` depending on `//:rattle_sys` and `@rattle//library/std`.
- `src/lib.rt`, `specs/Lib.antt`, `proofs/Invariants.antt`, `proofs/Lib.antt`:
  - `#[total] append_encoded`: appends `[len: u32 LE][crc32c: u32 LE][payload]` using `rattle_sys::codec::encode_record`.
  - `#[total] recover_log` & `#[total] recover_bytes`: scans concatenated framed records via `rattle_sys::codec::decode_record`, stops cleanly at the first incomplete or CRC-mismatched tail, proves equality with `rattle_sys` `recover_wal`, and proves `encode_wal result.records ≡ take result.valid_bytes buf.now`.
  - `Wal`: `File`-backed durability wrapper (`open`, `open_existing`, `append`, `sync`, `read_raw`, `recover`, `truncate_torn`) using `sync_data` and `set_len`.
- `cli/BUILD.bazel`, `cli/src/main.rt`, `cli/proofs/Lib.antt`: `wal_cli` binary supporting `append`, `recover`, and `truncate`.
- `tests/crash_test.py`: external crash and torn-write fault-injection harness testing every byte truncation `0..=file_len`, bit-flips in record #5's length/CRC/payload, and tail truncation followed by append.

## Build, Verify, and Test

```sh
bazel run //wal:rattle_wal.dev
bazel run //wal/cli:wal_cli.dev
bazel build //wal:rattle_wal //wal/cli:wal_cli
python3 wal/tests/crash_test.py ./bazel-bin/wal/cli/wal_cli
```
