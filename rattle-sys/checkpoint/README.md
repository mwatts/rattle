# rattle_checkpoint

Verified database checkpointing and WAL truncation safety in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `checkpoint/src/lib.rt` are marked `#[total]`:

- `cp_init(s)` — initializes `(cp_lsn = 0, committed_lsn = 0, wal_lsns = [])`.
- `cp_append(s, lsn)` — appends a WAL record LSN and advances `committed_lsn` monotonically.
- `cp_advance(s, target)` — advances `cp_lsn` monotonically up to `min(target, committed_lsn)`.
- `cp_truncate_wal(s)` — removes WAL entries with `lsn <= cp_lsn` while preserving all entries with `lsn > cp_lsn`.

## Verified Theorems (`checkpoint/proofs/Lib.antt`)

- `checkpoint_monotone` — `cp_lsn ≤ cp_advance_spec cp_lsn committed target`.
- `checkpoint_le_committed` — `cp_lsn ≤ committed → cp_advance_spec cp_lsn committed target ≤ committed`.
- `wal_truncation_safe` — every entry with `cp_lsn < lsn` survives `cp_truncate_wal`.
- `wal_truncation_drops_le` — every entry with `lsn ≤ cp_lsn` is removed by `cp_truncate_wal`.

## Build & Test

```bash
bazel build //checkpoint:rattle_checkpoint //checkpoint/cli:checkpoint_cli
python3 checkpoint/tests/checkpoint_dst.py ./bazel-bin/checkpoint/cli/checkpoint_cli
```
