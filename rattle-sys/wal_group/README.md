# rattle_wal_group

Verified group-commit WAL batcher in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `wal_group/src/lib.rt` are marked `#[total]`:

- `gc_init(s)` — initializes `(committed_lsn = 0, next_lsn = 1, pending = [])`.
- `gc_enqueue(s)` — assigns `next_lsn` to a pending entry and increments `next_lsn`.
- `gc_flush(s)` — flushes all pending entries atomically, advancing `committed_lsn = next_lsn - 1` when non-empty.

## Verified Theorems (`wal_group/proofs/Lib.antt`)

- `committed_le_next_init`, `committed_le_next_enqueue`, `committed_le_next_flush` — preserve `committed_lsn < next_lsn`.
- `lsn_monotone_enqueue` — `gc_enqueue` never decreases `next_lsn`.
- `lsn_monotone_flush` — `gc_flush` never decreases `committed_lsn`.
- `flush_clears_pending` — `gc_flush` leaves `pending` empty.

## Build & Test

```bash
bazel build //wal_group:rattle_wal_group //wal_group/cli:wal_group_cli
python3 wal_group/tests/wal_group_dst.py ./bazel-bin/wal_group/cli/wal_group_cli
```
