# rattle_db

Unified verified mini-DB engine composing `rattle_lsm`, `rattle_bloom`, `rattle_manifest`, `rattle_mvcc`, and `rattle_wal`.

## Operations

All operations in `db/src/lib.rt` are marked `#[total]`:

- `db_put(keys, vals, key, val)` — inserts `(key, val)` into strictly sorted parallel memtable slices.
- `lookup_mem(keys, vals, target)` — linear lookup over parallel memtable slices.
- `db_get_at(mem_keys, mem_vals, runs, key)` — checks memtable first, then scans flushed LSM runs newest-to-oldest with Bloom filter short-circuiting.
- `db_flush_run(run_id, level, keys, vals)` — encodes memtable as a CRC32C-framed LSM run plus a 256-bit Bloom filter.
- `db_compact_pair(merged_id, level, older, newer)` — performs 2-way LSM merge compaction (newer wins) and Bloom filter union.
- `db_recover(manifest_wal)` — replays the CRC32C manifest WAL into the recovered live `VersionSet`.
- `db_snapshot_put` / `db_snapshot_read` / `db_snapshot_gc` — MVCC snapshot version chain operations.

## Verified Theorems (`db/proofs/Lib.antt`)

- `db_get_after_put` — reading `k` after `db_put` returns `Some v`.
- `db_flush_preserves_reads` — flushing memtable to a new newest LSM run preserves `db_get_spec` for every key.
- `db_compact_preserves_reads` — compacting the two newest runs via `rattle_lsm::merge_runs` preserves `lookup_runs_spec` for every key (reusing `rattle_lsm.proofs.merge_preserves_latest`).

## Build & Test

```bash
bazel build //db:rattle_db //db/cli:db_cli
python3 db/tests/db_dst.py ./bazel-bin/db/cli/db_cli
```
