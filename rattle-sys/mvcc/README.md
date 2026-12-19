# rattle_mvcc

Verified single-key MVCC snapshot version chain in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `mvcc/src/lib.rt` are marked `#[total]`:

- `mvcc_put(chain, ts, val)` — inserts `(ts, val)` into a strictly descending timestamp chain, replacing any existing entry at `ts`.
- `mvcc_read(chain, read_ts)` — returns the newest value with `version.ts <= read_ts`.
- `mvcc_gc(chain, min_active_ts)` — retains every version with `ts > min_active_ts` plus the newest version with `ts <= min_active_ts`, dropping strictly superseded older versions.

## Verified Theorems (`mvcc/proofs/Lib.antt`)

- `insert_preserves_descending` — `mvcc_put` preserves strict `DescendingTs`.
- `gc_preserves_descending` — `mvcc_gc` preserves strict `DescendingTs`.
- `read_after_write_ts` — reading at `ts` after writing `(ts, val)` returns `Some val`.
- `gc_preserves_visible` — for every `read_ts >= min_active_ts`, `read_spec (gc_spec min_active_ts vs) read_ts == read_spec vs read_ts`.

## Build & Test

```bash
bazel build //mvcc:rattle_mvcc //mvcc/cli:mvcc_cli
python3 mvcc/tests/mvcc_dst.py ./bazel-bin/mvcc/cli/mvcc_cli
```
