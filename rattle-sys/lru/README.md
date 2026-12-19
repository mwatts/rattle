# rattle_lru

Verified fixed-capacity LRU page-cache eviction policy (`LRU_CAP = 4`) in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `lru/src/lib.rt` are marked `#[total]`:

- `lru_init(cache)` — clears all entries.
- `lru_get(cache, key)` — returns `Some(val)` and promotes the entry to MRU (index `0`) on hit; returns `None` unchanged on miss.
- `lru_put(cache, key, val)` — inserts or updates `(key, val)` at MRU; evicts the LRU tail and returns `Some(evicted_key)` on miss when full.

## Verified Theorems (`lru/proofs/Lib.antt`)

- `unique_keys_get`, `unique_keys_put` — preserve `NoDupKeys`.
- `capacity_bounded_put` — preserves `length cache ≤ 4`.
- `mru_on_access_get`, `mru_on_access_put` — hit or put places `key` at the MRU head (`Some key`).
- `lru_evicts_oldest` — on miss when full, returns `last_key cache`.

## Build & Test

```bash
bazel build //lru:rattle_lru //lru/cli:lru_cli
python3 lru/tests/lru_dst.py ./bazel-bin/lru/cli/lru_cli
```
