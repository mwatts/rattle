# rattle_lock

Verified shared/exclusive (reader-writer) lock manager in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `lock/src/lib.rt` are marked `#[total]`:

- `lock_init(s)` — resets lock state to `(readers = 0, writer_id = 0)`.
- `lock_acquire_shared(s)` — acquires a shared reader lock when `writer_id == 0`.
- `lock_acquire_exclusive(s, wid)` — acquires an exclusive writer lock when `wid > 0`, `writer_id == 0`, and `readers == 0`.
- `lock_release_shared(s)` — releases one shared reader lock when `readers > 0`.
- `lock_release_exclusive(s, wid)` — releases the exclusive writer lock when held by `wid`.

## Verified Theorems (`lock/proofs/Lib.antt`)

- `mutual_exclusion_init` — initial state satisfies `MutualExclusion` (`writer_id ≢ 0 → readers ≡ 0`).
- `mutual_exclusion_acquire_shared`, `mutual_exclusion_acquire_exclusive`, `mutual_exclusion_release_shared`, `mutual_exclusion_release_exclusive` — every transition preserves `MutualExclusion`.
- `shared_compatible` — when `writer_id ≡ 0`, shared acquisition succeeds and increments `readers`.
- `exclusive_release_frees` — releasing an held exclusive lock clears `writer_id` to `0`.

## Build & Test

```bash
bazel build //lock:rattle_lock //lock/cli:lock_cli
python3 lock/tests/lock_dst.py ./bazel-bin/lock/cli/lock_cli
```
