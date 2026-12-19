# rattle_cow

Verified Copy-on-Write (CoW) snapshot key-value store in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `cow/src/lib.rt` are marked `#[total]`:

- `cow_init()` — returns an empty initial snapshot.
- `cow_get(snap, key)` — looks up `key` in an immutable snapshot.
- `cow_set(snap, key, val)` — returns a new snapshot with `(key, val)` inserted or updated, leaving `snap` untouched (enforced by `&[CowEntry]` borrow).
- `cow_snapshot(snap)` — captures an immutable copy equal to `snap`.

## Verified Theorems (`cow/proofs/Lib.antt`)

- `get_after_set` — `cow_get_spec (cow_set_spec snap k v) k ≡ Some v`.
- `get_other_preserved` — `k ≢ q → cow_get_spec (cow_set_spec snap k v) q ≡ cow_get_spec snap q`.
- `snapshot_immutable` — combines `get_after_set` and `get_other_preserved` over the newly returned snapshot.

## Build & Test

```bash
bazel build //cow:rattle_cow //cow/cli:cow_cli
python3 cow/tests/cow_dst.py ./bazel-bin/cow/cli/cow_cli
```
