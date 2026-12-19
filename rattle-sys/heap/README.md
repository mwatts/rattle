# rattle_heap

Verified fixed-block slab / free-list allocator (`SLAB_CAP = 16`) in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `heap/src/lib.rt` are marked `#[total]`:

- `slab_init(s)` — initializes all 16 slots as free and pushes `15..=0` onto `free_list`.
- `slab_alloc(s)` — pops a free slot, marks it allocated (`1`), and returns `Some(idx)`.
- `slab_free(s, idx)` — frees allocated slot `idx`, rejecting out-of-bounds and double-free attempts.
- `slab_used_count(s)` — counts currently allocated slots.

## Verified Theorems (`heap/proofs/Lib.antt`)

- `no_double_alloc`, `no_double_alloc_other` — marking a slot used sets it to `1` without disturbing other slots.
- `free_restores_slot`, `free_restores_other` — freeing a slot restores it to `0` without disturbing other slots.
- `slab_conservation` — `used_count_spec used + free_count_spec used ≡ length used` for every `ValidSlab`.
- `valid_slot_bounds` — `idx < SLAB_CAP → idx < 16`.

## Build & Test

```bash
bazel build //heap:rattle_heap //heap/cli:heap_cli
python3 heap/tests/heap_dst.py ./bazel-bin/heap/cli/heap_cli
```
