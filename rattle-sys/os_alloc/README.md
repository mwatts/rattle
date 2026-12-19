# rattle_os_alloc

Verified bare-metal physical page-frame bitmap allocator (`TOTAL_FRAMES = 64`) in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `os_alloc/src/lib.rt` are marked `#[total]`:

- `alloc_init(frames)` — marks all 64 page frames free (`0`).
- `alloc_frame(frames)` — allocates the lowest-indexed free frame, marking it used (`1`).
- `free_frame(frames, idx)` — frees frame `idx`, rejecting out-of-bounds and double-free attempts.
- `alloc_contiguous(frames, count)` — allocates `count` contiguous free frames.
- `free_count(frames)` — counts currently free (`0`) page frames.

## Verified Theorems (`os_alloc/proofs/Lib.antt`)

- `no_double_alloc` — marking a frame used sets its slot to `1` (`get_elem? (mark_used_spec frames idx) idx ≡ Some 1`).
- `no_double_alloc_other` — marking frame `idx` leaves all other frames unchanged.
- `free_restores_frame` — freeing a frame restores its slot to `0` (`get_elem? (mark_free_spec frames idx) idx ≡ Some 0`).
- `free_restores_other` — freeing frame `idx` leaves all other frames unchanged.
- `frame_conservation` — `used_count_spec frames + free_count_spec frames ≡ length frames` for every `ValidBitmap`.

## Build & Test

```bash
bazel build //os_alloc:rattle_os_alloc //os_alloc/cli:os_alloc_cli
python3 os_alloc/tests/alloc_dst.py ./bazel-bin/os_alloc/cli/os_alloc_cli
```
