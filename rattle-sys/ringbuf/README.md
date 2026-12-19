# rattle_ringbuf

Verified fixed-capacity FIFO SPSC ring buffer (`RB_CAP = 8`) in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `ringbuf/src/lib.rt` are marked `#[total]`:

- `rb_init(rb)` — zero-initializes the buffer with `head = 0`, `count = 0`.
- `rb_len(rb)` — returns the current element count.
- `rb_push(rb, val)` — appends `val` at `(head + count) % 8`; rejects pushes when full without mutating state.
- `rb_pop(rb)` — removes and returns the oldest item at `head`, advancing `head = (head + 1) % 8`.

## Verified Theorems (`ringbuf/proofs/Lib.antt`)

- `bounds_valid_push` / `bounds_valid_pop` — preserve `head < 8` and `count ≤ 8`.
- `full_rejects_push` — `count ≡ 8` returns `false` and leaves `(buf, head, count)` unchanged.
- `fifo_push_exact` — pushing appends `val` to the logical FIFO queue `to_queue buf head count`.
- `fifo_push_pop_exact` — popping extracts the exact head element of `to_queue`.

## Build & Test

```bash
bazel build //ringbuf:rattle_ringbuf //ringbuf/cli:ringbuf_cli
python3 ringbuf/tests/ringbuf_dst.py ./bazel-bin/ringbuf/cli/ringbuf_cli
```
