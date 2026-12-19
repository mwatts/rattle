# rattle_ipc

Verified capability-checked bounded FIFO microkernel IPC channel (`IPC_CAP = 8`) in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `ipc/src/lib.rt` are marked `#[total]`:

- `ipc_init(ch)` — resets capabilities to `0` and clears the message queue.
- `ipc_grant_cap(ch, send_cap, recv_cap)` — grants or revokes send/receive capability tokens (`0` revokes).
- `ipc_send(ch, sender_cap, msg)` — enqueues `msg` if authorized and below `IPC_CAP`; rejects without mutation otherwise.
- `ipc_recv(ch, recv_cap)` — dequeues the oldest message if authorized and non-empty; returns `None` without mutation otherwise.

## Verified Theorems (`ipc/proofs/Lib.antt`)

- `capability_required_send`, `capability_required_recv` — unauthorized calls fail without mutating the channel.
- `fifo_delivery_send`, `fifo_delivery_recv` — authorized sends append to tail; authorized receives dequeue from head.
- `bounded_channel_send`, `bounded_channel_recv` — preserve `length queue ≤ IPC_CAP`.

## Build & Test

```bash
bazel build //ipc:rattle_ipc //ipc/cli:ipc_cli
python3 ipc/tests/ipc_dst.py ./bazel-bin/ipc/cli/ipc_cli
```
