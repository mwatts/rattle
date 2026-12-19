# rattle_os_sched

Verified deterministic OS round-robin task scheduler and FIFO ready queue in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `os_sched/src/lib.rt` are marked `#[total]`:

- `sched_init(ready, blocked)` — clears both ready and blocked queues.
- `sched_spawn(ready, blocked, pid)` — appends `pid` to `ready`, rejecting duplicates across `ready` and `blocked`.
- `sched_tick_rr(ready)` — dispatches the head task and rotates it to the tail (FIFO round-robin).
- `sched_block(ready, blocked, pid)` — moves `pid` from `ready` to `blocked`, preserving FIFO order.
- `sched_wake(ready, blocked, pid)` — moves `pid` from `blocked` to the tail of `ready`.

## Verified Theorems (`os_sched/proofs/Lib.antt`)

- `unique_pids_spawn` — spawning a fresh `pid` preserves `NoDup`.
- `unique_pids_tick_rr` — round-robin rotation preserves `NoDup`.
- `task_conservation_spawn` — spawning adds exactly 1 task.
- `task_conservation_tick_rr` — round-robin rotation preserves total task count.
- `task_conservation_block` — blocking preserves total task count across `ready` and `blocked`.
- `task_conservation_wake` — waking preserves total task count across `ready` and `blocked`.
- `fifo_order_preserved` — `tick_rr_spec (p ∷ rest) ≡ rest ++ [ p ]`.

## Build & Test

```bash
bazel build //os_sched:rattle_os_sched //os_sched/cli:os_sched_cli
python3 os_sched/tests/sched_dst.py ./bazel-bin/os_sched/cli/os_sched_cli
```
