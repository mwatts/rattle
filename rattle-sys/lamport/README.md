# rattle_lamport

Verified Lamport logical clock in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `lamport/src/lib.rt` are marked `#[total]`:

- `clock_init()` — returns `0`.
- `clock_tick(c)` — returns `Some(c + 1)` on local event (`None` on overflow).
- `clock_recv(local, msg)` — returns `Some(max(local, msg) + 1)` on message receipt (`None` on overflow).
- `clock_happens_before(a, b)` — returns `a < b`.

## Verified Theorems (`lamport/proofs/Lib.antt`)

- `tick_strict_monotone` — `c < clock_tick_spec c`.
- `recv_gt_local` — `local < clock_recv_spec local msg`.
- `recv_gt_msg` — `msg < clock_recv_spec local msg`.
- `happens_before_transitive` — `a < b → b < c → a < c`.
- `happens_before_irrefl` — `a < a → ⊥`.

## Build & Test

```bash
bazel build //lamport:rattle_lamport //lamport/cli:lamport_cli
python3 lamport/tests/lamport_dst.py ./bazel-bin/lamport/cli/lamport_cli
```
