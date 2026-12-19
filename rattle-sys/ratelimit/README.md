# rattle_ratelimit

Verified token-bucket rate limiter in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `ratelimit/src/lib.rt` are marked `#[total]`:

- `tb_init(cap)` — creates a full bucket `(tokens = cap, cap)`.
- `tb_refill(b, add)` — adds `add` tokens, saturating at `cap`.
- `tb_take(b, cost)` — deducts `cost` tokens and returns `true` when `tokens >= cost`, or leaves `b` untouched and returns `false` otherwise.

## Verified Theorems (`ratelimit/proofs/Lib.antt`)

- `tokens_le_cap_init`, `tokens_le_cap_refill`, `tokens_le_cap_take` — preserve `tokens ≤ cap`.
- `refill_monotone` — `tb_refill` never decreases `tokens`.
- `take_deducts_exact` — authorized `tb_take` subtracts exactly `cost`.
- `insufficient_rejects` — when `tokens < cost`, `tb_take` returns `false` without mutation.

## Build & Test

```bash
bazel build //ratelimit:rattle_ratelimit //ratelimit/cli:ratelimit_cli
python3 ratelimit/tests/ratelimit_dst.py ./bazel-bin/ratelimit/cli/ratelimit_cli
```
