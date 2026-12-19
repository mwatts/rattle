# rattle_quorum

Verified distributed quorum read/write protocol (`N = 5`, `R = 3`, `W = 3`) in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `quorum/src/lib.rt` are marked `#[total]`:

- `q_init(versions, vals)` — zeroes all 5 replica versions and values.
- `q_popcount(mask)` — counts set bits in the lower 5 bits of `mask`.
- `q_write(versions, vals, mask, ver, val)` — writes to quorum mask (`popcount >= 3`), enforcing per-replica version monotonicity.
- `q_read(versions, vals, mask)` — reads from quorum mask (`popcount >= 3`), returning the highest-version `(ver, val)`.

## Verified Theorems (`quorum/proofs/Lib.antt`)

- `quorum_intersection` — `r ≤ a → w ≤ b → n < r + w → 0 < (a + b) - n`.
- `quorum_intersection_5_3_3` — `1 ≤ (3 + 3) - 5`.
- `latest_version_wins` — `best ≡ max best v → v ≤ best`.
- `monotonic_version` — `old ≤ update_ver_spec old new`.

## Build & Test

```bash
bazel build //quorum:rattle_quorum //quorum/cli:quorum_cli
python3 quorum/tests/quorum_dst.py ./bazel-bin/quorum/cli/quorum_cli
```
