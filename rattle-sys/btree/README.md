# `rattle_btree` — Verified Ordered B-Tree Node

Formally verified ordered B-Tree node operations in Rattle with AnTT proofs.

## Verified `#[total]` Operations (`btree/src/lib.rt`)

- `bsearch_key` — binary searches strictly sorted `keys` for `key`, returning `Some(i)` with `get_elem? keys i ≡ Some key` or `None` when absent.
- `lower_bound` — binary searches for the first index `i` with `keys[i] >= key`.
- `node_insert` — ordered insertion into parallel strictly-sorted `(keys, vals)` vectors; updates in place and returns `false` if `key` already exists, or inserts at sorted position and returns `true`.
- `node_split` — median split (`mid = len / 2`) returning `Some(SplitNode { left_keys, left_vals, promoted_key, promoted_val, right_keys, right_vals })` for `len >= 3`, or `None` for smaller nodes.
- `node_range_scan` — inclusive range scan `[lo, hi]` returning matching `(keys, vals)` in strictly sorted key order.

## AnTT Specifications & Theorems

- `SortedKeys` (`btree/specs/Lib.antt`) — strict ascending key invariant (`k_0 < k_1 < ...`), guaranteeing both order and uniqueness.
- `sorted_insert_preserves` / `node_insert-returns-clause-sorted` — `SortedKeys` is preserved across `node_insert`.
- `node_insert-returns-clause-lookup_hit` & `node_insert-returns-clause-lookup_other` — inserting/updating `key` returns `Some val` and preserves all other keys.
- `split_preserves_lookup` / `node_split-returns-clause-split` — median split preserves `SortedKeys` on both halves, preserves exact sequence reconstruction (`left ++ [promoted] ++ right ≡ orig`), and preserves lookup across all keys with zero key loss.
- `bsearch_key-returns-clause-{hit,miss}` — sound and complete binary search over strictly sorted keys.
- `node_range_scan-returns-clause-{keys_match,vals_match,same_len,sorted}` — exact inclusive range filter preserving sortedness.
- Checked cleanly under AnTT with no admitted proofs, unchecked overrides, or custom postulates.

## Build & Test

```bash
bazel build //btree:rattle_btree //btree/cli:btree_cli
python3 btree/tests/btree_dst.py ./bazel-bin/btree/cli/btree_cli
```

`btree/tests/btree_dst.py` runs a 500-step randomized deterministic simulation test covering `insert`, `get`, `split`, and `range` against a Python sorted reference model.
