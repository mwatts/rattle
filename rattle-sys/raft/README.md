# rattle_raft

Verified Raft election safety, term/commit monotonicity, and log prefix preservation core in Rattle with machine-checked AnTT proofs.

## Operations

All operations in `raft/src/lib.rt` are marked `#[total]`:

- `request_vote(state, cand_term, cand_id, last_log_idx, last_log_term)` — enforces term monotonicity, log up-to-date check, and at-most-one vote per term.
- `append_entries(state, leader_term, prev_log_idx, prev_log_term, entries)` — verifies `(prev_log_idx, prev_log_term)`, preserves `take prev_log_idx log`, truncates any conflicting suffix, and appends `entries`.
- `advance_commit(state, leader_commit)` — advances `commit_index` monotonically toward `min(leader_commit, log.len())`.

## Verified Theorems (`raft/proofs/Lib.antt`)

- `term_monotone` — `request_vote` never decreases `current_term`.
- `election_safety_single_vote` — a node never votes for two distinct candidates in the same term.
- `commit_monotone` — `advance_commit` never decreases `commit_index`.
- `log_prefix_preserved` — `append_entries` preserves the matching prefix `take prev_log_idx log`.

## Build & Test

```bash
bazel build //raft:rattle_raft //raft/cli:raft_cli
python3 raft/tests/raft_dst.py ./bazel-bin/raft/cli/raft_cli
```
