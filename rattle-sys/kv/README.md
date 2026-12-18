# rattle_kv

Verified crash-consistent embedded key-value database layered on `rattle_sys` and `rattle_wal`.

## Components

- `BUILD.bazel` — `rattle_library(name = "rattle_kv", deps = ["//:rattle_sys", "//wal:rattle_wal", "@rattle//library/std"])`.
- `src/lib.rt`, `specs/Lib.antt`, `proofs/Invariants.antt`, `proofs/Lib.antt`:
  - `#[total] encode_entry` / `#[total] decode_entry` over `KvOp` (`Put` `[1][klen: u32 LE][key][val]`, `Del` `[2][key]`), proved equal to `encode_entry_spec` / `decode_entry_spec` with round-trip lemmas (`decode_encode_put`, `decode_encode_del`).
  - `#[total] KvStore`: `new`, `len`, `get`, `put`, `delete`, `apply_record`, `replay_records`, `encode_snapshot`, `sorted_entries`, proved against pure functional KV semantics (`eval_get`, `eval_put`, `eval_del`, `eval_record`, `eval_records`, `encode_snapshot_bytes`) plus `eval_get_put_same`, `eval_get_put_other`, and `kv_recovery_prefix`.
- `cli/BUILD.bazel`, `cli/src/main.rt`, `cli/proofs/Lib.antt`: `kv_cli` supporting `put`, `del`, `get`, `compact` (atomic `<path>.tmp` + `sync_data` + `rename`), and `dump`.
- `tests/dst_test.py`: Deterministic Simulation & Crash Fault-Injection harness running 360 randomized steps (`PUT`, `DEL`, `GET`, `COMPACT`, random byte-truncation crashes, and single-byte bit-flip corruptions) against a Python reference oracle.

## Build, Verify, and Test

```sh
bazel run //kv:rattle_kv.dev
bazel run //kv/cli:kv_cli.dev
bazel build //kv:rattle_kv //kv/cli:kv_cli
python3 kv/tests/dst_test.py ./bazel-bin/kv/cli/kv_cli
```
