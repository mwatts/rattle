# rattle_tx

Verified atomic multi-key WAL transactions layered on `rattle_sys`, `rattle_wal`, and `rattle_kv`.

## Components

- `BUILD.bazel` — `rattle_library(name = "rattle_tx", deps = ["//:rattle_sys", "//kv:rattle_kv", "//wal:rattle_wal", "@rattle//library/std"])`.
- `src/lib.rt`, `specs/Lib.antt`, `proofs/Invariants.antt`, `proofs/Lib.antt`:
  - `#[total] encode_tx` / `#[total] decode_tx`: frames a batch of `KvOp` entries (`Put` / `Del`) as `[count: u32 LE][op_0_len: u32 LE][op_0_bytes]...` inside a single CRC32C-protected WAL record, proved against `encode_tx_spec` / `decode_tx_spec`.
  - `#[total] apply_tx_record`, `#[total] replay_tx_records`, `#[total] replay_tx_log`: proved equivalent to `eval_tx_record`, `eval_tx_records`, and `eval_tx_records (recover_wal buf) []`.
  - Proved AnTT theorems:
    - `decode_encode_tx`: round-trip correctness for `ValidTx` batches (`decode_tx_spec (encode_tx_spec tx) ≡ Some tx`).
    - `tx_crash_atomicity : TxCrashAtomicityTheorem`: recovering any crash outcome `CrashOutcome s disk` over `WalDiskInvariant` yields an exact prefix of whole committed transactions (`eval_tx_records (recover_wal disk) [] ≡ eval_tx_batches (durable_txs ++ recovered_pending) []` with `IsTxPrefix recovered_pending pending_txs`), guaranteeing no partial transaction can ever be applied.
- `cli/BUILD.bazel`, `cli/src/main.rt`, `cli/proofs/Invariants.antt`, `cli/proofs/Lib.antt`:
  - `tx_cli commit <path> put:<k>:<v> [del:<k> ...]`
  - `tx_cli get <path> <key>`
  - `tx_cli dump <path>`
  - `tx_cli transfer <path> <from> <to> <amount>` (atomically debits `<from>` and credits `<to>` in a single WAL record, rejecting invalid/noop/insufficient-balance transfers cleanly without mutating the WAL).
- `tests/bank_dst.py`: 500-step randomized bank-transfer crash DST initializing 10 accounts × `1000` = `10,000` total and exercising randomized transfers, byte-truncation crashes, and bit-flip corruptions, asserting `sum(all_accounts) == 10,000` and strict whole-transaction prefix recovery across every crash and restart.

## Build, Verify, and Test

```sh
bazel run //tx:rattle_tx.dev
bazel run //tx/cli:tx_cli.dev
bazel build //tx:rattle_tx //tx/cli:tx_cli
python3 tx/tests/bank_dst.py ./bazel-bin/tx/cli/tx_cli
```
