# `rattle_manifest` — Verified LSM Manifest / VersionSet

Formally verified LSM Manifest / VersionSet layered on `//:rattle_sys` and `//wal:rattle_wal`. Atomic `AddRun(run_id, level)` and `Compact(remove_ids, new_id, new_level)` edits are encoded as single CRC32C-framed WAL records, ensuring zero torn compaction states across arbitrary crash truncations and bit-flips.

## Verified `#[total]` Operations (`manifest/src/lib.rt`)

- `encode_edit` — encodes `AddRun` (`0x01`) or `Compact` (`0x02`) into a flat byte payload.
- `decode_edit` — validates tag, lengths, and exact payload boundary (rejecting truncated or trailing bytes).
- `remove_run`, `apply_edit`, `apply_edit_record` — atomically applies a decoded edit or leaves the VersionSet untouched on invalid payloads.
- `replay_edit_records`, `replay_manifest` — recovers valid CRC32C-framed WAL records via `rattle_wal::recover_bytes` and replays all complete edits in order.

## AnTT Specifications & Theorems

- `manifest_crash_recovery` (`manifest/proofs/Lib.antt`) — recovering a crashed manifest disk under `WalDiskInvariant` and `CrashOutcome` yields the exact VersionSet after `durable ++ recovered_pending`, where `IsEditPrefix recovered_pending pending` (zero torn edits).
- `compact_edit_atomic` (`manifest/proofs/Lib.antt`) — either a record decodes to a valid edit and applies completely (removing all inputs and adding the output run), or it leaves the VersionSet completely untouched.
- `decode_encode_edit` (`manifest/proofs/Lib.antt`) — exact codec round-trip for every valid `VersionEdit`.
- Checked cleanly under AnTT with no admitted proofs, unchecked overrides, or custom postulates.

## Build & Test

```bash
bazel build //manifest:rattle_manifest //manifest/cli:manifest_cli
python3 manifest/tests/manifest_dst.py ./bazel-bin/manifest/cli/manifest_cli
```

`manifest/tests/manifest_dst.py` runs a 500-step randomized crash deterministic simulation test mixing `add_run`, `compact`, byte-truncation crashes, and bit-flip crashes against a Python reference VersionSet.
