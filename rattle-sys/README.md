# rattle-sys

Verified storage and serialization primitives written in Rattle with AnTT specifications and proofs.

## Modules

- `src/codec.rt` — Little-endian `u32`/`u64` encode/decode over slices (`encode_u32`, `decode_u32`, `encode_u64`, `decode_u64`) with bounds, round-trip, and frame-preservation contracts, plus length + CRC32C record framing (`encode_record`, `decode_record`).
- `src/crc32c.rt` — Pure `#[total]` Castagnoli CRC32C (`0x82F63B78`) proved equal to `specs.crc32c_bytes`.
- `src/pool.rt` — Fixed-capacity index-addressed 4 KiB `PagePool` with `ghost` bounds, distinctness, allocation consistency, and capacity conservation invariants.
- `specs/Records.antt` & `specs/Lib.antt` — Pure AnTT specifications for little-endian encoding, CRC32C, record framing, and `PagePool` models.
- `specs/CrashDisk.antt` — Crash-consistent append-only disk state machine layered on `Rattle.std.specs.System.Files` and `Exchange` traces (`DiskState`, `DiskStep`, `DiskTrace`, `WalStep`, `CrashOutcome`, and `CrashRecoveryPrefixTheorem`).
- `proofs/Lib.antt`, `proofs/Invariants.antt`, `proofs/Pool.antt`, `proofs/CrashDisk.antt` — Complete AnTT proofs discharging all verification goals and proving `crash_recovery_prefix` (the Crash-Recovery Prefix Theorem) and `wal_step_preserves_invariant`.
- `smoke/` — `wal_smoke` executable exercising CRC32C (`b"123456789" == 0xe3069283`), `u32`/`u64` and record framing round-trips, and `PagePool` allocation/freeing.

## Build and Verify

Check proofs incrementally while developing:

```sh
bazel run //:rattle_sys.dev
```

Run full verification, compile the library and smoke binary, and execute the smoke test:

```sh
bazel build //:rattle_sys //smoke:wal_smoke
./bazel-bin/smoke/wal_smoke
```
