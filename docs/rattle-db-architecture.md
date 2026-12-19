# Verified Storage Stack Architecture (`rattle-sys`)

Architecture overview connecting the verified `rattle-sys` storage stack (`codec`, `crc32c`, `PagePool`, `wal`, `kv`, `tx`, and the in-progress `page` crate) with Rattle's proof boundary and native Apple Silicon macOS execution story.

> **Scope & Status:** Read-only architecture snapshot of the repository. Every cited file path, line number, and theorem name was verified against this repository tree. For the native macOS compiler blueprint, see [`macos-aarch64-blueprint.md`](macos-aarch64-blueprint.md).

---

## 1. Layered System Diagram

```mermaid
flowchart TB
    subgraph Future["Planned Higher Layers"]
        BT["B+Tree / LSM Storage Engine"]
    end

    subgraph Verified["Verified Rattle + AnTT Storage Stack (rattle-sys/)"]
        TX["rattle_tx (tx/)<br/>Atomic multi-key WAL batches<br/>tx_crash_atomicity"]
        KV["rattle_kv (kv/)<br/>Embedded KV store & snapshot<br/>kv_recovery_prefix"]
        PAGE["rattle_page (page/, in progress)<br/>4 KiB slotted page & compaction"]
        WAL["rattle_wal (wal/)<br/>Append-only framed WAL<br/>recover_log / sync_data"]
        PRIM["rattle_sys (src/, specs/, proofs/)<br/>codec · crc32c · PagePool · CrashDisk<br/>crash_recovery_prefix"]
    end

    subgraph Target["Execution & OS Boundary"]
        LINUX["x86-64 Linux (Today)<br/>Rattle verified backend + ELF64 PIE<br/>Linux syscalls (sync_data, rename)"]
        DARWIN["macOS Apple Silicon (In Progress)<br/>rattle/tools/arm64-darwin/ (MH_OBJECT + /usr/bin/ld)<br/>arm64-model/ (Lean 4) + libSystem.B.dylib"]
    end

    BT -.-> TX
    BT -.-> PAGE
    TX --> KV
    TX --> WAL
    KV --> WAL
    WAL --> PRIM
    KV --> PRIM
    TX --> PRIM
    PAGE -.-> PRIM
    PRIM --> LINUX
    PRIM -.-> DARWIN
```

Each layer preserves strict separation of concerns:

- **Pure, `#[total]` verified logic** operates over byte slices, lists, and explicit models (`PoolModel`, `DiskState`, `KvSpecOp`), enabling full AnTT discharge.
- **Thin I/O wrappers** (`Wal`, `kv_cli`, `tx_cli`) call `std::fs::File` durability primitives (`sync_data`, `set_len`, `rename`) and are exercised by external crash/corruption Deterministic Simulation Tests (DSTs).
- **Platform targets** sit below `std::fs`: x86-64 Linux today uses Rattle's verified ELF-64 backend, while Apple Silicon macOS is bridged today by `rattle/tools/arm64-darwin/` and `arm64-model/`.

---

## 2. Inventory of Verified Modules, Theorems, and DST Suites

### 2.1 Base Storage Primitives (`rattle-sys/`)

| Component | Files | Key Symbols / Specs | Key Proved AnTT Theorems |
|---|---|---|---|
| Little-endian codec & framing | `rattle-sys/src/codec.rt`, `rattle-sys/specs/Records.antt` (lines 12–21, 48–59) | `encode_u32`, `decode_u32`, `encode_u64`, `decode_u64`, `encode_record`, `decode_record`, `ValidRecordPrefix` | `rattle-sys/proofs/CrashDisk.antt`: `length-little_endian` (24), `of_little_endian-little_endian` (31), `of_le32-le32` (42), `length-encode_record` (73), `decode_encode_record` (78), `decode_torn_prefix_none` (115), `split_torn_prefix` (145); `rattle-sys/proofs/Lib.antt`: `codec-decode_record-returns-clause-found` (35). |
| Castagnoli CRC-32C (`0x82F63B78`) | `rattle-sys/src/crc32c.rt`, `rattle-sys/specs/Records.antt` (lines 26–43) | `crc32c_poly`, `crc32c_update_byte`, `crc32c_fold`, `crc32c_bytes` | `rattle-sys/proofs/CrashDisk.antt`: `crc32c_bit-lt` (47), `crc32c_bits-lt` (53), `crc32c_update_byte-lt` (57), `crc32c_fold-lt` (61), `crc32c_bytes-lt` (66). |
| Fixed-capacity 4 KiB `PagePool` | `rattle-sys/src/pool.rt`, `rattle-sys/specs/Records.antt` (lines 74–81) | `PoolModel`, `count_true`, `PagePool::{new, is_allocated, alloc, free_page}` | `rattle-sys/proofs/Pool.antt`: `count_true-append` (13), `count_true-pos` (17), `count_true-set-true` (23), `count_true-set-false` (31), `pop-take-last` (39); `rattle-sys/proofs/Lib.antt`: `pool-impl-PagePool-new-loop-i-preserved` (72), `pool-impl-PagePool-alloc-invariant_of-self-2` (115), `pool-impl-PagePool-alloc-returns-clause-ok` (185), `pool-impl-PagePool-free_page-invariant_of-self` (223), `pool-impl-PagePool-free_page-returns-clause-freed` (303). |
| Crash-consistent disk model | `rattle-sys/specs/CrashDisk.antt` (lines 20–40, 81, 112–134, 159–168) | `DiskState`, `DiskStep`, `DiskTrace`, `WalStep`, `CrashOutcome`, `recover_wal`, `WalDiskInvariant`, `CrashRecoveryPrefixTheorem` | `rattle-sys/proofs/CrashDisk.antt`: `crash_recovery_prefix` (233), `are_valid_append` (246), `encode_wal-append` (251), `wal_step_preserves_invariant` (258). |
| Smoke test | `rattle-sys/smoke/src/main.rt`, `rattle-sys/smoke/proofs/Lib.antt` | `wal_smoke` binary | Verifies `crc32c(b"123456789") == 0xe3069283`, codec round-trips, and `PagePool` alloc/free. |

### 2.2 Write-Ahead Log (`rattle-sys/wal/`)

- **Library:** `rattle-sys/wal/src/lib.rt`, `rattle-sys/wal/specs/Lib.antt` (`RecoveredModel` at line 9), `rattle-sys/wal/proofs/Invariants.antt`, `rattle-sys/wal/proofs/Lib.antt` (`recover_log-scan-preserved` at line 107).
- **Guarantee:** `append_encoded` writes `[len: u32 LE][crc32c: u32 LE][payload]`. `recover_log` / `recover_bytes` stops at the first incomplete or CRC-mismatched tail and proves `encode_wal result.records ≡ take result.valid_bytes buf.now` (see `rattle-sys/wal/README.md:9-11`).
- **CLI & DST:** `rattle-sys/wal/cli/src/main.rt` (`wal_cli`: `append`, `recover`, `truncate`) and `rattle-sys/wal/tests/crash_test.py` (every byte truncation `0..=file_len`, bit-flips in record #5's length/CRC/payload, and tail truncation followed by append).

### 2.3 Embedded Key-Value Database (`rattle-sys/kv/`)

- **Library:** `rattle-sys/kv/src/lib.rt`, `rattle-sys/kv/specs/Lib.antt` (`KvSpecOp` at line 16), `rattle-sys/kv/proofs/Invariants.antt`, `rattle-sys/kv/proofs/Lib.antt`.
- **Key proved theorems (`rattle-sys/kv/proofs/Lib.antt`):**
  - Codec & equality: `bytes_eq_sym` (39), `bytes_eq_refl` (47), `bytes_eq_sound` (51), `decode_encode_put` (75), `decode_encode_del` (98), `encode_entry-returns-clause-ok` (156).
  - Pure KV semantics: `eval_get_put_same` (125), `eval_get_put_other` (135), `eval_records-append` (482), `encode_snapshot_records-append` (104), `encode_wal-append_kv` (110).
  - Store methods: `impl-KvStore-get-find-preserved` (198), `impl-KvStore-put-returns` (304), `impl-KvStore-delete-returns` (386), `impl-KvStore-replay_records-replay-preserved` (398), `impl-KvStore-encode_snapshot-returns-clause-ok` (466).
  - Recovery: `kv_recovery_prefix` (487) — replaying `recover_wal disk` yields `eval_records recovered_pending (eval_records durable_recs [])`.
- **CLI & DST:** `rattle-sys/kv/cli/src/main.rt` (`kv_cli`: `put`, `del`, `get`, atomic `compact` via `<path>.tmp` + `sync_data` + `rename`, `dump`) and `rattle-sys/kv/tests/dst_test.py` (360 randomized steps including `PUT`, `DEL`, `GET`, `COMPACT`, byte-truncation crashes, and bit-flips against a Python reference oracle).

### 2.4 Atomic Multi-Key Transactions (`rattle-sys/tx/`)

- **Library:** `rattle-sys/tx/src/lib.rt`, `rattle-sys/tx/specs/Lib.antt`, `rattle-sys/tx/proofs/Invariants.antt`, `rattle-sys/tx/proofs/Lib.antt`.
- **Key proved theorems (`rattle-sys/tx/proofs/Lib.antt`):**
  - Framing & round-trip: `encode_tx_ops-append` (60), `encode_tx-enc-preserved` (73), `encode_tx-returns-clause-ok` (120), `decode_tx-dec-preserved` (165), `decode_encode_tx_ops` (329), `decode_encode_tx` (365).
  - Execution & replay: `apply_tx_record-apply-preserved` (220), `apply_tx_record-returns` (249), `replay_tx_records-replay-preserved` (263), `encode_tx_records-append` (610), `eval_tx_records-encode_tx_records` (616).
  - Atomicity: `tx_crash_atomicity : TxCrashAtomicityTheorem` (639) — any crash outcome `CrashOutcome s disk` over `WalDiskInvariant` recovers a whole-transaction prefix of committed batches; no partial transaction can ever be applied.
- **CLI & DST:** `rattle-sys/tx/cli/src/main.rt` (`tx_cli`: `commit`, `get`, `dump`, atomic `transfer`) and `rattle-sys/tx/tests/bank_dst.py` (500-step randomized bank-transfer crash DST checking total balance conservation across 10 accounts × `1,000` = `10,000` across truncations and bit-flips).

### 2.5 Slotted Page Layer (`rattle-sys/page/`, in progress in Wave 6)

- Planned 4 KiB slotted page built on `//:rattle_sys` (`codec` + `crc32c`): header + CRC32C checksum + forward-growing slot directory + backward-growing payload area, targeting `#[total]` operations (`page_init`, `page_insert`, `page_get`, `page_delete`, `page_compact`, `page_verify_checksum`), proofs (`PageBoundsValid`, `get_after_insert`, `compact_preserves_live`), and a 500-step randomized DST (`page/tests/page_dst.py`).

---

## 3. Proof Boundary & Refinement Story

| Layer | Formally Proved | Exercised by DST / Tests | Trusted (Assumed) |
|---|---|---|---|
| **Storage logic (`rattle-sys`, `wal`, `kv`, `tx`)** | Codec round-trips, CRC-32C bounds & equivalence, `PagePool` conservation, `crash_recovery_prefix`, `kv_recovery_prefix`, `tx_crash_atomicity` (all checked in AnTT). | `wal_smoke`, `crash_test.py`, `dst_test.py` (360 steps), `bank_dst.py` (500 steps). | Mathematical specifications match user intent (`CrashDisk.antt`, `Records.antt`). |
| **OS / Filesystem / Durability** | Abstracted as `DiskStep` / `WalStep` / `CrashOutcome` traces (`rattle-sys/specs/CrashDisk.antt`). | Real file truncations, bit-flips, `sync_data`, and atomic `rename` exercised in DST harnesses. | Kernel/FS implements POSIX `write`, `sync_data`/`fsync`, `set_len`, and `rename` without silent hardware corruption outside CRC-32C detection. |
| **x86-64 Linux compiler backend** | `IsCompiledFrom` (`rattle/compiler/backend/refinement/README.md:3-34`) connects MIR contracts to the x86-64/Linux model. | Differential and runtime tests. | x86-64 CPU, Linux 6.18 kernel behavior, and vDSO `clock_gettime` (`refinement/README.md:19-32`). |
| **macOS Apple Silicon backend** | `arm64-model/` proves `decode_encode`, `Demo.compile_correct`, Mach-O header/instruction preservation, and `Imp` Darwin ABI invariants (`arm64-model/Arm64/Imp.lean:249-494`: `sp_aligned_run`, `compileProg_no_x18`, `compileProg_preserves_fp_lr`). | `arm64-model/scripts/test_macos_native.sh` (26/26 native runs); `rattle/tools/arm64-darwin/scripts/test_darwin.sh` (6/6 native runs including `crc32c_darwin` and `cat_darwin`). | `rattle/tools/arm64-darwin/` is currently unproved (`proved = False`); `/usr/bin/ld`, `dyld`, `libSystem.B.dylib`, and XNU remain outside the formal proof boundary (see [`macos-aarch64-blueprint.md`](macos-aarch64-blueprint.md) §5). |

---

## 4. Cross-Platform Execution Roadmap

| Milestone | Platform | Status | What Runs |
|---|---|---|---|
| **Today — Verified Storage Stack** | x86-64 Linux | Complete | Full AnTT-verified `rattle-sys`, `wal`, `kv`, and `tx` libraries + CLIs built via Bazel (`bazel build //:rattle_sys //wal/cli:wal_cli //kv/cli:kv_cli //tx/cli:tx_cli`) and verified against all DSTs. |
| **Today — Native Mach-O Tooling** | macOS Apple Silicon | Active | `rattle/tools/arm64-darwin/` compiles real `.rt` → `.rtb` → `MH_OBJECT` `.o` linked via `/usr/bin/ld -lSystem` (`hello_darwin`, `arith_darwin`, `fib_darwin`, `crc32c_darwin`, `cat_darwin`, `demo_hello`), including pure-Rattle Castagnoli CRC-32C (`0xe3069283`) and `_read`/`_write` I/O. |
| **Next — `BuildTarget::Aarch64Darwin`** | macOS Apple Silicon | Blueprinted | Integrate `MH_OBJECT` + `Starter::Libc` + `libSystem.B.dylib` runtime and `std::fs` Darwin port (`struct stat`, `___error()`, `kqueue`) per [`macos-aarch64-blueprint.md`](macos-aarch64-blueprint.md) PR-1 through PR-6, enabling `wal_cli`, `kv_cli`, `tx_cli`, and `page_cli` to build and run natively on Apple Silicon. |
| **Long-term — Darwin Refinement** | macOS Apple Silicon | Blueprinted | Bridge `arm64-model/` (`Isa.lean`, `Semantics.lean`, `Imp.lean`, `MachO.lean`) and axiomatized `libSystem.B.dylib` foreign-call contracts into `rattle/compiler/backend/refinement/` without needing to verify XNU or `libSystem`. |
