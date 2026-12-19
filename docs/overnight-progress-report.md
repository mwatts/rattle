# Overnight Engineering Progress Report (Waves 1–29 Complete)

Executive summary of verified deliverables, formal proofs, benchmarks, and morning review checklist across the Rattle AArch64/macOS, `antt`, `arm64-model`, and `rattle-sys` campaign. All figures below are verified directly from repository artifacts and independent verifier checks.

> **Status Snapshot:** All **29 waves** are **complete and independently verified** with zero proof shortcuts, zero forbidden strings, and zero unapproved commits or pushes.

---

## 1. Headline Milestones

- **Reproducible Compiler Bootstrap:** Cold from-scratch `./bootstrap.sh` completed in **`3h 24m`** (`Stage 5` self-rebuild in **`2m 02s`**, **`63.9×`** faster than Stage 1), producing a byte-for-byte reproducible static x86-64-v3 Linux ELF (`build/rattle`, `106.7 MiB`, SHA-256 `f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0`; see [`bootstrap-report.md`](bootstrap-report.md)).
- **Native Apple Silicon `antt` Caching (`LC_UUID`):** Enabled `antt`'s incremental artifact cache on macOS by reading Mach-O `LC_UUID` (`0x1b`, `cmdsize == 24`) via `std::env::current_exe()` instead of Linux `/proc/self/exe` + ELF `NT_GNU_BUILD_ID`. Wave 12 gated ELF-only helpers with `#[cfg]`, yielding **0 compiler warnings** on `cargo build --release -p antt` (`6m 50s`) and **`36/36` `artifact` tests passing** (`0.28s`). Wave 13 verified **`731/0` tests across 13 core `antt` workspace crates** (1 ignored, `54s`; see [`antt-macos-compatibility.md`](antt-macos-compatibility.md)). Warm `antt check` achieves **`~29.5×–51.5×` cold→warm speedup** across three libraries (`0.01 s–0.02 s` warm; see [`antt-macos-cache-benchmark.md`](antt-macos-cache-benchmark.md)).
- **Lean 4 Verified AArch64 Model (`arm64-model/`):** Built with **zero `sorry`**, zero custom axioms, and standard axioms only (`[propext, Classical.choice, Quot.sound]`, **`80` Lake jobs**). Added `lslReg`, `lsrReg`, `udiv`, `Bitwise.lean`, `MultiFunc.lean`, `BSearch.lean`, `BSearchCorrect.lean` (225 lines, 6 thms), `ImpCorrect.lean`, `ImpLoopCorrect.lean`, `ImpFibCorrect.lean` (`fibProg_10_exec_correct`), `DataSection.lean` (14 thms), `BareKernel.lean` (5 thms), `RingBuf.lean` (11 thms), `LruCache.lean` (11 thms), `LockMgr.lean` (11 thms), `GroupCommit.lean` (11 thms), `Checkpoint.lean` (11 thms), `IpcCap.lean` (11 thms), `PageTable.lean` (11 thms), `RateLimit.lean` (11 thms), and **`Quorum.lean`** (11 thms incl. `quorumRef_intersect`, `quorumRef_latest_wins`, `quorumRef_mono`). Single-command **`scripts/run_all_checks.sh`** passes end-to-end (**`56s` verifier / `1m8s` author**): proof-shortcut gate + `lake build` (`80` jobs) + **`55/55` native Apple Silicon Mach-O tests** + **`3/3` QEMU `virt` boot demos** (`hello`, `fib(10)=55`, `BareKernel`) + **`400/400` native Apple Silicon differential fuzz matches** (`45.46s` verifier / `55.24s` author).
- **Pure-Rattle AArch64 Darwin Backend (`rattle/tools/arm64-darwin/`):** Compiled real `.rt` → `.rtb` → Mach-O `MH_OBJECT` `.o` linked natively via `/usr/bin/ld -lSystem` for **`30/30` native Apple Silicon binaries milestone** (adding `quorum_darwin` alongside `ratelimit_darwin`, `pagetable_darwin`, `ipc_darwin`, and `vfs_darwin`, plus `--lib` mode & `bench/call_rattle_sys.c` probing unmodified `rattle-sys/src/crc32c.rt`, documenting the exact `core::slice::iter` / `0x2cfa4f63c2bb8c0c` lowering gap in `README.md`). Median latency is `1.58–1.98 ms` per binary (`4.08 s` for the 25-binary Wave 24 suite). After Wave 8 `slot_cache` + Wave 9 `const_cache` + Wave 13 `x19`–`x27` callee-saved register promotion, 16 MiB pure bit-by-bit CRC-32C jumped from `30.39 MiB/s` to **`47.43 MiB/s` (author) / `52.72 MiB/s` (verifier)** — **`1.56×`–`1.74×` faster than baseline**, **`1.22×`–`1.29×` faster than `clang -O0`**.
- **Verified Storage & Systems Stack (`rattle-sys/`):** Complete AnTT-verified stack with master runner `rattle-sys/tests/run_all_dst.py` passing **`26/26` DST suites, `12,860` reported DST steps in `3.51s`**, covering `wal`, `kv`, `tx`, `page`, `btree`, `lsm`, `bloom`, `manifest`, `mvcc`, `db`, `raft`, `os_alloc`, `os_sched`, `ringbuf`, `lru`, `lock`, `wal_group`, `checkpoint`, `heap`, `cow`, `lamport`, `vfs`, `ipc`, `pagetable`, `ratelimit`, and **`quorum`** (distributed quorum read/write `N=5, R=3, W=3`: `quorum_intersection`, `quorum_intersection_5_3_3`, `latest_version_wins`, `monotonic_version`) — with zero admitted proofs, zero `proved = False`, and zero custom axioms across all verified crates.
- **Architecture Blueprints:** Produced [`macos-aarch64-blueprint.md`](macos-aarch64-blueprint.md), [`rattle-db-architecture.md`](rattle-db-architecture.md), [`antt-macos-compatibility.md`](antt-macos-compatibility.md), and [`rattle-os-kernel-roadmap.md`](rattle-os-kernel-roadmap.md).

---

## 2. Proof & Verification Inventory

| Component | Location | Key Proved Theorems / Specs | Axiom / Shortcut Status | Tests / DST |
|---|---|---|---|---|
| **Storage Primitives** | `rattle-sys/{src,specs,proofs}/` | `length-little_endian`, `of_le32-le32`, `crc32c_bytes-lt`, `decode_encode_record`, `decode_torn_prefix_none`, `crash_recovery_prefix`, `wal_step_preserves_invariant`, `pool-impl-PagePool-{alloc,free_page}-*` | Clean AnTT proofs | `wal_smoke` (`crc32c = 0xe3069283`) |
| **Write-Ahead Log** | `rattle-sys/wal/` | `RecoveredModel`, `recover_log-scan-preserved`, `encode_wal result.records ≡ take result.valid_bytes buf.now` | Clean AnTT proofs | `wal/tests/crash_test.py` (every truncation `0..=file_len` + bit-flips) |
| **Embedded KV Store** | `rattle-sys/kv/` | `bytes_eq_sound`, `decode_encode_put`, `decode_encode_del`, `eval_get_put_same`, `eval_get_put_other`, `kv_recovery_prefix` | Clean AnTT proofs | `kv/tests/dst_test.py` (360 randomized steps + crashes) |
| **Atomic Transactions** | `rattle-sys/tx/` | `decode_encode_tx`, `decode_encode_tx_ops`, `apply_tx_record-returns`, `tx_crash_atomicity` | Clean AnTT proofs | `tx/tests/bank_dst.py` (500-step bank conservation = `10,000`) |
| **4 KiB Slotted Page** | `rattle-sys/page/` | `PageBoundsValid`, `get_after_insert`, `compact_preserves_live`, `page_verify_checksum` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `page/tests/page_dst.py` (500-step randomized fuzz/corruption DST) |
| **Ordered B-Tree Node** | `rattle-sys/btree/` | `SortedKeys`, `sorted_insert_preserves`, `split_preserves_lookup`, `bsearch_key-returns-clause-{hit,miss}`, `node_range_scan-returns-clause-{keys_match,vals_match,same_len,sorted}` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `btree/tests/btree_dst.py` (500-step randomized DST) |
| **LSM Run & Compactor** | `rattle-sys/lsm/` | `SortedKeys`, `verify_encode_run_checksum`, `merge_preserves_sorted`, `merge_preserves_latest`, `is_sorted_keys-*`, `run_{encode,decode}-*`, `merge_runs-*` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `lsm/tests/lsm_dst.py` (500-step compaction & corruption DST) |
| **Bloom Filter** | `rattle-sys/bloom/` | `no_false_negatives`, `bloom_insert_preserves`, `bloom_union_preserves_left`, `bloom_union_preserves_right`, `bloom_{init,insert,may_contain,union}-*` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `bloom/tests/bloom_dst.py` (500-step DST, `false_negatives=0`, `fp_rate=0.0153`) |
| **LSM Manifest** | `rattle-sys/manifest/` | `decode_encode_edit`, `compact_edit_atomic`, `manifest_crash_recovery` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `manifest/tests/manifest_dst.py` (500-step crash DST: `add_run=209`, `compact=158`, `crash_truncate=70`, `crash_bitflip=63`) |
| **MVCC Snapshot Chain** | `rattle-sys/mvcc/` | `DescendingTs`, `insert_preserves_descending`, `gc_preserves_descending`, `read_after_write_ts`, `gc_preserves_visible` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `mvcc/tests/mvcc_dst.py` (500-step DST: `put=201`, `read=186`, `gc=113`, `gc_checks=2874`) |
| **Unified Mini-DB** | `rattle-sys/db/` | `db_get_after_put`, `db_flush_preserves_reads`, `db_compact_preserves_reads` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `db/tests/db_dst.py` (1,000-step DST: `put=263`, `get=272`, `flush=113`, `compact=82`, `recover=37`, `snap_*=233`) |
| **Raft Consensus Core** | `rattle-sys/raft/` | `term_monotone`, `election_safety_single_vote`, `commit_monotone`, `log_prefix_preserved` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `raft/tests/raft_dst.py` (500-step DST: `vote=169`, `append=149`, `commit=81`, `crash=56`, `partition_skip=45`) |
| **Physical Frame Allocator** | `rattle-sys/os_alloc/` | `no_double_alloc`, `no_double_alloc_other`, `free_restores_frame`, `free_restores_other`, `frame_conservation` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `os_alloc/tests/alloc_dst.py` (500-step DST: `alloc=192`, `free_ok=69`, `free_reject=130`, `contig=90`, `init=19`) |
| **OS Task Scheduler** | `rattle-sys/os_sched/` | `unique_pids_{spawn,tick_rr}`, `task_conservation_{spawn,tick_rr,block,wake}`, `fifo_order_preserved` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `os_sched/tests/sched_dst.py` (500-step DST: `spawn_ok=95`, `spawn_dup=54`, `tick=159`, `block=94`, `wake=88`, `init=10`) |
| **SPSC Ring Buffer** | `rattle-sys/ringbuf/` | `bounds_valid_{push,pop}`, `full_rejects_push`, `fifo_push_exact`, `fifo_push_pop_exact` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `ringbuf/tests/ringbuf_dst.py` (500-step DST: `push_ok=225`, `push_full=34`, `pop_ok=187`, `pop_empty=40`, `init=14`) |
| **LRU Page Cache** | `rattle-sys/lru/` | `unique_keys_{get,put}`, `capacity_bounded_put`, `mru_on_access_{get,put}`, `lru_evicts_oldest` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `lru/tests/lru_dst.py` (500-step DST: `hit=113`, `miss=140`, `put_ok=149`, `put_evict=84`, `init=14`) |
| **S/X Lock Manager** | `rattle-sys/lock/` | `mutual_exclusion_{init,acquire_shared,acquire_exclusive,release_shared,release_exclusive}`, `shared_compatible`, `exclusive_release_frees` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `lock/tests/lock_dst.py` (500-step DST: `acq_s_ok=86`, `acq_s_busy=56`, `acq_x_ok=18`, `acq_x_busy=94`, `rel_s=122`, `rel_x=103`) |
| **Group Commit WAL** | `rattle-sys/wal_group/` | `committed_le_next_{init,enqueue,flush}`, `lsn_monotone_{enqueue,flush}`, `flush_clears_pending` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `wal_group/tests/wal_group_dst.py` (500-step DST: `enqueue=264`, `flush_nonempty=89`, `flush_empty=72`, `restart=64`, `init=11`) |
| **Checkpoint & Truncate** | `rattle-sys/checkpoint/` | `checkpoint_monotone`, `checkpoint_le_committed`, `wal_truncation_safe`, `wal_truncation_drops_le` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `checkpoint/tests/checkpoint_dst.py` (500-step DST: `append=213`, `advance=155`, `truncate=120`, `init=12`) |
| **Fixed-Block Slab Heap** | `rattle-sys/heap/` | `no_double_alloc`, `no_double_alloc_other`, `free_restores_slot`, `free_restores_other`, `slab_conservation`, `valid_slot_bounds` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `heap/tests/heap_dst.py` (500-step DST: `alloc_ok=231`, `alloc_full=24`, `free_ok=75`, `free_reject=152`, `init=18`) |
| **CoW Snapshot Store** | `rattle-sys/cow/` | `get_after_set`, `get_other_preserved`, `snapshot_immutable` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `cow/tests/cow_dst.py` (500-step DST: `set=205`, `get_hit=10`, `get_miss=197`, `snap=73`, `reset=15`) |
| **Lamport Logical Clock** | `rattle-sys/lamport/` | `tick_strict_monotone`, `recv_gt_local`, `recv_gt_msg`, `happens_before_transitive`, `happens_before_irrefl` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `lamport/tests/lamport_dst.py` (500-step DST: `tick=144`, `send=148`, `recv=132`, `hb=73`, `init=3`) |
| **In-Memory VFS** | `rattle-sys/vfs/` | `unique_filenames_{create,unlink}`, `lookup_after_create`, `unlink_removes_entry`, `other_files_preserved_{create,unlink}` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `vfs/tests/vfs_dst.py` (500-step DST: `create_ok=99`, `lookup_hit=25`, `write_ok=32`, `unlink_ok=34`, `init=10`) |
| **Capability IPC** | `rattle-sys/ipc/` | `capability_required_{send,recv}`, `fifo_delivery_{send,recv}`, `bounded_channel_{send,recv}` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `ipc/tests/ipc_dst.py` (500-step DST: `grant=54`, `send_ok=33`, `send_deny=181`, `recv_ok=9`, `recv_none=210`, `init=13`) |
| **W^X Page Table** | `rattle-sys/pagetable/` | `translate_after_map`, `unmap_clears_translation`, `wx_xor_enforced_{map,unmap}` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `pagetable/tests/pagetable_dst.py` (500-step DST: `map_ok=162`, `map_wx_deny=42`, `trans_hit=36`, `trans_fault=138`, `unmap_ok=23`) |
| **Token-Bucket Limiter** | `rattle-sys/ratelimit/` | `tokens_le_cap_{init,refill,take}`, `refill_monotone`, `take_deducts_exact`, `insufficient_rejects` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `ratelimit/tests/ratelimit_dst.py` (500-step DST: `refill=194`, `take_allow=138`, `take_deny=135`, `init=33`) |
| **Distributed Quorum** | `rattle-sys/quorum/` | `quorum_intersection`, `quorum_intersection_5_3_3`, `latest_version_wins`, `monotonic_version` | Clean AnTT proofs (0 `proved = False`/`axiom`) | `quorum/tests/quorum_dst.py` (500-step DST: `write_ok=118`, `write_no_q=106`, `read_ok=146`, `read_no_q=115`, `init=15`) |
| **Lean 4 AArch64 Model** | `arm64-model/` | `decode_encode`, `Demo.compile_correct`, `buildMachO64_*`, `Imp.*`, `ImpCorrect.*`, `ImpLoopCorrect.*` (6), `ImpFibCorrect.fibProg_10_exec_correct`, `DarwinAbi.*`, `Bitwise.*`, `MultiFunc.*`, `BSearch.*`, `BSearchCorrect.*` (6), `DataSection.*` (14), `BareKernel.*` (5), `RingBuf.*` (11), `LruCache.*` (11), `LockMgr.*` (11), `GroupCommit.*` (11), `Checkpoint.*` (11), `IpcCap.*` (11), `PageTable.*` (11), `RateLimit.*` (11), `Quorum.*` (11) | Standard axioms only (`[propext, Classical.choice, Quot.sound]`, + axiom-free thms); 0 `sorry`, 0 `native_decide`, 0 `bv_decide` | `scripts/run_all_checks.sh` (`56s`/`1m8s`): `80` jobs, `55/55` native, `400/400` fuzz, `3/3` QEMU |
| **`antt` macOS Cache** | `antt/crates/antt-elab/src/artifact.rs` | `macho_uuid_of`, `linker_build_id`, `a_macho_uuid_is_read_from_lc_uuid_and_from_nothing_else` | Unit-tested Rust (0 warnings; `164 insertions(+), 1 deletion(-)`) | `13` core crates `731/0` (1 ignored, `54s`); `artifact` `36/36`; `antt-elab` `6333 passed / 4 pre-existing APFS+timing failures` |
| **`arm64-darwin` Compiler** | `rattle/tools/arm64-darwin/` | Unproved standalone tool (`proved = False` in `BUILD.bazel`); avoids `x18`, preserves `x29`/`x30`, 16-byte `sp` alignment; `--lib` probe documents `core::slice::iter` gap on `rattle-sys/src/crc32c.rt` | Prototype backend (explicitly unproved) | `test_darwin.sh` (`30/30` native Apple Silicon binaries milestone, incl. `quorum_darwin`) |

---

## 3. Verified Benchmark Tables

### 3.1 `antt` Incremental Artifact Cache on Apple Silicon (`LC_UUID`)

Hardware/OS: Apple M5 Max, 18 cores, 128 GiB RAM, macOS 26.5.2. Binary `LC_UUID` (`86C8D56A-D6DB-3D60-8E59-813739933F40`) verified to match `antt report` `kernel_build` byte-for-byte (source: [`antt-macos-cache-benchmark.md`](antt-macos-cache-benchmark.md)).

| Library | Modules | Declarations | `--no-cache` (s) | Cold (s) | Warm 1 (s) | Warm 2 (s) | Cache `.oantt` / Size | Speedup vs. `--no-cache` | Speedup vs. Cold |
|---|---:|---:|---:|---:|---:|---:|---|---:|---:|
| `antt/lib` (`std`) | 85 | 2,178 | `0.39` | `0.46` | `0.01` | `0.01` | 85 / `9.2 MiB` | **`~39×`** | **`~46×`** |
| `antt/lib/solver` (3 libs) | 164 | 4,747 | `0.48` | `0.59` | `0.02` | `0.02` | 320 / `23 MiB` | **`~24×`** | **`~29.5×`** |
| `antt/lib/reals-classical` (4 libs) | 208 | 5,099 | `0.87` | `1.03` | `0.02` | `0.02` | 401 / `31 MiB` | **`~43.5×`** | **`~51.5×`** |

### 3.2 Native Apple Silicon 16 MiB CRC-32C Throughput (`arm64-darwin`)

Workload: `16 MiB` (`65,536 × 256 B`) pure bit-by-bit Castagnoli CRC-32C (`0x82f63b78`), median of 5 runs via `rattle/tools/arm64-darwin/bench/run_bench.sh` (author and independent verifier measurements recorded):

| Implementation | Author Run (ms / MiB/s) | Verifier Run (ms / MiB/s) | Notes |
|---|---:|---:|---|
| `rattle arm64-darwin` (Wave 7 baseline) | `526.42 ms` / `30.39 MiB/s` | `535.19 ms` / `29.90 MiB/s` | Stack-slot baseline |
| `rattle arm64-darwin` (Wave 8 `slot_cache`) | `361.76 ms` / `44.23 MiB/s` | `362.29 ms` / `44.16 MiB/s` | `1.46×` vs baseline; `1.10–1.13×` faster than `clang -O0` |
| `rattle arm64-darwin` (Wave 9 `slot_cache` + imm-fold) | `356.71 ms` / `44.85 MiB/s` | `356.81 ms` / `44.84 MiB/s` | `1.48×` vs baseline; `1.10×` faster than `clang -O0` |
| `rattle arm64-darwin` (Wave 13 + `x19`–`x27` regalloc) | **`337.32 ms` / `47.43 MiB/s`** | **`303.49 ms` / `52.72 MiB/s`** | **`1.56×`–`1.74×` vs baseline; `1.22×`–`1.29×` faster than `clang -O0`** |
| `clang -O0 -arch arm64` | `410.29 ms` / `39.00 MiB/s` | `392.14 ms` / `40.80 MiB/s` | Wave 13 run (`391.89`/`392.32 ms` in Wave 9) |
| `clang -O3 -arch arm64` | `2.12 ms` / `7537.39 MiB/s` | `2.27 ms` / `7045.74 MiB/s` | Auto-vectorized / table-free optimizing compiler |
| `clang -O3 -march=armv8-a+crc` (`crc32cb`) | `2.37 ms` / `6741.57 MiB/s` | `2.34 ms` / `6847.85 MiB/s` | Hardware CRC-32C intrinsic comparison |

Object size reductions from the Wave 8 peephole pass (`rattle_sys_darwin.o`: `4608 B → 4344 B`, `-264 B`; `bench_crc32c_darwin.o`: `1536 B → 1480 B`, `-56 B`; `crc32c_darwin.o`: `1560 B → 1504 B`, `-56 B`).

### 3.3 Native Apple Silicon Execution Latency (`arm64-darwin`, Wave 24)

Measured via Python `time.perf_counter()` (1 warmup + median of 5 runs on `/tmp/arm64-darwin-out/` binaries; see `rattle/tools/arm64-darwin/README.md`).

| Binary | Median (ms) | Range (ms) |
|---|---:|---:|
| `hello_darwin` | `1.98` | `1.65–2.09` |
| `crc32c_darwin` | `1.69` | `1.56–2.12` |
| `kv_darwin` | `1.64` | `1.56–1.69` |
| `bloom_darwin` | `1.58` | `1.53–2.21` |
| `btree_darwin` | `1.76` | `1.65–1.99` |
| `manifest_darwin` | `1.64` | `1.46–1.89` |
| `db_e2e_darwin` | `1.62` | `1.54–1.70` |
| `heap_darwin` | `1.59` | `1.44–2.00` |
| `heap_wal_darwin` | `1.75` | `1.68–1.95` |
| **All 25 binaries (`scripts/test_darwin.sh`)** | **`4.08 s`** | Inspect + `ld` + execute |

### 3.4 Compiler Bootstrap Timings (x86-64-v3 Linux, 16-vCPU)

Source: [`bootstrap-report.md`](bootstrap-report.md).

| Stage | Wall Time | Speedup vs. Stage 1 |
|---|---:|---:|
| 0 · Cargo release build of AnTT (LTO) | `17m 43s` | — |
| 1 · AnTT checks `Theorem.antt` & interprets reference compiler | `2h 10m` | `1.0×` |
| 2 · `stage1/bootstrap` builds full compiler + embedded AnTT | `43m 43s` | `3.0×` |
| 3 · `stage2/rattle` builds dev compiler | `7m 24s` | `17.6×` |
| 4 · `stage3/rattle` builds PGO `-O3` compiler | `3m 04s` | `42.4×` |
| 5 · `stage4/rattle` rebuilds itself + byte-for-byte diff | **`2m 02s`** | **`63.9×`** |
| **Total cold bootstrap** | **`3h 24m`** | — |

---

## 4. Morning Review Checklist

- [ ] **No unapproved commits or pushes:** All changes remain uncommitted in the working tree for review.
- [ ] **Clean core boundaries:** `rattle/compiler/` and `rattle-sys/{src,wal,kv,tx}` are untouched.
- [ ] **Sanitization verified:** Zero host-specific identifiers, IPs, credentials, or local home paths across all new/modified files.
- [ ] **No proof shortcuts:** Zero `sorry`, `sorryAx`, custom `axiom`, `native_decide`, or `bv_decide` in `arm64-model/`; zero `proved = False`/`unproved`/`axiom` in all 23 new verified `rattle-sys/{page,btree,lsm,bloom,manifest,mvcc,db,raft,os_alloc,os_sched,ringbuf,lru,lock,wal_group,checkpoint,heap,cow,lamport,vfs,ipc,pagetable,ratelimit,quorum}` crates.

### 5-PR Split Guide (Exact `git add` Groups)

When you approve committing, stage each logical PR cleanly:

1. **PR A — `antt` macOS `LC_UUID` incremental cache**
   ```sh
   git add antt/crates/antt-elab/src/artifact.rs docs/antt-macos-cache-benchmark.md docs/antt-macos-compatibility.md
   ```
2. **PR B — `arm64-model` Lean 4 Mach-O, ABI, proofs & QEMU/fuzz runners**
   ```sh
   git add arm64-model/
   ```
3. **PR C — `rattle/tools/arm64-darwin` pure-Rattle Mach-O backend, examples & benchmarks**
   ```sh
   git add rattle/tools/arm64-darwin/
   ```
4. **PR D — `rattle-sys` verified storage & OS crates + master DST runner**
   ```sh
   git add rattle-sys/{page,btree,lsm,bloom,manifest,mvcc,db,raft,os_alloc,os_sched,ringbuf,lru,lock,wal_group,checkpoint,heap,cow,lamport,vfs,ipc,pagetable,ratelimit,quorum}/ rattle-sys/tests/run_all_dst.py
   ```
5. **PR E — Architecture blueprints & campaign report**
   ```sh
   git add docs/macos-aarch64-blueprint.md docs/rattle-db-architecture.md docs/rattle-os-kernel-roadmap.md docs/overnight-progress-report.md
   ```
