# `arm64-darwin`

Standalone AArch64 Darwin Mach-O 64-bit (`MH_OBJECT`) compiler backend for Apple Silicon macOS.

Reads a compiled Rattle crate's `.rtb` (`mir_library::Bodies`) file and emits a relocatable ARM64 Mach-O object file (`MH_OBJECT`) that links natively on macOS using `/usr/bin/ld` against `libSystem.B.dylib`.

## Layout

- [`BUILD.bazel`](BUILD.bazel): `rattle_binary` target (`name = "arm64_darwin"`, `proved = False`).
- [`src/encode.rt`](src/encode.rt): 32-bit little-endian AArch64 encoder (strictly omits Darwin-reserved `x18`, preserves `x29`/`x30`, keeps `sp` 16-byte aligned, supports `msub`, `udiv`/`sdiv`, byte/half/word/dword loads & stores, and relocation placeholders for `BRANCH26`, `PAGE21`, and `PAGEOFF12`).
- [`src/macho.rt`](src/macho.rt): Pure-Rattle Mach-O 64-bit `MH_OBJECT` writer (`mach_header_64`, `LC_SEGMENT_64` with `__TEXT,__text` and optional `__TEXT,__cstring`, `LC_BUILD_VERSION`, `LC_SYMTAB`, `relocation_info`).
- [`src/lower.rt`](src/lower.rt): `.rtb` MIR lowerer supporting integer constants, stack-frame locals, stack arrays (`WithStorage` + `Intrinsic::Repeat` byte-fill), array element stride (`Projection::Element` vs `Projection::Further`), binary ops (`add`/`sub`/`mul`/`udiv`/`sdiv`/`msub`/bitwise/shifts), comparisons, conditional branches/loops, multi-arg 2-word calls, slice indexing (`len`, `RangeTo`), `return`, static byte-array literals (`__TEXT,__cstring` + `PAGE21`/`PAGEOFF12`), and `_open` (with Darwin AAPCS64 variadic stack `mode` spill)/`_close`/`_unlink`/`_read`/`_write`/`_malloc`/`_free`/`_exit` relocations (`BRANCH26`), plus `--demo-hello`.
- [`src/main.rt`](src/main.rt): CLI driver (supports `--demo-hello`, executable `.rtb`, and `--lib` for library `.rtb` bundles without `main`).
- [`examples/`](examples/): End-to-end sample programs (`hello_darwin.rt`, `arith_darwin.rt`, `fib_darwin.rt`, `crc32c_darwin.rt`, `cat_darwin.rt`, `rattle_sys_darwin.rt`, `bench_crc32c_darwin.rt`, `kv_darwin.rt`, `bloom_darwin.rt`, `lsm_merge_darwin.rt`, `btree_darwin.rt`, `manifest_darwin.rt`, `wal_disk_darwin.rt`, `raft_darwin.rt`, `os_alloc_darwin.rt`, `os_sched_darwin.rt`, `ringbuf_darwin.rt`, `lru_darwin.rt`, `lock_darwin.rt`, `group_commit_darwin.rt`, `checkpoint_darwin.rt`, `db_e2e_darwin.rt`, `heap_darwin.rt`, `heap_wal_darwin.rt`, `vfs_darwin.rt`, `ipc_darwin.rt`, `pagetable_darwin.rt`, `ratelimit_darwin.rt`, `quorum_darwin.rt`).
- [`bench/`](bench/): Matching C reference (`bench_crc32c.c`), native Apple Silicon benchmark harness (`run_bench.sh`), and C harness for direct `rattle-sys` symbol invocation (`call_rattle_sys.c`).
- [`scripts/test_darwin.sh`](scripts/test_darwin.sh): Native macOS link, inspect (`file`/`otool`/`nm`), and execute harness (accepts optional `REMOTE_HOST` env var).

## Building

```sh
bazel build //tools/arm64-darwin:arm64_darwin
```

## Usage

```sh
# Built-in hello demo using _write + __TEXT,__cstring relocations
arm64_darwin --demo-hello --output /tmp/arm64-darwin-out/demo_hello.o

# Compile a real Rattle .rtb file to ARM64 Mach-O object
arm64_darwin input.rtb --output /tmp/arm64-darwin-out/input.o

# Compile a library .rtb bundle (no `main` required)
arm64_darwin --lib library.rtb --output /tmp/arm64-darwin-out/library.o
```

## Verification on Apple Silicon macOS

```sh
chmod +x scripts/test_darwin.sh bench/run_bench.sh
REMOTE_HOST=<linux-build-host> ./scripts/test_darwin.sh
./bench/run_bench.sh
```

Or, if `.o` files are already present in `/tmp/arm64-darwin-out/`:

```sh
./scripts/test_darwin.sh
./bench/run_bench.sh
```

All 30 verified binaries:
- `hello_darwin`: prints `Hello from Rattle on Apple Silicon!` via `_write` relocation, exits `0`.
- `demo_hello`: built-in demo printing `Hello from Rattle on Apple Silicon!`, exits `0`.
- `arith_darwin`: computes `6 * 8 - 10 + 4 = 42` from `.rtb` MIR, exits `42`.
- `fib_darwin`: computes `fib(10) = 55` with a Rattle `while` loop from `.rtb` MIR, exits `55`.
- `crc32c_darwin`: pure-Rattle CRC-32C over `"123456789"` computing `0xe3069283`, prints `crc32c: 0xe3069283 OK`, exits `0`.
- `cat_darwin`: minimal real `cat` copying stdin to stdout in a loop via `_read` + `_write` relocations and a 64-byte stack buffer, exits `0`.
- `rattle_sys_darwin`: standalone driver executing the verified `rattle-sys` `crc32c` + little-endian `u32`/`u64` framing logic, prints `rattle-sys darwin: u64+u32+crc32c=0xe3069283 OK`, exits `0`.
- `bench_crc32c_darwin`: 16 MiB (`65,536 x 256 B`) pure bit-by-bit CRC-32C throughput benchmark, exits `0`.
- `kv_darwin`: self-contained in-memory KV store + CRC-32C integrity verifier (insert, overwrite, lookup hit/miss, checksum delta & re-read check), prints `kv_darwin: put/get/crc32c OK`, exits `0`.
- `bloom_darwin`: 256-bit (32-byte) Bloom filter with CRC-32C double hashing (`k = 3`), union merge, and 0 false negatives across both individual and merged filters, prints `bloom_darwin: insert/query/union OK`, exits `0`.
- `lsm_merge_darwin`: 2-way sorted-run LSM merge compactor with newer-wins duplicate resolution and strict sortedness check, prints `lsm_merge_darwin: 2-way merge OK`, exits `0`.
- `btree_darwin`: ordered B-Tree node supporting binary search, ordered insert + duplicate update, median split into `(left, promoted, right)`, and range scan, prints `btree_darwin: bsearch/insert/split/range OK`, exits `0`.
- `manifest_darwin`: atomic LSM Manifest / VersionSet applying `AddRun` and `Compact` CRC-32C WAL records with truncated-tail and bit-flip crash rollback, prints `manifest_darwin: atomic compact/recovery OK`, exits `0`.
- `wal_disk_darwin`: persistent on-disk WAL + CRC-32C crash recovery using real `libSystem.B.dylib` `_open`/`_write`/`_read`/`_close`/`_unlink` relocations (writes 3 records + 7-byte torn tail, recovers all 3 from disk, unlinks temp file), prints `wal_disk_darwin: persistent write/crash/recover OK`, exits `0`.
- `raft_darwin`: Raft election safety, term monotonicity, log append/matching prefix preservation, and quorum commit monotonicity verifier, prints `raft_darwin: election/log/commit safety OK`, exits `0`.
- `os_alloc_darwin`: physical page-frame bitmap allocator with contiguous allocation, double-free & out-of-range rejection, and frame conservation checks, prints `os_alloc_darwin: alloc/free/conservation OK`, exits `0`.
- `os_sched_darwin`: deterministic round-robin OS task scheduler verifying spawn, duplicate PID rejection, FIFO tick rotation, block/wake transitions, and task conservation, prints `os_sched_darwin: rr/block/wake/conservation OK`, exits `0`.
- `ringbuf_darwin`: fixed-capacity FIFO SPSC ring buffer verifying wrap-around push/pop order, full-buffer rejection, and empty-pop rejection, prints `ringbuf_darwin: fifo/wrap/full/empty OK`, exits `0`.
- `lru_darwin`: 4-entry LRU page-cache eviction verifier (insert, hit promotes to MRU, miss on full evicts exact LRU tail, capacity bounded, unique keys), prints `lru_darwin: mru/evict/bounds OK`, exits `0`.
- `lock_darwin`: shared/exclusive reader-writer lock manager verifier (shared compatibility, exclusive exclusion, release restoration, mutual exclusion checked after every op), prints `lock_darwin: s/x mutex/compat/release OK`, exits `0`.
- `group_commit_darwin`: group-commit WAL batcher verifying strict LSN monotonicity across enqueue/flush, empty-flush idempotence, `committed_lsn < next_lsn`, and zero lost commits across batches, prints `group_commit_darwin: lsn/batch/flush OK`, exits `0`.
- `checkpoint_darwin`: database checkpoint & WAL truncation verifier (`cp_advance` clamped to `committed_lsn`, monotonic `cp_lsn`, `cp_truncate_wal` drops `<= cp_lsn` and retains all `> cp_lsn`), prints `checkpoint_darwin: advance/truncate/safe OK`, exits `0`.
- `db_e2e_darwin`: end-to-end mini-DB showcase combining memtable, Bloom filter, CRC-32C checksum, MVCC snapshot reads, LRU page cache, and checkpoint verification, prints `db_e2e_darwin: memtable/bloom/crc32c/mvcc/lru/cp OK`, exits `0`.
- `heap_darwin`: dynamic heap allocation via `libSystem.B.dylib` `_malloc`/`_free` relocations (allocates 256-byte buffer, checks non-null, writes pattern, verifies CRC-32C `0xe36e334b`, frees), prints `heap_darwin: malloc/write/crc32c/free OK`, exits `0`.
- `heap_wal_darwin`: heap-backed persistent WAL + CRC-32C crash recovery (`_malloc` tx buffer -> encode 3 WAL records + 7-byte torn tail -> `_open`/`_write`/`_close` -> `_free` -> `_malloc` rx buffer -> `_open`/`_read`/`_close`/`_unlink` -> recover all 3 -> `_free`), prints `heap_wal_darwin: malloc/wal/disk/recover/free OK`, exits `0`.
- `vfs_darwin`: in-memory virtual filesystem (8-entry inode & directory table: `create`, duplicate reject, `lookup`, `write`, `unlink`, double-unlink reject, `unique_filenames` & `other_files_preserved` checks), prints `vfs_darwin: create/lookup/write/unlink OK`, exits `0`.
- `ipc_darwin`: capability-checked microkernel IPC channel (unauthorized send/recv denied without mutation, `grant_cap`, bounded 4-slot FIFO ring with wrap-around), prints `ipc_darwin: cap/fifo/bounded OK`, exits `0`.
- `pagetable_darwin`: W^X virtual-to-physical page table mapper (maps RX code & RW data pages, rejects RWX without mutation, translates hits/misses, unmaps and verifies cleared translation), prints `pagetable_darwin: map/translate/unmap/wx OK`, exits `0`.
- `ratelimit_darwin`: token-bucket rate limiter (clamped monotone refill to `cap`, exact deduction on `take`, rejection without mutation when `tokens < cost`, `tokens <= cap` after every op), prints `ratelimit_darwin: refill/take/cap OK`, exits `0`.
- `quorum_darwin`: distributed quorum read/write verifier (`N=5, R=3, W=3`, exhaustive `R+W>N` overlap check, stale-replica reads returning latest version, monotonic version rejection of stale writes), prints `quorum_darwin: intersect/latest/mono OK`, exits `0`.

## Native Apple Silicon CRC-32C Throughput Benchmark

Measured on Apple Silicon macOS (`arm64`, 16 MiB = `65,536 x 256 B` buffer, median of 5 runs via `./bench/run_bench.sh`):

| Implementation | Median time | Throughput | Notes |
|---|---:|---:|---|
| `rattle arm64-darwin` (Wave 7 baseline) | `526.42 ms` | `30.39 MiB/s` | Initial single-pass stack baseline |
| `rattle arm64-darwin` (Wave 8 `slot_cache`) | `361.76 ms` | `44.23 MiB/s` | `1.46x` faster than baseline |
| `rattle arm64-darwin` (Wave 9 `slot_cache` + imm-fold) | `356.71 ms` | `44.85 MiB/s` | `1.48x` faster than baseline |
| `rattle arm64-darwin` (Wave 13 + `x19`–`x27` regalloc) | `337.32 ms` | `47.43 MiB/s` | **`1.56x` faster** than baseline; **`1.22x` faster than `clang -O0`** |
| `clang -O0 -arch arm64` | `410.29 ms` | `39.00 MiB/s` | Unoptimized C reference |
| `clang -O3 -arch arm64` | `2.12 ms` | `7537.39 MiB/s` | Optimized C (loop-folded/inlined) |
| `clang -O3 -march=armv8-a+crc` (`crc32cb`) | `2.37 ms` | `6741.57 MiB/s` | Hardware ARMv8 CRC-32C instruction |

Wave 13 adds loop-depth-weighted callee-saved register promotion (`x19`–`x27`, saved/restored in 16-byte-aligned `STP`/`LDP` pairs above the local frame, strictly preserving `x18`, `x29`, and `x30`) for non-escaping scalar locals in `src/lower.rt`. Combined with the basic-block peephole optimizer in `src/encode.rt` (SP-relative store-to-load forwarding, redundant `mov Rd, Rd` / zero-immediate `add`/`sub` elimination, and constant-register immediate folding for `add`/`sub`/`cmp`/`and` masks/`lsl`/`lsr` shifts), pure-Rattle codegen runs **1.56x faster** than the Wave 7 baseline and **1.22x faster** than `clang -O0`.

## Native Execution Latency

Measured end-to-end on Apple Silicon macOS (`arm64`) using Python `time.perf_counter()` (1 warmup + median of 5 runs per binary in `/tmp/arm64-darwin-out/`, including process launch and `libSystem.B.dylib` dynamic linking):

```sh
python3 -c '
import statistics, subprocess, time
for b in ["hello_darwin","crc32c_darwin","kv_darwin","bloom_darwin","btree_darwin","manifest_darwin","db_e2e_darwin","heap_darwin","heap_wal_darwin"]:
    p = f"/tmp/arm64-darwin-out/{b}"
    subprocess.run([p], stdout=subprocess.DEVNULL, check=True)
    ts = []
    for _ in range(5):
        t0 = time.perf_counter()
        subprocess.run([p], stdout=subprocess.DEVNULL, check=True)
        ts.append((time.perf_counter() - t0) * 1000.0)
    print(f"{b}: median={statistics.median(ts):.2f} ms (min={min(ts):.2f}, max={max(ts):.2f})")
'
./scripts/test_darwin.sh
```

| Binary / Suite | Median | Min | Max |
|---|---:|---:|---:|
| `hello_darwin` | `1.98 ms` | `1.65 ms` | `2.09 ms` |
| `crc32c_darwin` | `1.69 ms` | `1.56 ms` | `2.12 ms` |
| `kv_darwin` | `1.64 ms` | `1.56 ms` | `1.69 ms` |
| `bloom_darwin` | `1.58 ms` | `1.53 ms` | `2.21 ms` |
| `btree_darwin` | `1.76 ms` | `1.65 ms` | `1.99 ms` |
| `manifest_darwin` | `1.64 ms` | `1.46 ms` | `1.89 ms` |
| `db_e2e_darwin` | `1.62 ms` | `1.54 ms` | `1.70 ms` |
| `heap_darwin` | `1.59 ms` | `1.44 ms` | `2.00 ms` |
| `heap_wal_darwin` | `1.75 ms` | `1.68 ms` | `1.95 ms` |
| `scripts/test_darwin.sh` (all 25 binaries: inspect + `ld` + run) | `4.08 s` | — | — |

## Direct `rattle-sys` Library Compilation Probe

Tested compiling the unmodified `rattle-sys/src/crc32c.rt` and prebuilt `rattle-sys/bazel-bin/rattle_sys.rtb` directly with `rattle bodies` + `arm64_darwin --lib`:

- `rattle bodies --crate-name rattle_sys_crc32c ... rattle-sys/src/crc32c.rt`: **exit `0`** (emits `.rtb` cleanly).
- `arm64_darwin --lib rattle_sys_real_crc32c.rtb`: stops at `error: unsupported call target 0x2cfa4f63c2bb8c0c` (the slice iterator call emitted by `for &b in data` in `crc32c_update`).
- `arm64_darwin --lib rattle-sys/bazel-bin/rattle_sys.rtb`: stops at `error: unsupported call target 0x4a36805d93e71322` (external `core`/`std` helper call from `codec.rt`).
- Next step to link [`bench/call_rattle_sys.c`](bench/call_rattle_sys.c) directly against unmodified `rattle-sys`: lower `core::slice::iter` / `Iterator::next` in `src/lower.rt`.
