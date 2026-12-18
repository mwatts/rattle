# Headline Demos & Benchmarks

Verified demos and head-to-head benchmarks run with the Stage 5 `-O3` `build/rattle` compiler on a 16-vCPU x86-64 Linux host (AVX2 + AVX-512, 64 GiB RAM).

## 1. Headline Demos (`#9`)

| Demo | Command | Build / Verify Time | Output / Result |
|---|---|---:|---|
| **`cat` (cold)** | `echo hello \| bazel run //tests/programs/cat` | `259.2s` (`4m 19s`) | `hello` (includes one-time stdlib + logic verification) |
| **`cat` (warm)** | `echo hello \| bazel run //tests/programs/cat` | `0.56s` | `hello` |
| **`exprc`** | `bazel build //examples/exprc/cli` | `30.9s` | Emitted a **371-byte** native x86-64 ELF for `1 2 add 7 mul neg` that prints `-21` |
| **`zlib` (`assembly`)** | `bazel build //examples/zlib:programs --define=variant=assembly` | — | Verified AVX-512 compress & decompress |
| **`zlib` (`faster`)** | `bazel build //examples/zlib:programs --define=variant=faster` | `34.1s` | Verified portable x86-64 compress & decompress |
| **`ray_tracer`** | `bazel build //examples/ray_tracer/demo` | `34.7s` | Rendered `1920×1080` `room` scene (`6.0 MiB` PPM) in **`76.88s`** |
| **`mir-dump` (`#1`)** | `bazel build //tools/mir-dump:mir_dump` | `0.45s` (warm) | Decoded `cat.rtb` (`237` lines of structured MIR) |

### Low-Power Workstation Verification (4-Core Intel N100, 15 GiB RAM)

To test everyday proof-checking ergonomics on modest local hardware, we also verified `cat` and `exprc` using the copied Stage 5 `build/rattle` binary on a **4-core Intel N100 x86-64-v3 Linux host (AVX2, no AVX-512, 15 GiB RAM + 8 GiB swap, Linux 7.2)** with `user.bazelrc` set to `build --jobs=3`:

| Demo | 16-vCPU Xeon (64 GiB) | 4-Core Intel N100 (15 GiB) | Notes |
|---|---:|---:|---|
| **`cat` (cold logic + `std` proofs)** | `259.2s` (`4m 19s`) | **`806.6s` (`13m 27s`)** | Zero OOMs; AnTT automatically throttled its internal 12-job pool when free RAM reached ~3 GiB |
| **`cat` (warm)** | `0.56s` | **`1.08s`** | `hello` (verified) |
| **`exprc` (compiler + x86 proofs)** | `30.9s` | **`51.4s`** | Emitted native ELF prints `-21` |

Once the one-time stdlib and logic cache is warm, full AnTT contract/theorem verification runs comfortably on a 4-core, 15 GiB mini-PC.

### Verified `zlib` Throughput (16 MiB `.rt` Source Corpus)

Measured across 5 runs (median / best) on a 16 MiB corpus (`3.3 MiB` compressed):

| Implementation | Compress (Best) | Compress (Median) | Decompress (Best) | Decompress (Median) |
|---|---:|---:|---:|---:|
| **Rattle `zlib` (`assembly`, AVX-512)** | **`142.6 MiB/s`** (`112.2 ms`) | `142.3 MiB/s` | **`446.1 MiB/s`** (`35.9 ms`) | `444.3 MiB/s` |
| **Rattle `zlib` (`faster`)** | `119.2 MiB/s` (`134.2 ms`) | `118.9 MiB/s` | `434.7 MiB/s` (`36.8 ms`) | `430.1 MiB/s` |
| **`gzip -6` / `gzip -d`** | `30.0 MiB/s` (`533.0 ms`) | `29.9 MiB/s` | `177.4 MiB/s` (`90.2 ms`) | `175.8 MiB/s` |

## 2. Rattle `-O3` vs Rust & Bounds-Check Elimination (`#10`)

Workload: 50 passes summing a `16,000,000`-element `Vec<u32>` (`3.2 GB` total scanned) via a `#[inline(never)]` `sum_bounded(xs: &[u32], len: usize)` loop, plus a `#[inline(never)]` `at_checked(xs: &[u32], i: usize) -> u32` accessor where Rattle requires `i < length xs.now` in AnTT.

| Metric | Rattle (`o3 = True`, verified) | Rust (`rustc 1.100.1 -C opt-level=3 -C target-cpu=x86-64-v3`) |
|---|---:|---:|
| **Build time (cold external crate)** | `165.1s` (verifies `@rattle//library/{core,std}` + proofs) | `0.09s` |
| **Build time (warm cached)** | `0.57s` | — |
| **Binary size** | **`130 KB`** (static) | `4.3 MB` (dynamic) |
| **Runtime (50 × 16M `u32`)** | **`360 ms`** (`~8.89 GB/s`) | `376 ms` (`~8.51 GB/s`) |

### Disassembly: Verified Bounds-Check Elimination (`at_checked`)

Because the caller discharges `requires { i < length xs.now }` at compile time in AnTT, Rattle compiles `at_checked` to **2 instructions** with no branch and no panic stub:

```asm
00000000000035d0 <bench::at_checked>:
    35d0: 8b 04 97             mov    (%rdi,%rdx,4),%eax
    35d3: c3                   ret
```

In contrast, `rustc -C opt-level=3` retains the runtime length check and panic call:

```asm
0000000000015880 <_RNvCs98Pga8eDP2m_10rust_bench10at_checked>:
   15880: 48 81 fe 3a 30 00 00 cmp    $0x303a,%rsi
   15887: 72 07                jb     15890
   15889: 8b 87 e4 c0 00 00    mov    0xc0e4(%rdi),%eax
   1588f: c3                   ret
   15890: 50                   push   %rax
   ...
   1589d: ff 15 0d ef 03 00    call   *0x3ef0d(%rip)   # slice_index_len_fail
```

Inside `sum_bounded`, Rattle's `-O3` backend also auto-vectorizes the loop with AVX2 (`vmovups`, `vandps`, `vpsrlq`, `vpaddq` on `%ymm` registers).
