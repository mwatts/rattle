# Rattle Bootstrap Report

Empirical timings, verified demos, benchmarks, tooling, and next steps from bootstrapping `build/rattle` from source (`./bootstrap.sh`) on a 16-vCPU x86-64 Linux host (AVX2 + AVX-512, 64 GiB RAM) at upstream commit `3237c1496bb7566637d2bacf51c67d8c984d4e56`.

## Stage 0–5 Wall-Clock Timings

| Stage | Description | Wall Time | Speedup vs Stage 1 |
|---|---|---:|---:|
| **0 · Build AnTT** | Cargo release build of AnTT (LTO) | `17m 43s` | — |
| **1 · Stage 1** | AnTT checks `Theorem.antt` & interprets reference compiler → `stage1/bootstrap` | `2h 10m` | `1.0×` |
| **2 · Stage 2** | `stage1/bootstrap` compiles full compiler, prover, and embedded AnTT image | `43m 43s` | `3.0×` |
| **3 · Stage 3** | `stage2/rattle` builds dev compiler | `7m 24s` | `17.6×` |
| **4 · Stage 4** | `stage3/rattle` builds profile-guided `-O3` compiler | `3m 04s` | `42.4×` |
| **5 · Stage 5** | `stage4/rattle` (`-O3`) rebuilds itself + byte-for-byte diff vs Stage 4 | **`2m 02s`** | **`63.9×`** |
| **Total** | Cold from-scratch bootstrap (`./bootstrap.sh`) | **`3h 24m`** | — |

## Output Artifacts

- **`build/rattle`**: `111,869,920` bytes (`106.7 MiB`), static x86-64-v3 Linux ELF linking musl and the embedded AnTT image.
  - SHA-256: `f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0`
  - Verification: `Stages 4 and 5 are equal.` (byte-for-byte reproducible).
- **`build/cargo/release/antt`**: `60,913,392` bytes (`58.1 MiB`).
  - SHA-256: `530321fb66e10ce66d4e4e6d133808688e56776bf7357ec5df1997a0f8fd052e`
- **Compressed checkpoint bundle** (`rattle/build/rattle` + `rattle/build/cargo/release/antt` + manifest, `zstd -3`): `66.7 MiB`.

## Verified Headline Demos

All headline demos built, verified, and ran cleanly against the Stage 5 `-O3` compiler. See [demos-and-benchmarks.md](demos-and-benchmarks.md) for full tables and commands.

- **`cat`**: `259.2s` cold stdlib+logic verification (`0.56s` warm) on the 16-vCPU Xeon; **`806.6s` (`13m 27s`) cold / `1.08s` warm** on a **4-core Intel N100 (15 GiB RAM)** mini-PC with zero OOMs (`build --jobs=3`).
- **`exprc`**: `30.9s` (16-vCPU) / `51.4s` (4-core N100), compiling `1 2 add 7 mul neg` into a **371-byte** native x86-64 ELF binary that prints `-21`.
- **`zlib` (AVX-512 `assembly`)**: **`142.6 MiB/s`** compress & **`446.1 MiB/s`** decompress on a 16 MiB `.rt` corpus (`4.75×` / `2.51×` faster than `gzip -6` / `gzip -d`).
- **`ray_tracer`**: `34.7s` build; rendered `1920×1080` `room` scene (`6.0 MiB` PPM) in **`76.88s`**.

## Rattle `-O3` vs Rust & Bounds-Check Elimination

On a 50-pass loop summing `16,000,000` `u32` elements (`3.2 GB` scanned):

| Metric | Rattle (`o3 = True`, verified) | Rust (`rustc 1.100.1 -C opt-level=3 -C target-cpu=x86-64-v3`) |
|---|---:|---:|
| **Binary size** | **`130 KB`** (static) | `4.3 MB` (dynamic) |
| **Runtime** | **`360 ms`** (`~8.89 GB/s`) | `376 ms` (`~8.51 GB/s`) |
| **Warm verified build** | `0.57s` (`165.1s` cold external crate) | `0.09s` |

Because callers prove `requires { i < length xs.now }` at compile time in AnTT, Rattle compiles `at_checked` to **2 instructions** with no branch and no panic stub:

```asm
00000000000035d0 <bench::at_checked>:
    35d0: 8b 04 97             mov    (%rdi,%rdx,4),%eax
    35d3: c3                   ret
```

## Apple Silicon & Rosetta 2 Findings

See [apple-silicon-workflow.md](apple-silicon-workflow.md) for the full matrix. Inside an OrbStack `linux/amd64` container under Rosetta 2:

- **Exposed:** `bmi1`, `bmi2`, `fma`
- **Not exposed:** `avx`, `avx2`, `avx512f`
- **Result:** `--baseline`, non-AVX `-O3` Hello World, verified `cat`, and `zlib faster` all run and exit `0`; AVX-512 `zlib assembly` hangs under translation.

## Resource Usage & Practical Gotchas

- **Memory & Disk:** Peak steady-state memory during Stage 2–5 stayed well within 64 GiB (Stage 1 `build/stage1` intermediates consumed `4.6 GiB` on disk; total workspace + build artifacts stayed under `13.2 GiB`).
- **Stage 1 parallelism:** In Stage 1, `names` runs sequentially across crates before `MIR` generation fans out across all available cores. Expect low CPU utilization during `names`, followed by full core saturation during `MIR`.
- **`skipped` / `stays a call` notes:** `bootstrap.sh` prints harmless notes about functions left uncompiled in Stage 1 or calls kept non-inlined by the MIR optimizer during `-O3`. These are normal.
- **Fast subsequent rebuilds:** Saving `build/rattle` privately lets `./bootstrap.sh /path/to/rattle` skip the `2h 10m` AnTT-interpreted Stage 1 and full Cargo LTO on Stage 0.
- **Everyday crate iteration:** Standalone crates do not require rebuilding the compiler; `bazel run //pkg:target.dev` or `build/rattle build --unproved --incremental` iterates in under a second once dependencies are cached.

## Fork Tooling & Next Steps

- **Completed tooling:**
  - **`mir-dump` (`#1`):** Standalone `.rtb`/`.rtm` MIR reader in [`rattle/tools/mir-dump/`](../rattle/tools/mir-dump/README.md) (`0.45s` warm build, verified on `cat.rtb`).
  - **`bootstrap-monitor` (`#8`):** Generic `uv run --script` + `rich` dashboard in [`rattle/tools/bootstrap-monitor/`](../rattle/tools/bootstrap-monitor/README.md).
- **Open roadmap:**
  - **AArch64 Linux ELF backend (`#6`):** Native ARM64 Linux output so compiled Rattle binaries run natively on Apple Silicon containers.
  - **Self-hosted AArch64 Linux host (`#12`):** Cross-compile `antt` (`aarch64-unknown-linux-musl`) and `rattle` itself.
  - **Verified systems infrastructure (`#13`, `#14`):** `rattle-sys` + AnTT crash-consistent disk spec, followed by a verified Commit Log / WAL.
  - **Freestanding OS exploration (`#15`):** `no_std` target, `volatile` MMIO, and kernel boot/trap stubs.
