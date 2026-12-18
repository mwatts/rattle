# Rattle Bootstrap Report

Empirical timings, resource usage, and practical notes from bootstrapping `build/rattle` from source (`./bootstrap.sh`) on a 16-vCPU x86-64 Linux host (AVX2 + AVX-512, 64 GiB RAM) at upstream commit `3237c1496bb7566637d2bacf51c67d8c984d4e56`.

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

## Resource Usage & Practical Gotchas

- **Memory & Disk:** Peak steady-state memory during Stage 2–5 stayed well within 64 GiB (Stage 1 `build/stage1` intermediates consumed `4.6 GiB` on disk; total workspace + build artifacts stayed under `13.2 GiB`).
- **Stage 1 parallelism:** In Stage 1, `names` runs sequentially across crates before `MIR` generation fans out across all available cores. Expect low CPU utilization during `names`, followed by full core saturation during `MIR`.
- **`skipped` / `stays a call` notes:** `bootstrap.sh` prints harmless notes about functions left uncompiled in Stage 1 or calls kept non-inlined by the MIR optimizer during `-O3`. These are normal.
- **Fast subsequent rebuilds:** Saving `build/rattle` privately lets `./bootstrap.sh /path/to/rattle` skip the `2h 10m` AnTT-interpreted Stage 1 and full Cargo LTO on Stage 0, cutting compiler rebuilds down significantly.
- **Everyday crate iteration:** Standalone crates do not require rebuilding the compiler; `bazel run //pkg:target.dev` or `build/rattle build --unproved --incremental` iterates in under a second once dependencies are cached.
