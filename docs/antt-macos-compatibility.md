# `antt` macOS (Apple Silicon) Compatibility Matrix

Native compatibility and test matrix for the `antt` workspace on Apple Silicon macOS with the minimal Mach-O `LC_UUID` caching patch in `antt/crates/antt-elab/src/artifact.rs`.

## Environment

- **Hardware / OS:** Apple M5 Max, 18 cores, 128 GiB RAM, macOS 26.5.2 (APFS, case-insensitive)
- **Toolchain:** `nightly-2026-08-15` (via `antt/rust-toolchain.toml`)
- **Release binary:** `cd antt && cargo build --release -p antt` — **0 warnings, 0 errors**

## Workspace Crate Test Matrix (`cargo test -p <crate> --lib`)

| Crate | Passed | Failed | Ignored | Test time | Notes |
|---|---:|---:|---:|---:|---|
| `antt-appendvec` | 16 | 0 | 0 | 0.02 s | `mmap`/`mprotect`/`munmap` arena storage |
| `antt-bytes` | 12 | 0 | 0 | 0.06 s | Binary read/record encoding |
| `antt-terms` | 92 | 0 | 0 | 0.14 s | Core term representation & hashing |
| `antt-judge` | 21 | 0 | 0 | 0.58 s | Kernel judge (`kernels/judge`) |
| `antt-values` | 10 | 0 | 0 | 0.18 s | Evaluation values |
| `antt-formats` | 0 | 0 | 0 | 0.00 s | No unit tests defined in `--lib` |
| `antt-text` | 162 | 0 | 0 | 4.29 s | Parser, lexer, printer, binary codec |
| `antt-tree` | 0 | 0 | 0 | 0.00 s | No unit tests defined in `--lib` |
| `antt-refiner` | 9 | 0 | 0 | 0.02 s | Refiner |
| `antt-matches` | 377 | 0 | 1 | 0.10 s | Pattern matching & coverage |
| `antt-ide` | 0 | 0 | 0 | 0.00 s | No unit tests defined in `--lib` |
| `antt-tactics` | 12 | 0 | 0 | 0.56 s | Tactics |
| `antt-native` | 20 | 0 | 0 | 0.21 s | Built-in native extensions (`nat`/`list`/`char`/`string`) |
| `antt-elab` (`-- artifact`) | 36 | 0 | 0 | 0.28 s | Zero warnings; includes Mach-O `LC_UUID` & `build_is_identified()` |
| `antt-elab` (full `--lib`) | 6,333 | 4 | 43 | 177.45 s | 4 pre-existing macOS APFS/timing failures (below) |

**Core crate subtotal (13 crates above `antt-elab`):** **731 passed, 0 failed, 1 ignored** (54 s total wall time including incremental compilation).

## Pre-Existing macOS `antt-elab` Test Failures (4 / 6,337)

All 4 failures in the full `antt-elab --lib` suite are unrelated to `artifact.rs`:

1. `tests::modules::a_name_that_cannot_be_read_by_eye_is_an_error_not_a_skip` (`crates/antt-elab/src/tests/modules.rs:16153`): writes non-UTF-8 bytes `b"Thm\xd7\x90.antt\xff"` under `#[cfg(unix)]`; macOS APFS rejects invalid UTF-8 filenames with `EILSEQ` (`Os { code: 92 }`), unlike Linux ext4/tmpfs.
2. `tests::shapes::where_functions` (`crates/antt-elab/src/tests/shapes.rs:76,81`): scaling check `grows_less_than(6, [1000, 4000], ...)` explicitly tagged `[needs a calm machine]`; tripped under parallel test load (`64.4 ms` at `n=1000` vs `1.09 s` at `n=4000`).
3. `tests::the_walk::a_child_and_an_item::a_child_spelled_like_the_library_covers_it_whether_or_not_it_can_be_had` (`crates/antt-elab/src/tests/the_walk.rs:157`): fixture collides on case-insensitive APFS (`src/D/K.antt` vs `src/D/K/Lib.antt`).
4. `tests::the_walk::behind_a_row::a_path_goes_down_behind_each_of_several_rows` (`crates/antt-elab/src/tests/modules.rs:1925`): fixture reports `src/R.antt` lacks `mod R` in `src/Lib.antt` under case-insensitive APFS path resolution.

## Upstream PR Patch Summary

```text
 antt/crates/antt-elab/src/artifact.rs | 165 +++++++++++++++++++++++++++++++++-
 1 file changed, 164 insertions(+), 1 deletion(-)
```

- **Scope:** Single-file diff in `antt/crates/antt-elab/src/artifact.rs`. Zero build-flag changes, zero new dependencies, zero edits to other crates.
- **What it changes:**
  - Adds `#[cfg(target_os = "macos")] fn linker_build_id()` using `std::env::current_exe()` (`_NSGetExecutablePath`).
  - Adds `macho_uuid_of()` (`#[cfg(any(target_os = "macos", test))]`) reading 64-bit little-endian Mach-O `LC_UUID` (`0x1b`, `cmdsize == 24`) with bounded header/command validation (`sizeofcmds <= 1 << 20`, `cmdsize >= 8`, checked slice bounds).
  - Gates ELF-only `build_id_of` and `build_id_among` with `#[cfg(any(not(target_os = "macos"), test))]` so macOS builds produce **0 warnings**.
  - Adds unit test `a_macho_uuid_is_read_from_lc_uuid_and_from_nothing_else` and enables `the_build_stamp_names_sources_and_executable` on `any(target_os = "linux", target_os = "macos")`.
- **Caching speedup summary** (details in [`docs/antt-macos-cache-benchmark.md`](antt-macos-cache-benchmark.md)):
  - `antt/lib` (`std`, 85 modules): `0.39 s` `--no-cache` / `0.46 s` cold -> **`0.01 s` warm** (~39x–46x)
  - `antt/lib/solver` (164 modules): `0.48 s` `--no-cache` / `0.59 s` cold -> **`0.02 s` warm** (~24x–29.5x)
  - `antt/lib/reals-classical` (208 modules): `0.87 s` `--no-cache` / `1.03 s` cold -> **`0.02 s` warm** (~43.5x–51.5x)
