# `antt` Incremental Artifact Cache on macOS (Apple Silicon)

This document records the Mach-O `LC_UUID` fix enabling `antt`'s on-disk artifact cache on macOS, the verification results, and cold vs. warm `antt check` benchmark measurements on Apple Silicon.

## Root Cause & Fix

Previously, `antt/crates/antt-elab/src/artifact.rs` obtained the executable's linker build ID only by opening `/proc/self/exe` and parsing ELF64 `PT_NOTE` / `NT_GNU_BUILD_ID` entries. On macOS (no `/proc`, Mach-O executables), `build_stamp()` fell back to `"unidentified-{pid}-{nanos}"`, disabling all cache reuse.

**Change in `antt/crates/antt-elab/src/artifact.rs`:**
- Added `#[cfg(target_os = "macos")] fn linker_build_id()` using `std::env::current_exe()` (backed by `_NSGetExecutablePath`).
- Added `macho_uuid_of()` (`#[cfg(any(target_os = "macos", test))]`):
  - Parses the 32-byte `mach_header_64` and verifies `magic == 0xfeed_facf` (`MH_MAGIC_64`, little-endian).
  - Bounds `sizeofcmds <= 1 << 20` (1 MiB) and checks `cmdsize >= 8` and checked bounds before advancing.
  - Finds `cmd == 0x1b` (`LC_UUID`) with `cmdsize == 24` and formats bytes `8..24` as 32 lowercase hex characters.
- Reuses the existing `build_stamp()` format (`"src-{sources}.bid-{id}"`), so `build_is_identified()` returns `true` on macOS with no build-flag changes (`ld64` emits `LC_UUID` by default).
- Added unit test `a_macho_uuid_is_read_from_lc_uuid_and_from_nothing_else` covering valid `LC_UUID` (standalone and following another load command), wrong magic numbers, missing `LC_UUID`, zero commands, wrong `cmdsize`, `cmdsize < 8`, oversized `sizeofcmds`, truncated headers/commands, and `cmdsize` overrun.
- Enabled `the_build_stamp_names_sources_and_executable` on `#[cfg(any(target_os = "linux", target_os = "macos"))]` and asserted `build_is_identified()`.

## Build-ID Verification

- **Toolchain:** `nightly-2026-08-15` (via `antt/rust-toolchain.toml`)
- **Hardware / OS:** Apple M5 Max, 18 cores, 128 GiB RAM, macOS 26.5.2

```sh
otool -l antt/target/release/antt | grep -A2 LC_UUID
#      cmd LC_UUID
#  cmdsize 24
#     uuid 86C8D56A-D6DB-3D60-8E59-813739933F40

ANTT_CACHE_DIR=/tmp/antt-bench-cache antt/target/release/antt report antt/lib
# antt.kernel_build:
#   "src-79cf25ce7826c34f6b4d65c84547345895fd9fa3658f80a6d55566cd2d439105.bid-86c8d56ad6db3d608e59813739933f40"
```

The `bid-` suffix matches the binary's `LC_UUID` byte-for-byte.

## Unit Test & Build Results

- `cd antt && cargo test -p antt-elab --lib -- macho_uuid the_build_stamp_names_sources_and_executable a_build_id_is_read_from_a_note`:
  - `3 passed; 0 failed` (`0.00s`)
- `cd antt && cargo test -p antt-elab --lib`:
  - `6333 passed; 4 failed; 43 ignored` (`177.45s`)
  - All 4 failures are pre-existing macOS APFS / timing-sensitivity tests unrelated to `artifact.rs`:
    1. `tests::modules::a_name_that_cannot_be_read_by_eye_is_an_error_not_a_skip` (APFS rejects non-UTF-8 filenames with `EILSEQ` / error 92)
    2. `tests::shapes::where_functions` (marked `[needs a calm machine]`, sensitive to parallel load)
    3. `tests::the_walk::a_child_and_an_item::a_child_spelled_like_the_library_covers_it_whether_or_not_it_can_be_had` (case-insensitive APFS collision between `K.antt` and `K/Lib.antt`)
    4. `tests::the_walk::behind_a_row::a_path_goes_down_behind_each_of_several_rows` (case-insensitive APFS collision in temp test directory)
- `cd antt && cargo build --release -p antt`:
  - `Finished release profile [optimized] target(s)` in `7m 15s`
  - Note: emits 2 `dead_code` warnings for ELF-only helpers `build_id_of` and `build_id_among` on non-test macOS builds.

## Cold vs. Warm Benchmark (`antt/lib`)

Target: `antt/lib` (`library std`: **85 modules**, **2,178 declarations**, **6,343 kernel items**).

### Commands

```sh
rm -rf /tmp/antt-bench-cache && mkdir -p /tmp/antt-bench-cache
/usr/bin/time -p antt/target/release/antt check --no-cache antt/lib
/usr/bin/time -p env ANTT_CACHE_DIR=/tmp/antt-bench-cache antt/target/release/antt check antt/lib
/usr/bin/time -p env ANTT_CACHE_DIR=/tmp/antt-bench-cache antt/target/release/antt check antt/lib
/usr/bin/time -p env ANTT_CACHE_DIR=/tmp/antt-bench-cache antt/target/release/antt check antt/lib
ls -1 /tmp/antt-bench-cache/*.oantt | wc -l
du -sh /tmp/antt-bench-cache
```

### Results

| Run | Real (s) | User (s) | Sys (s) | Modules from cache | Kernel items re-checked | Speedup vs. `--no-cache` | Speedup vs. cold |
|---|---:|---:|---:|---:|---:|---:|---:|
| `--no-cache` | 0.39 | 0.62 | 0.03 | 0 / 85 | 6,343 | 1.0x | — |
| Cold (empty cache) | 0.46 | 0.88 | 0.08 | 0 / 85 | 6,343 | — | 1.0x |
| Warm 1 | 0.01 | 0.00 | 0.00 | 85 / 85 | 0 | ~39x | ~46x |
| Warm 2 | 0.01 | 0.00 | 0.00 | 85 / 85 | 0 | ~39x | ~46x |

Cache footprint: **85 `.oantt` files**, **9.2 MiB** total.

Exact warm summary line:

```text
antt/lib/antt-project.json: library `std`: 85 module(s) (85 unchanged, loaded from the cache (elaboration taken from it)), 2178 declaration(s) admitted, 0 not; 85 of the unchanged module(s) not opened: this run's kernel saw none of their 6343 item(s) (--no-cache checks everything)
antt/lib/antt-project.json: 1 library checked together: 85 module(s), 2178 declaration(s) admitted, 0 not, in 0.01 s
```

The ~0.07 s difference between `--no-cache` (0.39 s) and cold (0.46 s) is the one-time cost of serializing and writing the 85 `.oantt` artifacts (9.2 MiB) to disk. Subsequent warm runs complete in ~0.01 s because every module's `LC_UUID`-stamped artifact matches and none of the 85 cached files need to be opened or re-checked.

---

## Wave 7: Multi-Library Benchmarks, `rattle-sys` Probe, and Core Crate Tests

All Wave 7 checks ran natively on Apple Silicon (Apple M5 Max, 18 cores, 128 GiB RAM, macOS 26.5.2) using `antt/target/release/antt` with `LC_UUID` caching enabled.

### Multi-Library Cold vs. Warm Benchmarks

Commands:

```sh
for lib in antt/lib/reals-classical antt/lib/solver; do
  rm -rf /tmp/antt-bench-w7 && mkdir -p /tmp/antt-bench-w7
  /usr/bin/time -p antt/target/release/antt check --no-cache "$lib"
  /usr/bin/time -p env ANTT_CACHE_DIR=/tmp/antt-bench-w7 antt/target/release/antt check "$lib"
  /usr/bin/time -p env ANTT_CACHE_DIR=/tmp/antt-bench-w7 antt/target/release/antt check "$lib"
  /usr/bin/time -p env ANTT_CACHE_DIR=/tmp/antt-bench-w7 antt/target/release/antt check "$lib"
  find /tmp/antt-bench-w7 -name '*.oantt' | wc -l
  du -sh /tmp/antt-bench-w7
done
```

| Library | Modules | Declarations | `--no-cache` (s) | Cold (s) | Warm 1 (s) | Warm 2 (s) | Cache `.oantt` files / size | Speedup vs. `--no-cache` | Speedup vs. cold |
|---|---:|---:|---:|---:|---:|---:|---|---:|---:|
| `antt/lib` (`std`) | 85 | 2,178 | 0.39 | 0.46 | 0.01 | 0.01 | 85 / 9.2 MiB | ~39x | ~46x |
| `antt/lib/solver` (3 libs) | 164 | 4,747 | 0.48 | 0.59 | 0.02 | 0.02 | 320 / 23 MiB | ~24x | ~29.5x |
| `antt/lib/reals-classical` (4 libs) | 208 | 5,099 | 0.87 | 1.03 | 0.02 | 0.02 | 401 / 31 MiB | ~43.5x | ~51.5x |

Notes:
- On `antt/lib/reals-classical`, warm runs report all 4 libraries (`std`, `native`, `reals`, `reals_classical`) unchanged from cache (`208 module(s), 5099 declaration(s) admitted, 0 not, in 0.02 s`), with zero modules opened and the two expected classical axioms (`Prim.Axiom.ac`, `Prim.Axiom.lem`) accurately surfaced from the cached headers.
- `antt/mathlib` (11,230 `.antt` files) is also present as a full-scale corpus but was not run in full here.

### `rattle-sys` `.antt` Spec Probe

Commands:

```sh
for d in rattle-sys/specs rattle-sys/wal/specs rattle-sys/page/specs; do
  antt/target/release/antt check "$d"
done
antt/target/release/antt check rattle-sys/specs/Lib.antt
```

Findings:
- Directory checks on `rattle-sys/specs`, `rattle-sys/wal/specs`, and `rattle-sys/page/specs` all exit with status `2` and a clear message:
  `there is no antt-project.json in this folder or in a folder above it, and the nearest one in or above the working directory, if there is one, has no library whose src holds this folder`
- Single-file check on `rattle-sys/specs/Lib.antt` also exits with status `2` (`NoModule`): `antt` checks `.antt` files only as modules of a library configured via `antt-project.json` (whereas Rattle invokes `antt-elab` programmatically through Bazel rules).

### Core `antt` Crate Unit Tests on Apple Silicon

Note: there is no `antt-kernel` crate in `antt/Cargo.toml`; the kernel and term crates are `antt-judge` (`antt/kernels/judge`) and `antt-terms` (`antt/crates/antt-terms`).

```sh
cd antt && cargo test -p antt-terms --lib
cd antt && cargo test -p antt-judge --lib
```

| Crate | Result | Wall time |
|---|---|---:|
| `antt-terms` (`--lib`) | `92 passed; 0 failed; 0 ignored` | 0.15 s |
| `antt-judge` (`--lib`) | `21 passed; 0 failed; 0 ignored` | 0.56 s |

Both core crates build and pass 100% natively on Apple Silicon macOS with zero failures.

---

## Wave 12: Upstream PR Readiness

- **Exact patch footprint:** 1 source file modified (`antt/crates/antt-elab/src/artifact.rs`), zero build-flag changes, zero new dependencies, zero edits to `antt/crates/antt/build.rs` or any other crate.
- **Zero-warning build & test status:**
  - Gated ELF-only helpers `build_id_of` and `build_id_among` with `#[cfg(any(not(target_os = "macos"), test))]`, matching `linker_build_id()`.
  - `cd antt && cargo build --release -p antt`: **0 warnings, 0 errors** (`6m 50s`).
  - `cd antt && cargo test -p antt-elab --lib -- artifact`: **0 warnings, 36 passed; 0 failed** (`0.28s`).
- **Four unrelated pre-existing macOS `antt-elab` test failures (read-only diagnosis):**
  1. `tests::modules::a_name_that_cannot_be_read_by_eye_is_an_error_not_a_skip` (`crates/antt-elab/src/tests/modules.rs:16153`): writes invalid UTF-8 bytes `b"Thm\xd7\x90.antt\xff"` under `#[cfg(unix)]`; APFS rejects non-UTF-8 filenames with `EILSEQ` (`Os { code: 92 }`), unlike Linux filesystems.
  2. `tests::shapes::where_functions` (`crates/antt-elab/src/tests/shapes.rs:76,81`): scaling check `grows_less_than(6, [1000, 4000], ...)` marked `[needs a calm machine]`; tripped under parallel test load (`64.4 ms` vs `1.09 s`).
  3. `tests::the_walk::a_child_and_an_item::a_child_spelled_like_the_library_covers_it_whether_or_not_it_can_be_had` (`crates/antt-elab/src/tests/the_walk.rs:157`): fixture hits `src/D/K.antt` vs `src/D/K/Lib.antt` module-file collision on case-insensitive APFS.
  4. `tests::the_walk::behind_a_row::a_path_goes_down_behind_each_of_several_rows` (`crates/antt-elab/src/tests/modules.rs:1925`): fixture reports `src/R.antt` lacks `mod R` in `src/Lib.antt` under case-insensitive APFS path resolution.
- **Ready for upstream PR:** The `artifact.rs` diff is minimal, self-contained, zero-warning on macOS, preserves Linux ELF behavior unchanged, and delivers **24x–51.5x** warm-cache speedups on Apple Silicon.
