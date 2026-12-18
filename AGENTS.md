# Working with this repository

Rattle is a Rust-like language whose contracts and proofs are written in AnTT, a proof assistant. Neither is Rust, Lean or Agda, so read the matching skill before you write any.

| To write | Read |
|---|---|
| Rattle code, contracts or proofs (`.rt` files, `specs/`, `proofs/`) | [skills/rattle/SKILL.md](skills/rattle/SKILL.md), then the one below |
| AnTT definitions or proofs (`.antt` files) | [skills/antt/SKILL.md](skills/antt/SKILL.md) |

The compiler has to be [built from source](rattle/README.md#building-from-source) first, which takes hours. Check for `rattle/build/rattle` before you start that.

## Fork extensions (`wcygan/rattle`)

This fork is extending Rattle with an **unproved AArch64 Linux ELF backend** (tracked in #6) alongside developer tooling, demo benchmarks, and documentation (#7–#11).

### AArch64 roadmap & milestones
- **#1** — Standalone `.rtb`/`.rtm` MIR reader prototype
- **#2** — Minimal AArch64 Linux Hello World emitter
- **#3** — AArch64 assembler (`arm64/`) and single-pass baseline codegen (`arm64_baseline/`)
- **#4** — Port `runtime/` and `library/std/` for AArch64 Linux
- **#5** — Integrate `BuildTarget::Aarch64Linux` into `compiler/` and the ELF64 linker (`EM_AARCH64 = 183`)

### Architectural context that saves time
- **Fast iteration without rebuilding the compiler:** Once `rattle/build/rattle` exists, `./bootstrap.sh build/rattle` still takes ~45 min, whereas standalone crates compile in seconds with `rattle/build/rattle build --unproved --incremental`. `rattle bodies` (`.rtb`) and `rattle mir` (`.rtm`) emit binary `encoding::to_bytes` MIR readable via `compiler/backend/bodies`, `compiler/mir`, and `compiler/encoding`.
- **v1 target scope:** Target **AArch64 Linux ELF** first (`svc #0`, `EM_AARCH64 = 183`) using a single-pass baseline backend. Defer `codegen/quick/`, `codegen/optimizing/`, macOS Mach-O, and `refinement/` proofs (`compiler/backend/runtime/src/lib.rt` already provides `unproved_object(...)` and `Starter::Libc`).
- **Key x86-64 / Linux coupling points:**
  - `compiler/resolve/src/collect/options.rt` (`BuildTarget::X64Linux`) and `compiler/driver/src/outputs.rt`
  - `compiler/backend/{x86,codegen/baseline,runtime,abi/tables,object,link}`
  - `compiler/backend/runtime/` uses 15 Linux syscalls and pins a GPR (`r14`) for TLS rather than `fs:`/`gs:` (mirror with a callee-saved ARM64 GPR such as `x28`)
  - `library/std/src/os/linux.rt` (AArch64 Linux omits legacy non-`*at` syscalls), `library/std/src/fs/status.rt` (AArch64 `struct stat` is 128 bytes vs x86-64's 144), and `library/std/src/collections/hash_table/window.rt` (only `std` SIMD usage)

Keep public commits, issues, and docs free of host-specific IPs, credentials, cloud details, or local machine paths.
