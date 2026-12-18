# Rattle AArch64 Linux ELF Backend — Engineering Blueprint (`#3`, `#4`, `#5`)

This blueprint maps every x86-64 / Linux coupling point across `rattle/compiler/` and `rattle/library/std/` to an unproved **AArch64 Linux ELF (`aarch64-linux`, `EM_AARCH64 = 183`, `svc #0`)** port, building on the standalone prototypes in [`rattle/tools/arm64-hello/`](../rattle/tools/arm64-hello/README.md) (`#2`) and [`rattle/tools/arm64-asm/`](../rattle/tools/arm64-asm/README.md).

---

## 1. `#3` — `arm64/` Assembler & `arm64_baseline/` Single-Pass Codegen

### 1.1 Existing Workspace Baseline
`rattle/tools/arm64-asm/` already implements a working subset of an AArch64 assembler and stack-frame MIR lowerer:
- `rattle/tools/arm64-asm/src/encode.rt`: 32-bit LE instruction encoder (`Reg`, `Cond`, DP imm/reg, `LDR`/`STR`/`LDRH`/`STRH`/`LDRB`/`STRB`, `STP`/`LDP`, branches/calls, `ADR`/`ADRP` + `ADD :lo12:`, `SVC`) and `Assembler` label/PC-relative fixups.
- `rattle/tools/arm64-asm/src/elf64.rt`: Direct `ET_EXEC` ELF64 (`EM_AARCH64 = 183`) writer.
- `rattle/tools/arm64-asm/src/main.rt`: `.rtb` (`mir_library::Bodies`) lowerer verified via differential `objdump -D` and Linux `arm64` execution (`hello.elf`, `arith.elf`).

### 1.2 Exact Mirror Map: `x86/` -> `arm64/`
Actual `rattle/compiler/backend/x86/` inventory is **4,701 LOC** (`.rt` + `BUILD.bazel`):

| Existing `x86/` Subcrate | Current LOC | Planned `arm64/` Equivalent | Target LOC (Est.) | Notes & Simplifications |
|---|---:|---|---:|---|
| `rattle/compiler/backend/x86/machine/` (`src/lib.rt`: 63) | 86 | `rattle/compiler/backend/arm64/machine/` | ~70 | Hardware register enums (`GPR` `X0..X30`, `SP`/`XZR`, `FPR` `V0..V31`), register classes |
| `rattle/compiler/backend/x86/inst/` (`src/lib.rt`: 415, `src/vector.rt`: 175) | 616 | `rattle/compiler/backend/arm64/inst/` | ~350–450 | Structured A64 IR instructions; omit `vector.rt` for scalar MVP (or add minimal NEON subset) |
| `rattle/compiler/backend/x86/encode/` (`src/{bits,coding,emit,forms,lanes,lib,physical,table}.rt`, `parts/`) | 2,078 | `rattle/compiler/backend/arm64/encode/` | ~450–700 | Uniform 32-bit `u32` LE encoding vs ModRM/REX/SIB/VEX/EVEX (`encode/table.rt` alone is 639 LOC) |
| `rattle/compiler/backend/x86/assembler/` (`src/{lib,assembler,encode,fields,instruction}.rt`, `tests/`) | 1,419 | `rattle/compiler/backend/arm64/assembler/` | ~700–1,000 | Promote/expand `rattle/tools/arm64-asm/src/encode.rt` + emit `object` relocations (`ADRP`/`ADD :lo12:`, `B`/`BL`, `B.cond`/`CBZ`) |
| `rattle/compiler/backend/x86/support/` (`src/lib.rt`: 275) | 301 | `rattle/compiler/backend/arm64/support/` | ~200–250 | Endian-safe encoders, imm12/logical-bitmask (`N:immr:imms`) & `MOVZ`/`MOVK` split helpers |
| `rattle/compiler/backend/x86/theory/{laws,performs}/` | 61 | *(Deferred)* | 0 | Omitted in v1 unproved backend |
| **Total `x86/` -> `arm64/`** | **4,701** | **Total `arm64/`** | **~1,800–2,500** | ~50% smaller due to fixed-width A64 ISA & deferred proofs |

### 1.3 Exact Mirror Map: `codegen/baseline/` -> `codegen/arm64_baseline/`
Actual `rattle/compiler/backend/codegen/baseline/` (`x64_backend`) inventory is **29,185 LOC total** (**20,251 LOC in `src/`**, **8,934 LOC in `tests/` + `BUILD.bazel`**):

| `codegen/baseline/src/` Module(s) | Current LOC | `arm64_baseline` Est. LOC | Porting Notes |
|---|---:|---:|---|
| `lib.rt` (42), `scratch.rt` (70), `refusal.rt` (95), `value.rt` (157) | 364 | ~350 | `Refusal`/`Signatures` can eventually be shared or mirrored cleanly |
| `codegen.rt` (423), `function.rt` (342), `prologue.rt` (406), `frame.rt` (604), `signature.rt` (184) | 1,959 | ~1,800 | AAPCS64 `STP X29, X30, [SP, #-N]!` prologue, `X28` TLS, `X27` stack limit, 16-byte `SP` invariant |
| `call.rt` (664) + `call/{address:223,results:198,site:95,slots:157}` | 1,337 | ~1,250 | 8 arg/ret regs (`X0..X7`), `X8` indirect result (`sret`), `BL`/`BLR`, `ADRP+ADD` addresses |
| `generic.rt` (760) + `generic/{needs:179,pools:293}` | 1,232 | ~1,100 | Generic descriptor register `X9` (or `X10`) replacing `R10` |
| `intrinsic.rt` (438) | 438 | ~450 | Atomics (`LDAXR`/`STLXR` or LSE `LDADDAL`/`CASAL`), bit ops (`RBIT`/`CLZ`), traps (`BRK #0`), minimal SIMD fallback/NEON |
| `long.rt` (746) + `long/{bits:110,comparison:76,division:178,values:92,wide:487}` | 1,689 | ~1,500 | 128-bit `ADDS`/`ADCS`, `SUBS`/`SBCS`, `UMULH`/`SMULH`; 128-bit div helper parity |
| `memory.rt` (236) + `memory/{bulk:49,loans:163,repeat:407,routines:512}` | 1,367 | ~1,200 | Replace `REP MOVSB`/`REP STOSB` in `routines.rt` with ARM64 `LDP`/`STP` copy/fill/cmp loops |
| `number.rt` (10) + `number/{cast:380,float:397,integer:491,remainder:252,scalar:312}` | 1,842 | ~1,700 | Hardware `SDIV`/`UDIV` + `MSUB` (simpler than x86 `IDIV` `RDX:RAX`), scalar `S`/`D` FP (`FCVT*`, `FADD`, etc.) |
| `place.rt` (735) + `place/{open:314,run:135,tag:409}` | 1,593 | ~1,500 | Scaled/unscaled `LDR`/`STR` addressing; large offsets via `MOVZ`/`MOVK` + register-indexed `[Xn, Xm]` |
| `scopes.rt` (115) + `scopes/{table:145,terms:203,witness:359}` | 822 | ~800 | Mostly mechanical register/addressing translation |
| `statement.rt` (662) + `statement/{arms:88,assign:394,cases:225,coroutine:191,keys:66,pairs:311,placed:465,storage:221,variants:191}` | 2,814 | ~2,600 | Update `Rvalue::ThreadLocalPointer` (`assign.rt:189-192`) to `ADRP+ADD` + `ADD Xd, Xd, X28` |
| `statics.rt` (373) + `statics/{main_thunk:63,rows:82,strings:62,tables:73,writing:496}` | 1,149 | ~1,100 | Emit static pointers & `main` thunk (keep `SP` 16B-aligned) |
| `thunks.rt` (735) + `thunks/{need:175,short:325}` | 1,235 | ~1,100 | `BR X16`/`BLR` thunks; keep `SP` 16B-aligned across thunk tails |
| `vector.rt` (98) + `vector/{buffer:112,eights:344,lanes:342,making:173,masked:213,picking:189,scalars:203,sha256:208,spares:261,totals:267}` | 2,410 | ~0–400 *(MVP)* | **Defer full AVX/SIMD tree in MVP**; implement only minimal 6 SIMD intrinsics if not scalarized in `std` |
| **Total `src/` (`codegen/baseline` -> `arm64_baseline`)** | **20,251** | **~15,400–16,000** | Excludes `tests/` (mirror selective unit/integration tests incrementally) |

### 1.4 AAPCS64 Register Plan & Critical Hardware Constraints
| Role | x86-64 (`codegen/baseline` + `runtime`) | AArch64 (`arm64_baseline` + `runtime`) | Notes |
|---|---|---|---|
| Word / Ptr Arguments | `RDI, RSI, RDX, RCX, R8, R9` (6 regs) | `X0..X7` (8 regs) | AAPCS64 passes up to 8 GPR args in registers before stack spill |
| Word / Ptr Results | `RAX, RDX, RCX, RSI, RDI, R8, R9` | `X0..X7` (8 regs) | `X0..X7` holds multi-word Rattle returns |
| Indirect Result (`sret`) | Caller-passed pointer (e.g. `RDI` / `R11`) | `X8` | Matches AAPCS64 indirect result location register (`XR`) |
| Float / Vector Args & Rets | `XMM0..XMM7` | `V0..V7` (`S0..S7`, `D0..D7`) | Scalar `f32`/`f64` |
| **TLS Offset Base** | **`R14`** (callee-saved, pinned) | **`X28`** (callee-saved, pinned) | Initialized to `0` or TLS delta in `runtime/src/thread.rt` |
| **Stack Limit Pointer** | **`R15`** (callee-saved, pinned) | **`X27`** (callee-saved, pinned) | Runtime stack guard comparison (`CMP SP, X27`) |
| **Frame Pointer / Return Addr** | `RBP` / stack top `[RSP]` | `X29` (`FP`) / `X30` (`LR`) | Prologue must save `X29, X30` via `STP X29, X30, [SP, #-frame]!` |
| **Hardware Stack Pointer** | `RSP` | `SP` (`X31` in load/store/add) | **Must stay 16-byte aligned at all dereferences** |
| **Zero Register** | `xor r, r` / `0` | `XZR` / `WZR` | Simplifies zeroing stores (`STP XZR, XZR, ...`) |
| **Scratch / Linker Veneer** | `RAX, R10, R11` | `X9..X15`, `X16` (`IP0`), `X17` (`IP1`) | Reserve `X16`/`X17` for linker veneers & large-offset addr materialization |
| **Generic Witness Descriptor** | `R10` | `X9` (or `X10`) | Caller-saved non-arg register outside `X0..X8` |
| **Syscall ABI** | `RAX` = nr, `RDI,RSI,RDX,R10,R8,R9`, `syscall` | `X8` = nr, `X0..X5`, `svc #0` | Syscalls overwrite `X8` (`sret`) — safe since syscall wrapper is a leaf ABI |

**Critical Architectural Rules (x86-64 Traps to Avoid):**
1. **No red zone on AArch64:** Linux x86-64 provides a 128-byte red zone below `RSP`, which `runtime` (`thread.rt`, `report.rt`, `futex.rt`) and `baseline` rely on. AArch64 Linux has **no red zone** — asynchronous signals overwrite `[SP - ...]` immediately. Always decrement `SP` before storing locals/temps.
2. **Mandatory 16-byte `SP` alignment:** AArch64 Linux raises `SIGBUS` (`BUS_ADRALN`) on unaligned `SP` dereferences. Unlike x86-64 where `CALL` pushes 8 bytes, `BL` writes `LR` (`X30`) and leaves `SP % 16 == 0`. Round every frame size and thunk adjustment up to a multiple of 16 bytes.
3. **ARMv8.0 baseline ISA:** Target **ARMv8.0-A** (`LDAXR`/`STLXR` LL/SC loops for atomics, or an optional flag for ARMv8.1 LSE `LDADDAL`/`CASAL`) so binaries run on all `aarch64-linux` CPUs and containers.

### 1.5 MVP Scope vs. Deferred
- **In MVP (`#3`):** Scalar integer (`8/16/32/64/128`-bit) & float (`f32/f64`) arithmetic, control flow, direct & indirect calls, thunks, generics & witness tables, TLS (`ThreadLocalPointer`), `bulk`/`repeat` memory routines, atomics/intrinsics.
- **Deferred:** `codegen/quick/`, `codegen/optimizing/`, `refinement/` and `x86/theory/` proofs, macOS Mach-O (`aarch64-darwin`), `vector/sha256.rt`, AVX-512 / SVE / full NEON `vector/*` tree.

---

## 2. `#4` — `runtime/` & `library/std/` AArch64 Linux Port

### 2.1 `rattle/compiler/backend/runtime/` Porting Plan

#### A. Syscall Table (`runtime/src/linux.rt` — 15 Syscalls)
AArch64 uses `<asm-generic/unistd.h>`, with syscall number in `X8`, arguments in `X0..X5`, return in `X0` (`-4095..-1` = `-errno`), and instruction `svc #0`.

| `runtime/src/linux.rt` Constant | x86-64 `#` | AArch64 `#` | Signature / ABI Delta Notes |
|---|---:|---:|---|
| `SYS_MMAP` | `9` | `222` | Same 6 args `(addr, len, prot, flags, fd, off)` in `x0..x5` |
| `SYS_MUNMAP` | `11` | `215` | Same `(addr, len)` |
| `SYS_RT_SIGACTION` | `13` | `134` | **No `sa_restorer` field** on arm64 (24B: `sa_handler@0`, `sa_flags@8`, `sa_mask@16`; passing 32B zero-padded buffer with `sa_handler=1`, `sigsetsize=8` works cleanly) |
| `SYS_RT_SIGPROCMASK` | `14` | `135` | Same `(how, set, oldset, sigsetsize=8)` |
| `SYS_SCHED_YIELD` | `24` | `124` | Same `()` |
| `SYS_MREMAP` | `25` | `216` | Same `(old_addr, old_size, new_size, flags, new_addr)` |
| `SYS_MADVISE` | `28` | `233` | Same `(addr, len, advice)` |
| `SYS_CLONE` | `56` | `220` | **Argument order differs** (see `2.1.B`) |
| `SYS_EXIT` | `60` | `93` | Same `(code)` |
| `SYS_GETRLIMIT` | `97` | `163` | Same `(resource, rlim)` |
| `SYS_SYSINFO` | `99` | `179` | Same `(info)` (`TOTAL_MEMORY=32`, `TOTAL_SWAP=64` on LP64) |
| `SYS_FUTEX` | `202` | `98` | Same `(uaddr, op, val, timeout, uaddr2, val3)` |
| `SYS_CLOCK_GETTIME` | `228` | `113` | Same `(clockid, tp)` |
| `SYS_EXIT_GROUP` | `231` | `94` | Same `(code)` |
| `SYS_PWRITEV2` | `328` | `286` | Same `(fd, iov, vlen, pos_l, pos_h, flags)` |

#### B. `clone` Argument Order & Thread Spawn (`runtime/src/thread.rt:215-266`)
- **x86-64 `clone`:** `(flags=rdi, child_stack=rsi, ptid=rdx, ctid=r10, tls=r8)`
- **AArch64 `clone` (`#220`):** `(flags=x0, child_stack=x1, ptid=x2, tls=x3, ctid=x4)` — **`tls` and `ctid` are swapped**.
- **Port plan:** Before `svc #0`, store `(entry_fn, arg, region, 0_pad)` into a 32-byte 16-aligned frame at `child_stack - 32` (`x1 = child_stack - 32`). In the child (`x0 == 0`), load `(entry_fn, arg, region)` from `[sp]`, `add sp, sp, #32`, set `x28` (TLS), `x27` (stack limit), `x29 = 0`, and `blr` to entry.

#### C. `r14` -> `x28` TLS Pinning & Red-Zone Removal
- `rattle/compiler/backend/runtime/src/thread.rt:156`: `Mov(R14, Imm(0))` -> `Mov(X28, 0)`.
- `rattle/compiler/backend/runtime/src/thread.rt:349-369`: `find_thread_pointer` -> compute ELF `PT_TLS` offset into `X28` instead of `R14`.
- `rattle/compiler/backend/runtime/src/launch.rt:109-176`: map `R14` temp to `X14` and replace `[Rsp - ...]` temps with 16B-aligned `SP` frames.
- `rattle/compiler/backend/codegen/baseline/src/statement/assign.rt:189-192`: `Rvalue::ThreadLocalPointer(id)` loads symbol address (`ADRP + ADD :lo12:`) and executes `ADD Xd, Xd, X28`.
- Red-zone fixes: `runtime/src/report.rt:27-31`, `runtime/src/futex.rt:71`, `runtime/src/thread.rt:160, 233-234`.

#### D. Other `runtime/` x86-64 Specifics
- `runtime/src/lib.rt`: `Starter::{Linux, Libc}` & `unproved_object(...)` already exist. Replace `breakpoint()` with `BRK #0` + `UDF #0`, `ud2()` with `UDF #0`, and update `ignore_action()` to 24B/32B arm64 layout.
- `runtime/src/vdso.rt`: L38/L160 validate `EM_AARCH64` (`183`); L251-253 look up **`"__kernel_clock_gettime"`** instead of `"__vdso_clock_gettime"`.
- `runtime/src/calls.rt`: Split per-arch syscall wrapper emitters (`calls_x64.rt` / `calls_arm64.rt`).

---

### 2.2 `rattle/library/std/` AArch64 Linux Port

#### A. 9 Active Legacy Non-`*at` / `poll` Call Sites
*(All replacements work on both x86-64 and AArch64 using `AT_FDCWD = -100`.)*

| Active `std/src/` Call Site | Legacy x86-64 Call | AArch64 Replacement & Syscall `#` |
|---|---|---|
| `rattle/library/std/src/fs/links.rt:42` | `symlink` (`88`) | `symlinkat(orig, AT_FDCWD, link)` (`36`) |
| `rattle/library/std/src/fs/links.rt:50, 57` | `readlink` (`89`) | `readlinkat(AT_FDCWD, path, buf, len)` (`78`) |
| `rattle/library/std/src/fs/links.rt:71` | `lstat` (`6`) | `newfstatat(AT_FDCWD, path, &mut status, AT_SYMLINK_NOFOLLOW)` (`79`) |
| `rattle/library/std/src/fs/tree.rt:87` | `mkdir` (`83`) | `mkdirat(AT_FDCWD, path, mode)` (`34`) |
| `rattle/library/std/src/fs/tree.rt:110` | `rmdir` (`84`) | `unlinkat(AT_FDCWD, path, AT_REMOVEDIR)` (`35`) |
| `rattle/library/std/src/fs/ownership.rt:19` | `chown` (`92`) | `fchownat(AT_FDCWD, path, uid, gid, 0)` (`54`) |
| `rattle/library/std/src/fs/ownership.rt:36` | `lchown` (`94`) | `fchownat(AT_FDCWD, path, uid, gid, AT_SYMLINK_NOFOLLOW)` (`54`) |
| `rattle/library/std/src/fs/attributes.rt:118` | `chmod` (`90`) | `fchmodat(AT_FDCWD, path, mode, 0)` (`53`) |
| `rattle/library/std/src/net/socket.rt:206` | `poll` (`7`) | `ppoll(&mut entry, 1, timeout_ts_opt, 0)` (`73`) |

#### B. `struct stat` Layout & `STATUS_BYTES` (`rattle/library/std/src/fs/status.rt`)
x86-64 `struct stat` is **144 bytes**; AArch64 (`<asm-generic/stat.h>`) is **128 bytes** with reordered `st_mode`/`st_nlink`/`st_rdev`:

| Field | x86-64 Offset (`144B`) | AArch64 Offset (`128B`) |
|---|---:|---:|
| `st_dev` (`u64`) | `0` | `0` |
| `st_ino` (`u64`) | `8` | `8` |
| `st_nlink` (`u64`/`u32`) | **`16`** (`u64`) | **`20`** (`u32`) |
| `st_mode` (`u32`) | **`24`** | **`16`** |
| `st_uid` (`u32`) | **`28`** | **`24`** |
| `st_gid` (`u32`) | **`32`** | **`28`** |
| `st_rdev` (`u64`) | **`40`** | **`32`** |
| `st_size` (`i64`) | `48` | `48` |
| `st_blksize` (`i64`/`i32`) | `56` (`u64`) | `56` (`u32` + 4B pad) |
| `st_blocks` (`i64`) | `64` | `64` |
| `st_atime`/`nsec`, `st_mtime`/`nsec`, `st_ctime`/`nsec` | `72..120` | `72..120` |

**Hardcoded `144` / `STATUS_BYTES` sites:** `fs/status.rt` (L13, L53, L85, L112, L273, L285, L295), `fs/metadata.rt` (L54, L72), `fs/file/calls.rt` (L67), `os/linux.rt` (L435, L456, L476, L495).

**`statx` pitfall:** `fs/extended.rt:28-32` passes `buffer.split_at(STATUS_BYTES).0` into `Metadata::of_extended`, which reads up to byte offset `144`. Decouple `EXTENDED_BYTES` (`>= 144`) from `STATUS_BYTES` when shrinking `struct stat` to `128` on AArch64.

#### C. `collections/hash_table/window.rt` — 6 SIMD Intrinsics
`std/src/intrinsics.rt:80-87` defines only 6 SIMD intrinsics (`simd_from_array`, `simd_splat`, `simd_to_bitmask`, `simd_to_array`, `simd_select`, `simd_eq`). For MVP (`#4`), add a `[u64; 2]` SWAR byte-equality fallback in `window.rt` (zero NEON required in `arm64_baseline`).

---

## 3. `#5` — `BuildTarget::Aarch64Linux` & ELF64 Linker (`EM_AARCH64 = 183`)

- **`resolve/` & `driver/` & `cli/`:**
  - `rattle/compiler/resolve/src/collect/options.rt`: add `BuildTarget::Aarch64Linux` (`"aarch64-linux"`, wire tag `1u8`).
  - `rattle/compiler/driver/src/outputs.rt`: replace hardcoded `const TARGET: BuildTarget = BuildTarget::X64Linux` (L44) with `session.target`.
  - `rattle/compiler/cli/src/arguments.rt`, `steps.rt`, `cli/rattle/src/build.rt`: add `--target <x86_64-linux | aarch64-linux>`.
- **`codegen/` & `abi/tables/`:**
  - Dispatch `codegen/src/{lib,define,code,program,linked}.rt`, `build/src/{generate,fallbacks}.rt`, `specializing/`, and `objects/src/emitter.rt` on `BuildTarget`.
  - Parameterize `abi/tables/src/{stubs,line,routine}.rt` (currently emitting `x86_assembler::Instruction`) to emit AArch64 instructions (`MOVZ`/`MOVK`, `LDR`/`STR`, `CSEL`, `LDXR`/`STXR` or `CASAL`).
- **`object/` & `link/`:**
  - `link/src/elf/format.rt`: add `EM_AARCH64: u16 = 183`, `R_AARCH64_RELATIVE: u64 = 1027`.
  - `link/src/elf.rt`: target-switch header machine (L137) and dynamic pointer reloc (L111).
  - `link/src/contents.rt:33`: replace `0xcc` padding with 4B `UDF #0` (`0x00,0x00,0x00,0x00`) or `BRK #0`.
  - `link/src/relink/image.rt:24,508-512`: replace 5B `0xe9` jump with 4B `B <imm26>`.
  - `object/src/relocation.rt`: add `Branch26` (`±128 MiB`), `PageHi21`/`PageLo12` (`ADRP+ADD`, `±4 GiB`), and `CondBranch19`/`TestBranch14`.
  - `object/src/stubs.rt` & `link/src/reach.rt`: add 16B `ADRP X16; ADD X16; BR X16` veneers for calls exceeding `±128 MiB`.

---

## 4. Recommended PR / Sequencing Strategy

1. **PR 1 (`#3a`) — `arm64/` Assembler & ISA Verification:** Harden `rattle/tools/arm64-asm/src/encode.rt` into `rattle/compiler/backend/arm64/{machine,inst,support,encode,assembler}` (add scalar FP, atomics, 128-bit carries, reloc emission).
2. **PR 2 (`#5a`) — `object/` + `link/` + `abi/tables/` AArch64 ELF64:** `EM_AARCH64 = 183`, `R_AARCH64_RELATIVE`, `ADRP+ADD`/`Branch26` relocs, `UDF #0` padding, `X16` veneers, AArch64 table runtime.
3. **PR 3 (`#4a`) — `runtime/` AArch64 Linux Port:** 15 syscalls (`svc #0`), `X28` TLS, `X27` stack limit, 16B `SP`, zero red-zone, `clone` fix, `__kernel_clock_gettime` vDSO.
4. **PR 4 (`#4b`) — `library/std/` AArch64 Compatibility:** 9 `*at`/`ppoll` migrations, decoupled `STATUS_BYTES`/`EXTENDED_BYTES`, AArch64 `os/linux.rt` syscalls, `window.rt` SWAR fallback.
5. **PR 5 (`#3b`) — `arm64_baseline/` Single-Pass Codegen:** Mirror `codegen/baseline/src/` (~15k LOC excluding `vector/`), tested standalone against `.rtb` before compiler integration.
6. **PR 6 (`#5b`) — `resolve/`, `driver/`, `codegen/`, `cli/` Integration:** Wire `BuildTarget::Aarch64Linux` + `--target aarch64-linux`, rebuild compiler via `./bootstrap.sh build/rattle`, and run cross-compiled demos on `linux/arm64`.
