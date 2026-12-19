# Verified AArch64 Stack Compiler (`arm64-model`)

A standalone Lean 4 prototype formalizing user-mode 64-bit AArch64 instruction encoding/decoding, byte-addressed operational semantics (including Linux `svc #0` syscalls), direct static `EM_AARCH64 = 183` ELF64 emission, native macOS ARM64 Mach-O 64-bit `MH_OBJECT` emission, a zero-`sorry` verified stack-machine expression compiler, a 100-case hardware differential fuzzer, a 20-case native Apple Silicon Mach-O test suite, and a bare-metal QEMU PL011 UART boot demo.

## Layout

- `Arm64/Isa.lean`: 32-bit AArch64 `Instr` AST (`movz`, `movk`, `addImm`, `subImm`, `subsImm`, `addReg`, `subReg`, `mul`, `andReg`, `orrReg`, `eorReg`, `lslReg`, `lsrReg`, `udiv`, `cmpReg`, `ldr64`, `str64`, `str32`, `b`, `bl`, `bCond`, `svc`, `hvc`, `ret`), `encode : Instr → UInt32`, `decode : UInt32 → Option Instr`, and proved round-trip theorem `decode_encode`.
- `Arm64/Semantics.lean`: User-mode AArch64 state (`regs : Fin 31 → UInt64` with `xzr` semantics, `sp`, `pc`, `NZCV`, byte-addressed `mem : UInt64 → UInt8`, `halted`, `exitCode`, `stdout`), little-endian 32-bit instruction fetch/decode `step`, fuel-bounded `run`, Linux `svc #0` (`x8 = 64` `SYS_write`, `x8 = 94` `SYS_exit_group`), `hvc #0` PSCI shutdown, and memory/instruction-loading lemmas.
- `Arm64/Elf64.lean`: Direct static `EM_AARCH64` (`183`) ELF64 executable writer (`Elf64_Ehdr` + `PT_LOAD` segment at `0x400000`, entry at `0x400080`).
- `Arm64/MachO.lean`: Pure Lean 4 64-bit ARM64 Mach-O relocatable object (`MH_OBJECT`) writer (`mach_header_64`, `LC_SEGMENT_64` with `__TEXT,__text` and optional `__TEXT,__cstring`, `LC_BUILD_VERSION` for macOS 15.0, `LC_SYMTAB`, plus `RelocInfo` for `ARM64_RELOC_BRANCH26`, `ARM64_RELOC_PAGE21`, and `ARM64_RELOC_PAGEOFF12`). Wraps `Arm64.Demo.compileExpr` with a Darwin AAPCS64 epilogue returning `e.eval` in `x0`/`w0` via `ret x30` while preserving `x29`/`x30`, 16-byte `sp` alignment, and leaving reserved `x18` untouched.
- `Arm64/DarwinAbi.lean`: Formal Apple AAPCS64 `libSystem.B.dylib` foreign-call ABI contracts (`CallContract`, `WriteContract`, `ExitContract`) and a verified caller program (`--darwin-hello`) printing `"Hello from Lean-verified Mach-O!\n"` via `adrp`/`add` (`PAGE21`/`PAGEOFF12` to `__TEXT,__cstring`) + `bl _write` (`BRANCH26`), with machine-checked invariants (`helloCaller_no_x18`, `helloCaller_sp_aligned_16`, `helloCaller_sp_balanced`, `helloCaller_relocs_valid`, `helloCaller_preserves_fp_lr_paired`, `helloCaller_macho_magic`, `helloCaller_instr_preserved`, `helloCaller_cstr_null_terminated`).
- `Arm64/DataSection.lean`: Verified writable `__DATA,__data` (`S_REGULAR`) Mach-O `MH_OBJECT` emitter (`--data-demo basic` -> `_g_counter` `40+2=42`, `--data-demo loop` -> `40+5=45`) using `PAGE21`/`PAGEOFF12` load-modify-store-reload with 14 machine-checked ABI, relocation, magic, and instruction-preservation theorems.
- `Arm64/BSearch.lean`: Formally modeled & AArch64-compiled binary search over a sorted 8-element `u64` stack array (`[5, 12, 19, 27, 34, 48, 61, 75]`) via `--bsearch <target>`, proving `bsearch_no_x18`, `bsearch_sp_aligned_16`, `bsearch_preserves_fp_lr`, `bsearch_instr_preserved`, `bsearchRef_sorted_hit`, and `bsearchRef_miss`.
- `Arm64/RingBuf.lean`: Formally modeled & AArch64-compiled fixed-capacity (`CAP = 8`) FIFO/wrap-around ring buffer (`--ringbuf fifo` -> `30`, `--ringbuf wrap` -> `9`) proving `rbRef_bounds`, `rbRef_wrap_exact`, `rbRef_fifo_exact`, `rbFifo_no_x18`, `rbWrap_no_x18`, `rbFifo_sp_aligned_16`, `rbWrap_sp_aligned_16`, `rbFifo_preserves_fp_lr`, `rbWrap_preserves_fp_lr`, `rbFifo_instr_preserved`, and `rbWrap_instr_preserved`.
- `Arm64/LruCache.lean`: Formally modeled & AArch64-compiled 4-entry LRU page-cache simulation (`--lru hit` -> `10`, `--lru evict` -> `20`) proving `lruRef_capacity_bounded`, `lruRef_mru_head`, `lruRef_evicts_tail`, `lruHit_no_x18`, `lruEvict_no_x18`, `lruHit_sp_aligned_16`, `lruEvict_sp_aligned_16`, `lruHit_preserves_fp_lr`, `lruEvict_preserves_fp_lr`, `lruHit_instr_preserved`, and `lruEvict_instr_preserved`.
- `Arm64/LockMgr.lean`: Formally modeled & AArch64-compiled reader-writer (shared/exclusive) lock state machine (`--lock shared` -> `2`, `--lock conflict` -> `1`) proving `lockRef_mutual_exclusion`, `lockRef_shared_compatible`, `lockRef_writer_blocks_shared`, `lockShared_no_x18`, `lockConflict_no_x18`, `lockShared_sp_aligned_16`, `lockConflict_sp_aligned_16`, `lockShared_preserves_fp_lr`, `lockConflict_preserves_fp_lr`, `lockShared_instr_preserved`, and `lockConflict_instr_preserved`.
- `Arm64/GroupCommit.lean`: Formally modeled & AArch64-compiled group-commit WAL LSN batcher (`--group-commit batch` -> `5`, `--group-commit empty` -> `1`) proving `gcRef_committed_le_next`, `gcRef_flush_monotone`, `gcRef_flush_clears`, `gcBatch_no_x18`, `gcEmpty_no_x18`, `gcBatch_sp_aligned_16`, `gcEmpty_sp_aligned_16`, `gcBatch_preserves_fp_lr`, `gcEmpty_preserves_fp_lr`, `gcBatch_instr_preserved`, and `gcEmpty_instr_preserved`.
- `Arm64/Checkpoint.lean`: Formally modeled & AArch64-compiled checkpoint & WAL truncation safety verifier (`--checkpoint advance` -> `5`, `--checkpoint truncate` -> `3`) proving `cpRef_monotone`, `cpRef_le_committed`, `cpRef_truncate_retains_gt`, `cpAdvance_no_x18`, `cpTruncate_no_x18`, `cpAdvance_sp_aligned_16`, `cpTruncate_sp_aligned_16`, `cpAdvance_preserves_fp_lr`, `cpTruncate_preserves_fp_lr`, `cpAdvance_instr_preserved`, and `cpTruncate_instr_preserved`.
- `Arm64/IpcCap.lean`: Formally modeled & AArch64-compiled capability-checked microkernel IPC channel (`--ipc allow` -> `42`, `--ipc deny` -> `0`) proving `ipcRef_cap_required`, `ipcRef_fifo_exact`, `ipcRef_bounded`, `ipcAllow_no_x18`, `ipcDeny_no_x18`, `ipcAllow_sp_aligned_16`, `ipcDeny_sp_aligned_16`, `ipcAllow_preserves_fp_lr`, `ipcDeny_preserves_fp_lr`, `ipcAllow_instr_preserved`, and `ipcDeny_instr_preserved`.
- `Arm64/PageTable.lean`: Formally modeled & AArch64-compiled W^X virtual-to-physical page table mapper (`--pagetable map` -> `12`, `--pagetable wx` -> `0`) proving `ptRef_wx_xor`, `ptRef_translate_after_map`, `ptRef_unmap_clears`, `ptMap_no_x18`, `ptWx_no_x18`, `ptMap_sp_aligned_16`, `ptWx_sp_aligned_16`, `ptMap_preserves_fp_lr`, `ptWx_preserves_fp_lr`, `ptMap_instr_preserved`, and `ptWx_instr_preserved`.
- `Arm64/RateLimit.lean`: Formally modeled & AArch64-compiled token-bucket rate limiter (`--ratelimit allow` -> `7`, `--ratelimit clamp` -> `10`) proving `tbRef_le_cap`, `tbRef_refill_monotone`, `tbRef_insufficient_rejects`, `tbAllow_no_x18`, `tbClamp_no_x18`, `tbAllow_sp_aligned_16`, `tbClamp_sp_aligned_16`, `tbAllow_preserves_fp_lr`, `tbClamp_preserves_fp_lr`, `tbAllow_instr_preserved`, and `tbClamp_instr_preserved`.
- `Arm64/Quorum.lean`: Formally modeled & AArch64-compiled distributed quorum intersection (`N=5, R=3, W=3`) & latest-version read (`--quorum latest` -> `7`, `--quorum overlap` -> `1`) proving `quorumRef_intersect`, `quorumRef_latest_wins`, `quorumRef_mono`, `quorumLatest_no_x18`, `quorumOverlap_no_x18`, `quorumLatest_sp_aligned_16`, `quorumOverlap_sp_aligned_16`, `quorumLatest_preserves_fp_lr`, `quorumOverlap_preserves_fp_lr`, `quorumLatest_instr_preserved`, and `quorumOverlap_instr_preserved`.
- `Arm64/MultiFunc.lean`: Multi-function Mach-O `MH_OBJECT` (`--multi-func`) exporting both `_main` (`0x00`) and `_helper` (`0x18`, `helper(x) = x * 3 + 7`), linked via `ARM64_RELOC_BRANCH26` (`bl _helper(12) = 43`), with 10 machine-checked invariants including `helper_exec_correct` and `helper_12_eq_43`.
- `Arm64/Bitwise.lean`: Verified bitwise/shift/`udiv` Mach-O module (`bitmix` = `26`, `udivzero` = `0`, and full 9-byte CRC-32C `"123456789"` = `0xe3069283` returning low byte `0x83 = 131`) with `no_x18`, `preserves_fp_lr`, `sp_untouched`, `instr_preserved`, `bitMixRef_42`, `crc32cRef_123456789`, `udivZero_exec_correct`, and `bitMix_exec_correct`.
- `Arm64/Imp.lean`: Structured imperative mini-language (`skip`, `assign`, `seq`, `ite`, `loop`, 8 mutable 64-bit locals mapped to `x2..x9`) compiled to AArch64 (`cmp`/`b.cond`/`b`) and Mach-O `.o`, with verified Darwin ABI invariants (`compileProg_no_x18`, `compileProg_preserves_fp_lr`, `compileProg_sp_align16`, `sp_aligned_run`) and concrete verified loop programs (`sum10`, `sum20`, `fib10`, `fib12`, `max`, `countdown`).
- `Arm64/ImpCorrect.lean`: End-to-end semantic soundness proof for straight-line + `if`/`else` `Arm64.Imp` programs over encoded 32-bit AArch64 machine code bytes in `Arm64.run` (`compileAExpr_correct`, `compileBExpr_correct`, `compileStmt_correct`, `compileProg_correct`, and `maxProg_17_42_exec_correct` — zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).
- `Arm64/ImpLoopCorrect.lean`: Fuel-bounded `while` loop semantic soundness proof for `Arm64.Imp` compilation over encoded 32-bit AArch64 machine code bytes in `Arm64.run` (`signExtend_neg_26`, `pc_back_step`, `whileLoop_correct`, `compileProg_loop_correct`, `sumProg_10_exec_correct`, and `countdownProg_5_exec_correct` — zero `sorry`, standard axioms only).
- `Arm64/ImpFibCorrect.lean`: End-to-end semantic soundness proof for `Imp.fibProg 10` executed over encoded 32-bit AArch64 machine code bytes in `Arm64.run` (`fibProg_10_exec_correct` — reuses `ImpLoopCorrect.compileProg_loop_correct` via `List.append_assoc`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`).
- `Arm64/BSearchCorrect.lean`: Compact symbolic AArch64 execution soundness module for `Arm64.BSearch.bsearchInstrs` (`bsearchRef_27_eq`, `bsearchRef_99_eq`, `bsearchInstrs_length`, `bsearch_99_loop_miss_exec` — standard axioms only, 0 errors/warnings).
- `Arm64/Demo.lean`: Arithmetic `Expr` (`const`, `add`, `sub`, `mul`, `neg`), reference evaluator `Expr.eval`, stack compiler `compile`, and end-to-end correctness theorem `compile_correct` over encoded 32-bit machine code bytes in memory.
- `Arm64/BareMetal.lean`: Bare-metal QEMU `virt` PL011 UART (`0x0900_0000`) + PSCI `SYSTEM_OFF` (`0x8400_0008`, `hvc #0`) images encoded with `Arm64.encode`: greeting (`helloUartFlatBin`) and live ARM64 Fibonacci computation (`fibUartFlatBin` computing `fib(10)=55\n` with `fibUartInstrs_decode_encode`).
- `Arm64/BareKernel.lean`: Verified bare-metal QEMU `virt` mini-kernel (`--bare-kernel`) that initializes `sp = 0x4100_0000`, runs in-kernel binary search (`27 -> 3`) and CRC-32C (`"123456789" -> 0x83`), prints `"Rattle ARM64 BareKernel\nbsearch=3 crc32c=0x83 OK\n"` over PL011 UART0, and powers off via PSCI (`kernel_decode_encode`, `kernel_no_x18`, `kernel_sp_aligned_16`, `kernel_preserves_fp_lr`, `kernel_sp_balanced_after_init`).
- `Main.lean`: `arm64-compile` CLI supporting static ELF64 emission, `--macho [--output <file.o>]`, `--imp <name> [--output <file.o>]`, `--darwin-hello [--output <file.o>]`, `--bitwise <name> [--output <file.o>]`, `--multi-func [--output <file.o>]`, `--bsearch <target> [--output <file.o>]`, `--run-model`, `--batch-fuzz <dir>`, `--batch-macho <dir>`, `--bare-metal`, and `--bare-metal-fib`.
- `scripts/run_all_checks.sh`: Single-command end-to-end verification runner executing the Lean proof-shortcut check, `lake build`, `test_macos_native.sh` (55/55), all 3 QEMU bare-metal boot scripts (`boot_qemu.sh`, `boot_qemu_fib.sh`, `boot_qemu_kernel.sh`), and `diff_fuzz_macos.py` (400/400).
- `scripts/test_macos_native.sh`: Builds `arm64-compile`, emits 20 expression Mach-O `.o` objects, 6 `Imp` control-flow/loop Mach-O `.o` objects, `--darwin-hello`, 3 `--bitwise` (`bitmix`, `udivzero`, `crc32c`), `--multi-func` (`_main` -> `bl _helper(12) = 43`), 4 `--bsearch` (`5->0`, `27->3`, `75->7`, `99->255`), 2 `--data-demo` (`basic->42`, `loop->45`), 2 `--ringbuf` (`fifo->30`, `wrap->9`), 2 `--lru` (`hit->10`, `evict->20`), 2 `--lock` (`shared->2`, `conflict->1`), 2 `--group-commit` (`batch->5`, `empty->1`), 2 `--checkpoint` (`advance->5`, `truncate->3`), 2 `--ipc` (`allow->42`, `deny->0`), 2 `--pagetable` (`map->12`, `wx->0`), 2 `--ratelimit` (`allow->7`, `clamp->10`), and 2 `--quorum` (`latest->7`, `overlap->1`), links each natively on macOS with `/usr/bin/ld` against `libSystem`, checks `file`/`otool -hv`/`otool -r`/`nm`, and runs each binary directly on Apple Silicon macOS (55/55 pass).
- `scripts/diff_fuzz_macos.py`: 400-case native macOS Apple Silicon differential fuzzer (190 nested `Expr` cases up to depth 6 with 64-bit wrapping edge cases + 80 randomized `Imp` loop/branch cases + 80 randomized `and`/`orr`/`eor`/`lsl`/`lsr`/`udiv` bitwise cases + 50 `BSearch` hit/miss queries), zero Docker/VM.
- `scripts/diff_fuzz.py`: 100-case deterministic differential fuzzer checking 64-bit `Expr.eval == Arm64.run X0` and `mod 256` exit codes against real Apple Silicon `linux/arm64` hardware in a single batched Docker run.
- `scripts/boot_qemu.sh`: Emits the bare-metal UART greeting image and boots it on `qemu-system-aarch64 -M virt -cpu cortex-a57 -nographic` with a 10s timeout.
- `scripts/boot_qemu_fib.sh`: Emits the bare-metal `fib(10)=55` image, boots it on `qemu-system-aarch64 -M virt -cpu cortex-a57 -nographic` with a 10s timeout, and asserts `"fib(10)=55"` on PL011 UART0.
- `scripts/boot_qemu_kernel.sh`: Emits the bare-metal `--bare-kernel` image, boots it on `qemu-system-aarch64 -M virt -cpu cortex-a57 -nographic` with a 10s timeout, and asserts `"Rattle ARM64 BareKernel"` and `"bsearch=3 crc32c=0x83 OK"` on PL011 UART0.

## Key Theorems & Axioms

Both `Arm64.decode_encode` and `Arm64.Demo.compile_correct` are proved with zero `sorry` and only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`):

- `Arm64.decode_encode (i : Instr) : decode (encode i) = some i`
- `Arm64.Demo.compile_correct (e : Expr) (baseMem : UInt64 → UInt8) (hfits : e.fits) : let s' := run (compileSteps e) (initialState e baseMem); s'.halted = true ∧ s'.exitCode = (e.eval).toUInt8`
- `Arm64.MachO.buildMachO64_size`, `buildMachO64_magic`, `buildMachO64_cputype`, `buildMachO64_filetype`, `buildMachO64_instr_preserved`, `machoTextDataHeaderBytes_length`, `buildMachO64WithDataBytes_instr_preserved`
- `Arm64.DataSection.dataDemo_no_x18`, `dataLoop_no_x18`, `dataDemo_sp_aligned_16`, `dataLoop_sp_aligned_16`, `dataDemo_sp_balanced`, `dataLoop_sp_balanced`, `dataDemo_preserves_fp_lr`, `dataLoop_preserves_fp_lr`, `dataDemo_relocs_valid`, `dataDemo_macho_magic`, `dataLoop_macho_magic`, `dataDemo_instr_preserved`, `dataLoop_instr_preserved`, `initCounterBytes_length`
- `Arm64.MachO.compileDarwin_no_x18` and `Arm64.MachO.compileDarwin_preserves_fp_lr`
- `Arm64.Imp.sp_aligned_run`, `compileProg_no_x18`, `compileProg_preserves_fp_lr`, `compileProg_sp_align16`, `impMachO_instr_preserved`, `fibProg_10_eval`
- `Arm64.ImpCorrect.compileAExpr_correct`, `compileBExpr_correct`, `compileStmt_correct`, `compileProg_correct`, `maxProg_17_42_exec_correct`
- `Arm64.ImpLoopCorrect.signExtend_neg_26`, `pc_back_step`, `whileLoop_correct`, `compileProg_loop_correct`, `sumProg_10_exec_correct`, `countdownProg_5_exec_correct`
- `Arm64.ImpFibCorrect.fibProg_10_exec_correct`
- `Arm64.BSearchCorrect.bsearchRef_27_eq`, `bsearchRef_99_eq`, `bsearchInstrs_length`, `bsearch_99_loop_miss_exec`
- `Arm64.DarwinAbi.helloCaller_no_x18`, `helloCaller_sp_aligned_16`, `helloCaller_sp_balanced`, `helloCaller_verified_roundtrip`, `helloCaller_relocs_valid`, `helloCaller_preserves_fp_lr_paired`, `helloCaller_macho_magic`, `helloCaller_instr_preserved`, `helloCaller_cstr_null_terminated`
- `Arm64.BareMetal.fibUartInstrs_decode_encode`
- `Arm64.BareKernel.kernel_decode_encode`, `kernel_no_x18`, `kernel_sp_aligned_16`, `kernel_preserves_fp_lr`, `kernel_sp_balanced_after_init`
- `Arm64.Bitwise.bitMix_no_x18`, `udivZero_no_x18`, `crc32c_no_x18`, `bitMix_preserves_fp_lr`, `crc32c_preserves_fp_lr`, `crc32c_sp_untouched`, `crc32c_instr_preserved`, `bitMixRef_42`, `crc32cRef_123456789`, `udivZero_exec_correct`, `bitMix_exec_correct`
- `Arm64.MultiFunc.multiFunc_no_x18`, `multiFunc_sp_aligned_16`, `multiFunc_sp_balanced`, `multiFunc_preserves_fp_lr_paired`, `multiFunc_helper_preserves_fp_lr`, `multiFunc_relocs_valid`, `multiFunc_macho_magic`, `multiFunc_instr_preserved`, `helper_exec_correct`, `helper_12_eq_43`
- `Arm64.BSearch.bsearch_no_x18`, `bsearch_sp_aligned_16`, `bsearch_preserves_fp_lr`, `bsearch_instr_preserved`, `bsearchRef_sorted_hit`, `bsearchRef_miss`
- `Arm64.RingBuf.rbRef_bounds`, `rbRef_wrap_exact`, `rbRef_fifo_exact`, `rbFifo_no_x18`, `rbWrap_no_x18`, `rbFifo_sp_aligned_16`, `rbWrap_sp_aligned_16`, `rbFifo_preserves_fp_lr`, `rbWrap_preserves_fp_lr`, `rbFifo_instr_preserved`, `rbWrap_instr_preserved`
- `Arm64.LruCache.lruRef_capacity_bounded`, `lruRef_mru_head`, `lruRef_evicts_tail`, `lruHit_no_x18`, `lruEvict_no_x18`, `lruHit_sp_aligned_16`, `lruEvict_sp_aligned_16`, `lruHit_preserves_fp_lr`, `lruEvict_preserves_fp_lr`, `lruHit_instr_preserved`, `lruEvict_instr_preserved`
- `Arm64.LockMgr.lockRef_mutual_exclusion`, `lockRef_shared_compatible`, `lockRef_writer_blocks_shared`, `lockShared_no_x18`, `lockConflict_no_x18`, `lockShared_sp_aligned_16`, `lockConflict_sp_aligned_16`, `lockShared_preserves_fp_lr`, `lockConflict_preserves_fp_lr`, `lockShared_instr_preserved`, `lockConflict_instr_preserved`
- `Arm64.GroupCommit.gcRef_committed_le_next`, `gcRef_flush_monotone`, `gcRef_flush_clears`, `gcBatch_no_x18`, `gcEmpty_no_x18`, `gcBatch_sp_aligned_16`, `gcEmpty_sp_aligned_16`, `gcBatch_preserves_fp_lr`, `gcEmpty_preserves_fp_lr`, `gcBatch_instr_preserved`, `gcEmpty_instr_preserved`
- `Arm64.Checkpoint.cpRef_monotone`, `cpRef_le_committed`, `cpRef_truncate_retains_gt`, `cpAdvance_no_x18`, `cpTruncate_no_x18`, `cpAdvance_sp_aligned_16`, `cpTruncate_sp_aligned_16`, `cpAdvance_preserves_fp_lr`, `cpTruncate_preserves_fp_lr`, `cpAdvance_instr_preserved`, `cpTruncate_instr_preserved`
- `Arm64.IpcCap.ipcRef_cap_required`, `ipcRef_fifo_exact`, `ipcRef_bounded`, `ipcAllow_no_x18`, `ipcDeny_no_x18`, `ipcAllow_sp_aligned_16`, `ipcDeny_sp_aligned_16`, `ipcAllow_preserves_fp_lr`, `ipcDeny_preserves_fp_lr`, `ipcAllow_instr_preserved`, `ipcDeny_instr_preserved`
- `Arm64.PageTable.ptRef_wx_xor`, `ptRef_translate_after_map`, `ptRef_unmap_clears`, `ptMap_no_x18`, `ptWx_no_x18`, `ptMap_sp_aligned_16`, `ptWx_sp_aligned_16`, `ptMap_preserves_fp_lr`, `ptWx_preserves_fp_lr`, `ptMap_instr_preserved`, `ptWx_instr_preserved`
- `Arm64.RateLimit.tbRef_le_cap`, `tbRef_refill_monotone`, `tbRef_insufficient_rejects`, `tbAllow_no_x18`, `tbClamp_no_x18`, `tbAllow_sp_aligned_16`, `tbClamp_sp_aligned_16`, `tbAllow_preserves_fp_lr`, `tbClamp_preserves_fp_lr`, `tbAllow_instr_preserved`, `tbClamp_instr_preserved`
- `Arm64.Quorum.quorumRef_intersect`, `quorumRef_latest_wins`, `quorumRef_mono`, `quorumLatest_no_x18`, `quorumOverlap_no_x18`, `quorumLatest_sp_aligned_16`, `quorumOverlap_sp_aligned_16`, `quorumLatest_preserves_fp_lr`, `quorumOverlap_preserves_fp_lr`, `quorumLatest_instr_preserved`, `quorumOverlap_instr_preserved`

## Build & Verify

Run everything with one command (proof-shortcut check, `lake build`, `47/47` native Mach-O tests, all 3 QEMU boot tests, and `400/400` native differential fuzz):

```sh
cd arm64-model
./scripts/run_all_checks.sh
```

Or run individual checks:

```sh
cd arm64-model
lake build
```

Run the 20-case native macOS Apple Silicon Mach-O test suite:

```sh
./scripts/test_macos_native.sh
```

Run the 400-case native macOS Apple Silicon differential fuzzer (zero Docker, zero VM):

```sh
python3 scripts/diff_fuzz_macos.py
```

Boot the bare-metal PL011 UART `fib(10)=55` image on QEMU `virt`:

```sh
./scripts/boot_qemu_fib.sh
```

Run the 100-case hardware differential fuzzer:

```sh
python3 scripts/diff_fuzz.py
```

Boot the bare-metal PL011 UART image on QEMU `virt`:

```sh
./scripts/boot_qemu.sh
```

Note: QEMU 11.1.2 `aarch64` treats `-bios none` on `-M virt` as a literal firmware filename (`Could not find ROM image 'none'`), so `boot_qemu.sh` passes `-kernel <image>` directly without `-bios none`.
