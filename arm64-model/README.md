# Verified AArch64 Stack Compiler (`arm64-model`)

A standalone Lean 4 prototype formalizing user-mode 64-bit AArch64 instruction encoding/decoding, byte-addressed operational semantics (including Linux `svc #0` syscalls), direct static `EM_AARCH64 = 183` ELF64 emission, native macOS ARM64 Mach-O 64-bit `MH_OBJECT` emission, a zero-`sorry` verified stack-machine expression compiler, a 100-case hardware differential fuzzer, a 20-case native Apple Silicon Mach-O test suite, and a bare-metal QEMU PL011 UART boot demo.

## Layout

- `Arm64/Isa.lean`: 32-bit AArch64 `Instr` AST (`movz`, `movk`, `addImm`, `subImm`, `addReg`, `subReg`, `mul`, `andReg`, `orrReg`, `eorReg`, `cmpReg`, `ldr64`, `str64`, `str32`, `b`, `bCond`, `svc`, `hvc`, `ret`), `encode : Instr → UInt32`, `decode : UInt32 → Option Instr`, and proved round-trip theorem `decode_encode`.
- `Arm64/Semantics.lean`: User-mode AArch64 state (`regs : Fin 31 → UInt64` with `xzr` semantics, `sp`, `pc`, `NZCV`, byte-addressed `mem : UInt64 → UInt8`, `halted`, `exitCode`, `stdout`), little-endian 32-bit instruction fetch/decode `step`, fuel-bounded `run`, Linux `svc #0` (`x8 = 64` `SYS_write`, `x8 = 94` `SYS_exit_group`), `hvc #0` PSCI shutdown, and memory/instruction-loading lemmas.
- `Arm64/Elf64.lean`: Direct static `EM_AARCH64` (`183`) ELF64 executable writer (`Elf64_Ehdr` + `PT_LOAD` segment at `0x400000`, entry at `0x400080`).
- `Arm64/MachO.lean`: Pure Lean 4 64-bit ARM64 Mach-O relocatable object (`MH_OBJECT`) writer (`mach_header_64`, `LC_SEGMENT_64` with `__TEXT,__text`, `LC_BUILD_VERSION` for macOS 15.0, `LC_SYMTAB` exporting `_main`). Wraps `Arm64.Demo.compileExpr` with a Darwin AAPCS64 epilogue returning `e.eval` in `x0`/`w0` via `ret x30` while preserving `x29`/`x30`, 16-byte `sp` alignment, and leaving reserved `x18` untouched.
- `Arm64/Demo.lean`: Arithmetic `Expr` (`const`, `add`, `sub`, `mul`, `neg`), reference evaluator `Expr.eval`, stack compiler `compile`, and end-to-end correctness theorem `compile_correct` over encoded 32-bit machine code bytes in memory.
- `Arm64/BareMetal.lean`: Bare-metal QEMU `virt` PL011 UART (`0x0900_0000`) + PSCI `SYSTEM_OFF` (`0x8400_0008`, `hvc #0`) image encoded with `Arm64.encode`.
- `Main.lean`: `arm64-compile` CLI supporting static ELF64 emission, `--macho [--output <file.o>]`, `--run-model`, `--batch-fuzz <dir>`, and `--bare-metal`.
- `scripts/test_macos_native.sh`: Builds `arm64-compile`, emits 20 Mach-O `.o` objects covering wrapping 64-bit arithmetic and nested expressions, links each natively on macOS with `/usr/bin/ld` against `libSystem`, checks `file`/`otool -hv`/`nm`, and runs each binary directly on Apple Silicon macOS asserting 20/20 agreement with `Expr.eval` and `Arm64.run`.
- `scripts/diff_fuzz.py`: 100-case deterministic differential fuzzer checking 64-bit `Expr.eval == Arm64.run X0` and `mod 256` exit codes against real Apple Silicon `linux/arm64` hardware in a single batched Docker run.
- `scripts/boot_qemu.sh`: Emits the bare-metal UART image and boots it on `qemu-system-aarch64 -M virt -cpu cortex-a57 -nographic` with a 10s timeout.

## Key Theorems & Axioms

Both `Arm64.decode_encode` and `Arm64.Demo.compile_correct` are proved with zero `sorry` and only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`):

- `Arm64.decode_encode (i : Instr) : decode (encode i) = some i`
- `Arm64.Demo.compile_correct (e : Expr) (baseMem : UInt64 → UInt8) (hfits : e.fits) : let s' := run (compileSteps e) (initialState e baseMem); s'.halted = true ∧ s'.exitCode = (e.eval).toUInt8`
- `Arm64.MachO.buildMachO64_size`, `buildMachO64_magic`, `buildMachO64_cputype`, `buildMachO64_filetype`, `buildMachO64_instr_preserved`
- `Arm64.MachO.compileDarwin_no_x18` and `Arm64.MachO.compileDarwin_preserves_fp_lr`

## Build & Verify

```sh
cd arm64-model
lake build
```

Run the 20-case native macOS Apple Silicon Mach-O test suite:

```sh
./scripts/test_macos_native.sh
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
