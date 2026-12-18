# Verified AArch64 Stack Compiler (`arm64-model`)

A standalone Lean 4 prototype formalizing user-mode 64-bit AArch64 instruction encoding/decoding, byte-addressed operational semantics (including Linux `svc #0` syscalls), direct static `EM_AARCH64 = 183` ELF64 emission, a zero-`sorry` verified stack-machine expression compiler, a 100-case hardware differential fuzzer, and a bare-metal QEMU PL011 UART boot demo.

## Layout

- `Arm64/Isa.lean`: 32-bit AArch64 `Instr` AST (`movz`, `movk`, `addImm`, `subImm`, `addReg`, `subReg`, `mul`, `andReg`, `orrReg`, `eorReg`, `cmpReg`, `ldr64`, `str64`, `str32`, `b`, `bCond`, `svc`, `hvc`, `ret`), `encode : Instr → UInt32`, `decode : UInt32 → Option Instr`, and proved round-trip theorem `decode_encode`.
- `Arm64/Semantics.lean`: User-mode AArch64 state (`regs : Fin 31 → UInt64` with `xzr` semantics, `sp`, `pc`, `NZCV`, byte-addressed `mem : UInt64 → UInt8`, `halted`, `exitCode`, `stdout`), little-endian 32-bit instruction fetch/decode `step`, fuel-bounded `run`, Linux `svc #0` (`x8 = 64` `SYS_write`, `x8 = 94` `SYS_exit_group`), `hvc #0` PSCI shutdown, and memory/instruction-loading lemmas.
- `Arm64/Elf64.lean`: Direct static `EM_AARCH64` (`183`) ELF64 executable writer (`Elf64_Ehdr` + `PT_LOAD` segment at `0x400000`, entry at `0x400080`).
- `Arm64/Demo.lean`: Arithmetic `Expr` (`const`, `add`, `sub`, `mul`, `neg`), reference evaluator `Expr.eval`, stack compiler `compile`, and end-to-end correctness theorem `compile_correct` over encoded 32-bit machine code bytes in memory.
- `Arm64/BareMetal.lean`: Bare-metal QEMU `virt` PL011 UART (`0x0900_0000`) + PSCI `SYSTEM_OFF` (`0x8400_0008`, `hvc #0`) image encoded with `Arm64.encode`.
- `Main.lean`: `arm64-compile` CLI supporting static ELF64 emission, `--run-model`, `--batch-fuzz <dir>`, and `--bare-metal`.
- `scripts/diff_fuzz.py`: 100-case deterministic differential fuzzer checking 64-bit `Expr.eval == Arm64.run X0` and `mod 256` exit codes against real Apple Silicon `linux/arm64` hardware in a single batched Docker run.
- `scripts/boot_qemu.sh`: Emits the bare-metal UART image and boots it on `qemu-system-aarch64 -M virt -cpu cortex-a57 -nographic` with a 10s timeout.

## Key Theorems & Axioms

Both `Arm64.decode_encode` and `Arm64.Demo.compile_correct` are proved with zero `sorry` and only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`):

- `Arm64.decode_encode (i : Instr) : decode (encode i) = some i`
- `Arm64.Demo.compile_correct (e : Expr) (baseMem : UInt64 → UInt8) (hfits : e.fits) : let s' := run (compileSteps e) (initialState e baseMem); s'.halted = true ∧ s'.exitCode = (e.eval).toUInt8`

## Build & Verify

```sh
cd arm64-model
lake build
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
