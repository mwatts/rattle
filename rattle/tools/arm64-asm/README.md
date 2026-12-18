# `arm64-asm`

Standalone AArch64 32-bit instruction encoder and direct static ELF64 (`EM_AARCH64 = 183`) emitter (prototype for Milestones `#3` and `#5`).

Reads a compiled crate's `.rtb` (`mir_library::Bodies`) file and emits a statically linked AArch64 Linux ELF64 executable directly, with zero dependency on external `as` or `ld`. Also supports `--self-test` to emit raw 32-bit little-endian encodings of every supported instruction for differential disassembly testing.

## Building

```sh
bazel build //tools/arm64-asm:arm64_asm
```

## Layout

- [`BUILD.bazel`](BUILD.bazel): `rattle_binary` target (`proved = False`).
- [`src/encode.rt`](src/encode.rt): 32-bit little-endian AArch64 instruction encoder (`Reg`, `Cond`, data processing imm/reg, `LDR`/`STR`/`LDRH`/`STRH`/`LDRB`/`STRB`, `STP`/`LDP`, branches/calls, `ADR`/`ADRP` + `ADD :lo12:`, `SVC`) and `Assembler` label/PC-relative fixup pass.
- [`src/elf64.rt`](src/elf64.rt): Direct static ELF64 executable writer (`ET_EXEC`, `EM_AARCH64 = 183`, 64-byte `Elf64_Ehdr` + 56-byte `PT_LOAD` program headers, `PF_R | PF_X` for headers + `.text`, `PF_R` for page-aligned `.rodata`).
- [`src/main.rt`](src/main.rt): CLI and stack-frame-based MIR-to-AArch64 lowering (`_start`, `STP`/`LDP` frame prologues/epilogues, AAPCS64 `BL`/`RET` calls, loops/branches, static `[u8; N]` `.rodata` slices, `std::os::linux::write`, `std::os::linux::exit_group`).
- [`examples/arith.rt`](examples/arith.rt): Multi-function arithmetic + `while` loop test program computing exit code `42`.

## Verification

### 1. Differential ISA Disassembly Test

```sh
arm64_asm --self-test --output /tmp/track-a2/selftest.bin
docker run --rm --platform linux/arm64 -v /tmp/track-a2:/work rattle-arm64-as:latest \
  objdump -D -b binary -m aarch64 /work/selftest.bin
```

Every instruction in `selftest.bin` (61 instructions / 244 bytes) decodes cleanly with zero `.inst` or `undefined` entries.

### 2. Direct Static ELF64 Execution (No `as` / `ld`)

Emit `.rtb` via `rattle bodies` for `rattle/tools/arm64-hello/examples/hello.rt` (`hello.rtb`) and `rattle/tools/arm64-asm/examples/arith.rt` (`arith.rtb`), then lower directly to ELF64 executables:

```sh
arm64_asm hello.rtb --output /tmp/track-a2/hello.elf
arm64_asm arith.rtb --output /tmp/track-a2/arith.elf

docker run --rm --platform linux/arm64 -v /tmp/track-a2:/work rattle-arm64-as:latest sh -c '
  file /work/hello.elf /work/arith.elf &&
  /work/hello.elf &&
  /work/arith.elf; echo "arith_exit=$?"
'
```

Expected results:
- `hello.elf`: `ELF 64-bit LSB executable, ARM aarch64, version 1 (SYSV), statically linked, no section header` — prints `Hello, world!`, exits `0`.
- `arith.elf`: `ELF 64-bit LSB executable, ARM aarch64, version 1 (SYSV), statically linked, no section header` — exits `42`.
