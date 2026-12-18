# `arm64-hello`

Minimal AArch64 Linux Hello World emitter for Rattle (Milestone #2).

Reads a compiled crate's `.rtb` (`mir_library::Bodies`) file, extracts static `[u8; N]` byte-array literals into `.section .rodata`, locates `main`, and lowers a minimal MIR subset to AArch64 GNU assembly (`.s`) using Linux `svc #0` syscalls and a freestanding `_start` entry point.

## Building

```sh
bazel build //tools/arm64-hello:arm64_hello
```

## Usage

1. Emit `.rtb` MIR for [`examples/hello.rt`](examples/hello.rt) (passing the prebuilt standard library `.rti` and `.rtc` interfaces):

   ```sh
   rattle bodies \
     --crate-name hello \
     --output hello.rtb \
     --interface path/to/core.rti \
     --interface path/to/os.rti \
     --interface path/to/access.rti \
     --interface path/to/heap.rti \
     --interface path/to/global.rti \
     --interface path/to/alloc.rti \
     --interface path/to/std.rti \
     --codegen-interface path/to/core.rtc \
     --codegen-interface path/to/os.rtc \
     --codegen-interface path/to/access.rtc \
     --codegen-interface path/to/heap.rtc \
     --codegen-interface path/to/global.rtc \
     --codegen-interface path/to/alloc.rtc \
     --codegen-interface path/to/std.rtc \
     rattle/tools/arm64-hello/examples/hello.rt
   ```

2. Lower `hello.rtb` to AArch64 GNU assembly:

   ```sh
   arm64_hello hello.rtb --output hello.s
   ```

   Omit `--output` (or pass `--output -`) to write assembly to stdout.

3. Assemble, statically link, and run on AArch64 Linux (or in a `linux/arm64` container):

   ```sh
   as hello.s -o hello.o
   ld -static hello.o -o hello_arm64
   ./hello_arm64
   ```

## How It Works

### `.rtb` Decoding
- Reuses the header and trailing-directory stripping sequence (`file_header::Header::split`, `mir_library::without_directory`, `file_header::split_versions`, `codegen::split_limits`) followed by `encoding::from_bytes::<Bodies>`.

### `.rodata` Extraction
- Scans `Bodies::declarations()` for `Declaration::Static` items whose type resolves to `Term::FixedArray(Ty::Int(IntTy::U8), N)`.
- Extracts bytes from `Constant::Aggregate` (supporting both raw byte slices via `Constants::as_bytes()` and element-wise `u8` scalars) and `Constant::Repeat`.
- Emits each literal under `.section .rodata` as `.Lrodata_<i>` with `.byte` directives.

### Minimal MIR Subset & AArch64 Lowering
- Locates the crate's top-level `main` function in `Bodies::functions()` and emits `_start` in `.text`.
- Tracks locals symbolically across:
  - `Statement::Block`
  - `Statement::Assign` with `Operand`, `StaticPointer`, `AddressOf` (empty projections), `ConstValue` (`Term::Const`), `Construct` (2-field `&[u8]` fat slice `(ptr, len)`), and integer/pointer casts
  - `Statement::Call` to `ItemId`-matched runtime/OS functions:
    - `std::rt::enter_main` (no-op) and `std::rt::leave_main` (propagates return status)
    - `std::os::linux::write` -> `x0` (fd), `adrp`+`add :lo12:` into `x1` (buffer), `x2` (length), `mov x8, #64`, `svc #0`
    - `std::os::linux::exit_group` -> `w0` (u8 status), `mov x8, #94`, `svc #0`
  - `Statement::Return` -> lowers exit status into `w0`, `mov x8, #94`, `svc #0`

## Architecture Notes for Milestone #3 (`arm64/` & `arm64_baseline/`)

This prototype validates the end-to-end MIR-to-AArch64 pipeline and surfaces concrete requirements for the full single-pass baseline backend (#3):

1. **Slice representation in MIR**: `&[u8]` literals lower through `StaticPointer` -> two `AddressOf` wrappers -> `ConstValue` length -> `Construct(slice_ty, 0, [ptr, len])`. The baseline codegen needs general handling for `Place` projections, `AddressOf`, and multi-word `Construct` aggregates on the stack/in registers.
2. **Compiler-inserted `main` hooks**: `fn main() -> u8` automatically wraps the body in `std::rt::enter_main(())` and `std::rt::leave_main(status)`. Supporting `std` runtime startup (#4) will allow normal calls instead of special-casing these `ItemId`s.
3. **Instruction encoding & ELF emission**: Replacing external GNU `as` + `ld -static` requires an in-process AArch64 encoder (`arm64/`) emitting machine words directly (`ADRP` + `ADD` page/lo12 relocations, `MOVZ`/`MOVK`, `SVC #0`) and ELF64 `EM_AARCH64 = 183` object/executable support (#5).
