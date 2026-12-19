# `arm64-darwin`

Standalone AArch64 Darwin Mach-O 64-bit (`MH_OBJECT`) compiler backend for Apple Silicon macOS.

Reads a compiled Rattle crate's `.rtb` (`mir_library::Bodies`) file and emits a relocatable ARM64 Mach-O object file (`MH_OBJECT`) that links natively on macOS using `/usr/bin/ld` against `libSystem.B.dylib`.

## Layout

- [`BUILD.bazel`](BUILD.bazel): `rattle_binary` target (`name = "arm64_darwin"`, `proved = False`).
- [`src/encode.rt`](src/encode.rt): 32-bit little-endian AArch64 encoder (strictly omits Darwin-reserved `x18`, preserves `x29`/`x30`, keeps `sp` 16-byte aligned, emits relocation placeholders for `BRANCH26`, `PAGE21`, and `PAGEOFF12`).
- [`src/macho.rt`](src/macho.rt): Pure-Rattle Mach-O 64-bit `MH_OBJECT` writer (`mach_header_64`, `LC_SEGMENT_64` with `__TEXT,__text` and optional `__TEXT,__cstring`, `LC_BUILD_VERSION`, `LC_SYMTAB`, `relocation_info`).
- [`src/lower.rt`](src/lower.rt): `.rtb` MIR lowerer supporting integer constants, stack-frame locals, binary arithmetic (`add`/`sub`/`mul`/etc.), comparisons, conditional branches/loops, function calls, `return`, static byte-array string literals (`__TEXT,__cstring` + `PAGE21`/`PAGEOFF12`), and `_write`/`_exit` relocations (`BRANCH26`), plus `--demo-hello`.
- [`src/main.rt`](src/main.rt): CLI driver.
- [`examples/`](examples/): End-to-end sample programs (`hello_darwin.rt`, `arith_darwin.rt`, `fib_darwin.rt`).
- [`scripts/test_darwin.sh`](scripts/test_darwin.sh): Native macOS link, inspect (`file`/`otool`/`nm`), and execute harness (accepts optional `REMOTE_HOST` env var).

## Building

```sh
bazel build //tools/arm64-darwin:arm64_darwin
```

## Usage

```sh
# Built-in hello demo using _write + __TEXT,__cstring relocations
arm64_darwin --demo-hello --output /tmp/arm64-darwin-out/demo_hello.o

# Compile a real Rattle .rtb file to ARM64 Mach-O object
arm64_darwin input.rtb --output /tmp/arm64-darwin-out/input.o
```

## Verification on Apple Silicon macOS

```sh
chmod +x scripts/test_darwin.sh
REMOTE_HOST=<linux-build-host> ./scripts/test_darwin.sh
```

Or, if `.o` files are already present in `/tmp/arm64-darwin-out/`:

```sh
./scripts/test_darwin.sh
```

Expected results:
- `hello_darwin`: prints `Hello from Rattle on Apple Silicon!` via `_write` relocation, exits `0`.
- `arith_darwin`: computes `6 * 8 - 10 + 4 = 42` from `.rtb` MIR, exits `42`.
- `fib_darwin`: computes `fib(10) = 55` with a Rattle `while` loop from `.rtb` MIR, exits `55`.
