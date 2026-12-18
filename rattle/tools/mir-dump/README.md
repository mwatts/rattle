# mir-dump

Standalone `.rtb` / `.rtm` MIR reader and dumper (milestone #1).

`mir_dump` decodes Rattle's binary `encoding::to_bytes` MIR files outside the compiler driver and prints a human-readable dump of crate items, declarations, function signatures, locals, and structured MIR statements.

## Supported Formats

| Extension | Header kind | Decoded payload | Emitted by |
|---|---|---|---|
| `.rtb` | `rattle <hash> bodies\n` (optional trailing `mir_library::Directory`) | `mir_library::Bodies` | `rattle bodies` |
| `.rtm` | `rattle <hash> mir\n` | `(codegen::Unit, mir_library::Foreign)` | `rattle mir` |
| `.rtm` | None (raw `encoding::to_bytes`) | `MirFile = ((CompilationConfig, ItemId), (IdVec<(), Unit>, Rope))` | `compiler/cli/src/mir_file.rt` |

### Header layout

Files with a `rattle ` header begin with:
1. `file_header::Header` (`rattle <compiler_hash> <kind>\n`)
2. `file_header::push_versions` (`u64` LE byte length + `Versions` bytes)
3. `encoding::to_bytes(&CompilationConfig)` (stripped via `codegen::split_limits`)
4. Payload (`Bodies` or `(Unit, Foreign)`). For `.rtb` exports with a trailing `Directory` + `FOOTER_BYTES`, `mir_library::without_directory` returns the byte length before the directory.

## Building & Running

Once `rattle/build/rattle` is built:

### With `rattle build` (fast incremental iteration, no compiler rebuild)

```bash
cd rattle
./build/rattle build --unproved --incremental tools/mir-dump
```

### With Bazel

```bash
cd rattle
bazel build //tools/mir-dump:mir_dump
bazel run //tools/mir-dump:mir_dump -- /path/to/crate.rtb
```

## API Notes

- Rattle MIR (`compiler/mir/src/body.rt`) is a **structured** statement tree (`Statement::Cond`, `Statement::Switch`, `Statement::Block`, `Statement::Loop`, `Statement::WithStorage`, `Statement::WithWitness`, `Statement::Exit`, `Statement::Return`, etc.), rather than flat basic blocks with terminators.
- `List<'a, T>` and `Body<'a>` implement `Iterator`; `list.copy()` / `body.clone()` clone the lightweight cursor without copying underlying packed bytes.
- `CompilationConfig` and `mir_library::Hint` do not derive `Debug`; their public accessors (`max_type_depth()`, `is_inline`, `is_cold`, `is_always()`, `is_never()`) are used instead.
