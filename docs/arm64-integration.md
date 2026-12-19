# ARM64 integration

Use `integration/arm64` for development. The Mac hosts the compiler and can emit
`arm64-macos`, `aarch64-linux` and `x86_64-linux` programs. ARM Linux can build
programs and rebuild the compiler natively. Use the Mac for AnTT contract
checks on MIR. ARM Linux lacks the foreign calls needed by the prover.
The ARM emitter has no general proof connecting that MIR to the executable.
Treat the fork as research software and build only trusted inputs.

## Use the Mac compiler

With `build/rattle` and `build/libantt_facade.dylib` together, run these commands
from the repository root. The wrapper selects the standard library. Replace
the example with your own source and set `--crate-name` to your crate name.

```sh
export UV_OFFLINE=1 UV_PYTHON_DOWNLOADS=never
driver=rattle/bootstrap/macos/rattle-macos
src=rattle/tests/programs/hello/src/main.rt
uv run --no-project python "$driver" build -O3 "$src" --crate-name hello --target arm64-macos -o build/hello_macos
uv run --no-project python "$driver" build -O3 "$src" --crate-name hello --target aarch64-linux -o build/hello_arm64
uv run --no-project python "$driver" build "$src" --crate-name hello --target x86_64-linux -o build/hello_x64
build/hello_macos
```

`build` skips proofs. For a checked program use the [proof example](../README.md).
On ARM64, `-O3` requests whole-program optimization with fallback disabled.
The Linux files are standalone executables. Run them on the matching Linux CPU.

## Use the native ARM Linux compiler

After the Mac bootstrap below, make a Linux kit from the repository root.
It includes the compiler, library, compiler sources and the three generated
crates needed for a native rebuild. Keep the source and binary versions together.

```sh
export UV_OFFLINE=1 UV_PYTHON_DOWNLOADS=never
dir=rattle/bootstrap/macos
uv run --no-project "$dir/build_rattle.py" linux-host build/rattle build/linux-arm64
git ls-files LICENSE rattle/library rattle/compiler rattle/third_party rattle/tests/programs/hello \
  "$dir/build_linux.sh" "$dir/check_linux_host.sh" "$dir/tests/linux_arm64_suite" \
  "$dir/check_branches.sh" "$dir/tests/branches" \
  >build/linux-arm64/files
COPYFILE_DISABLE=1 tar -czf build/rattle-linux-arm64.tar.gz -T build/linux-arm64/files \
  build/linux-arm64/rattle build/linux-arm64/compiler.args rattle/build/compiler
```

On ARM64 Linux, extract the archive in an empty directory. The helper takes
a crate name, source path and output path. It supplies the standard library
and `--unproved`. It needs a shell and ordinary file utilities. No Python,
Rust installation or package download is needed on Linux.

```sh
tar -xzf /path/to/rattle-linux-arm64.tar.gz
rattle/bootstrap/macos/build_linux.sh hello rattle/tests/programs/hello/src/main.rt ./hello \
  --threads 4 -O3 --whole-program --no-fallback
./hello
```

For multi-crate builds invoke `build/linux-arm64/rattle build --unproved`
directly. The default target is `aarch64-linux`. The Linux entry point also
supports `interface`, `codegen-interface`, `mir`, `shims` and `arm64-link`.

Run the runtime suite in both modes and compare two native rebuilds with
the original compiler. Omit the last argument for just the runtime and CLI
checks. Use a writable, executable temporary directory.

```sh
cd rattle
bootstrap/macos/check_linux_host.sh ../build/linux-arm64/rattle ../build/linux-arm64/compiler.args
```

## Check the ARM64 branch encodings

The [AnTT proofs](../rattle/bootstrap/macos/src/Proofs.antt) show that the
model encodes the correct opcode and displacement for both direct branches
(`B`) and calls (`BL`). They cover all signed 26-bit word offsets, including
−33,554,432 and +33,554,431. Recheck them from the repository root on the Mac.

```sh
export UV_OFFLINE=1 UV_PYTHON_DOWNLOADS=never
dir=rattle/bootstrap/macos
for lemma in branch_forward branch_backward; do
  uv run --no-project python "$dir/rattle-macos" verify "RattleMacOS.Proofs.$lemma" "$dir/src"
done
```

The production encoder is separate Rattle code. Run its exhaustive test
from the repository root using the command for the current host.

```sh
(cd rattle && bootstrap/macos/check_branches.sh ../build/rattle)              # Mac
(cd rattle && bootstrap/macos/check_branches.sh ../build/linux-arm64/rattle)  # Linux
```

These checks leave branch placement, out-of-range handling and execution
semantics outside the proof.

## Sources on 2026-12-19

Each branch below is mirrored under `harvest/<remote>/<branch>` on
[mwatts/rattle](https://github.com/mwatts/rattle/branches/all). Each snapshot
retains the original Git authors, commit IDs and license files. The revision
links identify the sources of this integration even after later updates.

| Remote | Branch | Source commit | Use |
|---|---|---|---|
| upstream | `main` | [anthropics/rattle@3237c1496](https://github.com/anthropics/rattle/commit/3237c1496bb7566637d2bacf51c67d8c984d4e56) | Anthropic baseline shared with main |
| xymoxy | `main` | [xymoxy/rattle@ea1cca48a](https://github.com/xymoxy/rattle/commit/ea1cca48a1ebdc0ed6ac0215a9ecf30d0963d28d) | Merged v0.1.2-arm64-macos, including the Linux epoll fix |
| danieljohnmorris | `feat/aarch64-linux` | [danieljohnmorris/rattle@9f9e43286](https://github.com/danieljohnmorris/rattle/commit/9f9e432865b5833c71a3f261ba5eaa0e577f78b2) | Linux runtime and ELF already in xymoxy. Quickstart cherry-picked with -x |
| bthnmrgz | `codex/apple-silicon-optimizer` | [bthnmrgz/rattle@374758af9](https://github.com/bthnmrgz/rattle/commit/374758af9557b45569e586f6632a273606cc1b30) | Adapted in `0d7c63e9a` for both ARM64 targets and merged via `port/arm64-optimizer` |
| eugenebokhan | `apple-arm64` | [eugenebokhan/rattle@f31613bc9](https://github.com/eugenebokhan/rattle/commit/f31613bc97da319115e5c2a44c1343aa1563f954) | Separate Apple bootstrap and processor proofs for review |
| wcygan | `main` | [wcygan/rattle@93b6c3f91](https://github.com/wcygan/rattle/commit/93b6c3f91bb4eee42e5e31dea1a271535629d7c2) | Darwin object generation, AArch64 model and systems experiments |
| takano32 | `aarch64` | [takano32/rattle@7db1eafac](https://github.com/takano32/rattle/commit/7db1eafacc73d00d2311fb658bbb3a0b391946c6) | Alternative ARM Linux runtime and bootstrap work |
| aphoh | `arm64-codegen` | [Aphoh/rattle@6786ff6a0](https://github.com/Aphoh/rattle/commit/6786ff6a01f1e8aea178d5e37bd1075477551f7b) | Standalone GNU assembler path for ARM Linux |
| kimjooyoon | `antt-macos-build-id` | [kimjooyoon/rattle@6175a6cc2](https://github.com/kimjooyoon/rattle/commit/6175a6cc267e0bf38c6ef3e18d7ecf96ae8a7e7e) | Alternative cache key implementation. The integrated port already reads Mach-O UUIDs |
| new1direction | `main` | [New1Direction/rattle@9d52797bc](https://github.com/New1Direction/rattle/commit/9d52797bc3794b613453954080bda27723191ae3) | Extraction and proof tooling for separate evaluation |
| openrattles | `main` | [openrattles/rattle@b076c8694](https://github.com/openrattles/rattle/commit/b076c86942eddaf08b3551c56be5a08405e61318) | Community portability fixes and tests for selective adoption |

## Review an update

A fresh clone gets the snapshots under `origin/harvest/`. Use the owner and
branch from the table to configure a missing source remote. For example, run
these commands once for xymoxy in a fresh clone.

```sh
git remote add --no-tags -t main xymoxy https://github.com/xymoxy/rattle.git
git remote set-url --push xymoxy disabled://xymoxy
git branch --no-track harvest/xymoxy/main origin/harvest/xymoxy/main
```

Fetch into the remote-tracking ref first. Check for rewritten history and
inspect the delta, including any workflow changes, before publishing a snapshot.

```sh
git fetch --no-tags xymoxy
git merge-base --is-ancestor harvest/xymoxy/main xymoxy/main
git log --oneline harvest/xymoxy/main..xymoxy/main
git diff --stat harvest/xymoxy/main xymoxy/main
git cherry -v integration/arm64 xymoxy/main
```

For a reviewed fast-forward, switch to `harvest/xymoxy/main`, run
`git merge --ff-only xymoxy/main`, then push that branch to `origin`.
If the source was rewritten, keep the old branch and give the new snapshot a
distinct name. Return to `integration/arm64` and use `git cherry-pick -x <sha>`
for individual changes or `git merge --no-ff harvest/xymoxy/main` for a reviewed
release. Update the source table and run the checks before pushing. Keep
`main` independent. The remote named `upstream` tracks Anthropic.

## Build locally without fetching tools

From the repository root on Apple Silicon, use an installed Rust toolchain,
cached Cargo dependencies, Apple command line tools and Python 3.10+ already
available to uv. The fork pins a nightly. The example selects an installed
stable 1.99.1 explicitly to avoid a rustup download. Use a fresh ignored
build directory after changing compiler sources, since Stage 0 reuses
intermediate files by name. The tested bootstrap uses the pre-optimizer
revision for Stage 1. Its AnTT sources match this integration. The remaining
stages compile the consolidated source.

```sh
export RUSTUP_TOOLCHAIN=1.99.1 CARGO_NET_OFFLINE=true
export UV_OFFLINE=1 UV_PYTHON_DOWNLOADS=never
dir=rattle/bootstrap/macos
cargo build --frozen --release --config profile.release.lto=false --config profile.release.codegen-units=16 --manifest-path antt/Cargo.toml -p antt -p antt-core
git worktree add --detach build/seed 668050c4a
(
  set -e
  cd build/seed
  ln -s "$PWD/../../antt/target" antt/target
  uv run --no-project "$dir/generate_mounts.py"
  uv run --no-project "$dir/generate_sources.py"
  uv run --no-project "$dir/build_rattle.py" write-manifest compiler/cli/bootstrap build/stage1/bootstrap.crates
  uv run --no-project "$dir/compile.py" -j 8 --work build/stage1/bootstrap.work build/stage1/bootstrap.crates build/stage1/bootstrap
)
uv run --no-project "$dir/generate_mounts.py"
uv run --no-project "$dir/generate_sources.py"
uv run --no-project "$dir/build_rattle.py" self-host build/seed/build/stage1/bootstrap -j 8
uv run --no-project python "$dir/rattle-macos" self-test
uv run --no-project "$dir/check_native.py" build/rattle
```

Check for identical Stage 3 and Stage 4 binaries, a signed native executable,
the expected Mac program outputs, both Linux ELF machine IDs and the proof
checks. A Linux header check alone does not exercise a Linux runtime.

To exercise ARM Linux in a locally cached ARM64 Alpine image, test the
threading, atomics, file, epoll and loopback socket paths with and without
optimization. Docker keeps external networking off and cannot pull an image.

```sh
export UV_OFFLINE=1 UV_PYTHON_DOWNLOADS=never
dir=rattle/bootstrap/macos
for opt in '' '-O3'; do
  uv run --no-project python "$dir/rattle-macos" build $opt \
    "$dir/tests/linux_arm64_suite/src/main.rt" --crate-name linux_arm64_suite \
    --target aarch64-linux -o build/linux_suite
  chmod +x build/linux_suite
  docker run --rm --pull=never --network=none --read-only --tmpfs /tmp \
    --cap-drop=ALL --platform linux/arm64 --env RATTLE_ARM64_TEST=verified_ok \
    -v "$PWD/build/linux_suite:/demo:ro" alpine:3.20 timeout 90 /demo alpha beta42
done
```
