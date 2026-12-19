#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#
# End-to-end verification script for arm64-darwin:
# 1. Inspects Mach-O object files in OUT_DIR (default: /tmp/arm64-darwin-out)
#    with `file`, `otool -hv`, `otool -r`, and `nm`.
# 2. Links each `.o` natively on Apple Silicon macOS with `/usr/bin/ld` against
#    `libSystem.B.dylib`.
# 3. Executes all 3 binaries natively and asserts stdout + exit codes.
#
# Optional environment variables:
#   OUT_DIR      Directory holding generated `.o` files (default: /tmp/arm64-darwin-out)
#   REMOTE_HOST  Optional SSH host running Linux `rattle` + `arm64_darwin` to rebuild
#                `.rtb` and `.o` artifacts before linking locally on macOS.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
TOOL_DIR="$(cd "$SCRIPT_DIR/.." && pwd)"
OUT_DIR="${OUT_DIR:-/tmp/arm64-darwin-out}"
mkdir -p "$OUT_DIR"

if [ -n "${REMOTE_HOST:-}" ]; then
  echo "==> Rebuilding .rtb and .o artifacts on remote host..."
  REMOTE_TMP="/tmp/arm64-darwin-build"
  ssh "$REMOTE_HOST" "rm -rf '$REMOTE_TMP' && mkdir -p '$REMOTE_TMP'"
  scp -q \
    "$TOOL_DIR/examples/hello_darwin.rt" \
    "$TOOL_DIR/examples/arith_darwin.rt" \
    "$TOOL_DIR/examples/fib_darwin.rt" \
    "$REMOTE_HOST:$REMOTE_TMP/"
  ssh "$REMOTE_HOST" "
    set -euo pipefail
    cd ~/rattle/rattle
    bazel build //tools/arm64-darwin:arm64_darwin
    RATTLE=\"bazel-bin/rattle\"
    BIN=\"\$(bazel info bazel-bin)/tools/arm64-darwin/arm64_darwin\"
    IFACES=\"\"
    for lib in access core alloc std; do
      IFACES=\"\$IFACES --interface bazel-bin/library/\$lib/\$lib.rti --codegen-interface bazel-bin/library/\$lib/\$lib.rtc\"
    done
    for name in hello_darwin arith_darwin fib_darwin; do
      \"\$RATTLE\" bodies --crate-name \"\$name\" --output \"$REMOTE_TMP/\$name.rtb\" \$IFACES \"$REMOTE_TMP/\$name.rt\"
      \"\$BIN\" \"$REMOTE_TMP/\$name.rtb\" --output \"$REMOTE_TMP/\$name.o\"
    done
    \"\$BIN\" --demo-hello --output \"$REMOTE_TMP/demo_hello.o\"
  "
  scp -q \
    "$REMOTE_HOST:$REMOTE_TMP/hello_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/arith_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/fib_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/demo_hello.o" \
    "$OUT_DIR/"
fi

SDK_PATH="$(xcrun --show-sdk-path)"

check_and_link() {
  local name="$1"
  local obj="$OUT_DIR/${name}.o"
  local bin="$OUT_DIR/${name}"

  if [ ! -f "$obj" ]; then
    echo "error: missing $obj (set REMOTE_HOST to build or place .o files in $OUT_DIR)" >&2
    exit 1
  fi

  echo "=== Inspecting $name.o ==="
  file "$obj"
  otool -hv "$obj"
  otool -r "$obj"
  nm "$obj"

  /usr/bin/ld \
    -arch arm64 \
    -platform_version macos 14.0 14.0 \
    -syslibroot "$SDK_PATH" \
    -lSystem \
    -e _main \
    -o "$bin" \
    "$obj"
}

check_and_link hello_darwin
check_and_link arith_darwin
check_and_link fib_darwin

echo "=== Executing native Apple Silicon binaries ==="

hello_out="$("$OUT_DIR/hello_darwin")"
echo "hello_darwin stdout: $hello_out"
test "$hello_out" = "Hello from Rattle on Apple Silicon!"

set +e
"$OUT_DIR/arith_darwin"
arith_rc=$?
"$OUT_DIR/fib_darwin"
fib_rc=$?
set -e

echo "arith_darwin exit: $arith_rc"
echo "fib_darwin exit: $fib_rc"

test "$arith_rc" -eq 42
test "$fib_rc" -eq 55

echo "PASS: all 3 arm64-darwin binaries linked and verified natively."
