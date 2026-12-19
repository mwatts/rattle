#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if ! command -v lake >/dev/null 2>&1; then
  for d in "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin" "$HOME/.elan/bin"; do
    if [ -x "$d/lake" ]; then
      export PATH="$d:$PATH"
      break
    fi
  done
fi

echo "==> [1/7] Checking Lean files for proof shortcuts"
if grep -rnE '\b(sorry|sorryAx|native_decide|bv_decide)\b|^[[:space:]]*axiom\b' Main.lean Arm64/; then
  echo "FAIL: forbidden proof shortcut found" >&2
  exit 1
fi
echo "OK: zero sorry / sorryAx / custom axiom / native_decide / bv_decide"

echo "==> [2/7] lake build"
lake build

echo "==> [3/7] scripts/test_macos_native.sh (47/47)"
./scripts/test_macos_native.sh

echo "==> [4/7] scripts/boot_qemu.sh"
./scripts/boot_qemu.sh

echo "==> [5/7] scripts/boot_qemu_fib.sh"
./scripts/boot_qemu_fib.sh

echo "==> [6/7] scripts/boot_qemu_kernel.sh"
./scripts/boot_qemu_kernel.sh

echo "==> [7/7] scripts/diff_fuzz_macos.py (400/400)"
python3 ./scripts/diff_fuzz_macos.py

echo "==> ALL CHECKS PASSED (lake build + 55/55 native Mach-O + 3/3 QEMU + 400/400 diff fuzz)"
