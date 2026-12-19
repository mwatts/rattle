#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
QEMU_BIN="${QEMU_BIN:-qemu-system-aarch64}"
if ! command -v "$QEMU_BIN" >/dev/null 2>&1; then
  if [ -x /opt/homebrew/bin/qemu-system-aarch64 ]; then
    QEMU_BIN="/opt/homebrew/bin/qemu-system-aarch64"
  else
    echo "qemu-system-aarch64 not found" >&2
    exit 1
  fi
fi

if ! command -v lake >/dev/null 2>&1; then
  for d in "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin" "$HOME/.elan/bin"; do
    if [ -x "$d/lake" ]; then
      export PATH="$d:$PATH"
      break
    fi
  done
fi

cd "$ROOT"
lake build arm64-compile >/dev/null

TMP_IMG="$(mktemp -t arm64_kernel_uart_XXXXXX)"
trap 'rm -f "$TMP_IMG"' EXIT

.lake/build/bin/arm64-compile --bare-kernel --output "$TMP_IMG"

python3 - "$QEMU_BIN" "$TMP_IMG" <<'PY'
import subprocess
import sys

qemu_bin, img_path = sys.argv[1], sys.argv[2]
res = subprocess.run(
    [
        qemu_bin,
        "-M", "virt",
        "-cpu", "cortex-a57",
        "-nographic",
        "-kernel", img_path,
    ],
    capture_output=True,
    text=True,
    timeout=10,
    check=False,
)
sys.stdout.write(res.stdout)
if res.stderr:
    sys.stderr.write(res.stderr)
if res.returncode != 0:
    sys.exit(res.returncode)
for expected in ("Rattle ARM64 BareKernel", "bsearch=3 crc32c=0x83 OK"):
    if expected not in res.stdout:
        sys.stderr.write(f"error: expected {expected!r} in UART output, got {res.stdout!r}\n")
        sys.exit(1)
PY
