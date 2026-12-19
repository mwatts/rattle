#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#
# Native Apple Silicon macOS CRC32C throughput benchmark:
# Compares `bench_crc32c_darwin` (Rattle -> .rtb -> arm64_darwin -> Mach-O .o -> ld)
# against matching C compiled with `clang -O3 -arch arm64` and `clang -O0 -arch arm64`.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT_DIR="${OUT_DIR:-/tmp/arm64-darwin-out}"
RATTLE_BIN="$OUT_DIR/bench_crc32c_darwin"
C_SRC="$SCRIPT_DIR/bench_crc32c.c"
C_O0_BIN="$OUT_DIR/bench_crc32c_c_o0"
C_O3_BIN="$OUT_DIR/bench_crc32c_c_o3"
C_HW_BIN="$OUT_DIR/bench_crc32c_c_hw"

if [ ! -x "$RATTLE_BIN" ]; then
  echo "error: missing executable $RATTLE_BIN" >&2
  exit 1
fi

clang -arch arm64 -O0 -o "$C_O0_BIN" "$C_SRC"
clang -arch arm64 -O3 -o "$C_O3_BIN" "$C_SRC"
clang -arch arm64 -O3 -march=armv8-a+crc -DUSE_HW_CRC32C -o "$C_HW_BIN" "$C_SRC"

python3 - "$RATTLE_BIN" "$C_O0_BIN" "$C_O3_BIN" "$C_HW_BIN" <<'PY'
import statistics, subprocess, sys, time

TOTAL_BYTES = 256 * 65536  # 16 MiB
TOTAL_MIB = TOTAL_BYTES / (1024 * 1024)
RUNS = 5

labels = [
    ("rattle arm64-darwin (peephole)", sys.argv[1]),
    ("clang -O0 -arch arm64", sys.argv[2]),
    ("clang -O3 -arch arm64", sys.argv[3]),
    ("clang -O3 hw crc32cb (armv8+crc)", sys.argv[4]),
]

# Warmup
for _, path in labels:
    subprocess.run([path], check=True)

results = []
for name, path in labels:
    times = []
    for _ in range(RUNS):
        t0 = time.perf_counter()
        rc = subprocess.run([path]).returncode
        t1 = time.perf_counter()
        if rc != 0:
            raise SystemExit(f"error: {path} exited with {rc}")
        times.append(t1 - t0)
    med = statistics.median(times)
    mib_s = TOTAL_MIB / med
    results.append((name, med, mib_s))
    print(f"{name:34s}  median={med*1000:8.2f} ms  throughput={mib_s:7.2f} MiB/s  (runs={RUNS})")

r_t, r_mib = results[0][1], results[0][2]
o0_t, o0_mib = results[1][1], results[1][2]
o3_t, o3_mib = results[2][1], results[2][2]
print(f"ratio vs clang -O0: {r_t / o0_t:.2f}x time ({r_mib / o0_mib:.2f}x rattle/O0 throughput)")
print(f"ratio vs clang -O3: {r_t / o3_t:.2f}x time ({o3_mib / r_mib:.2f}x O3/rattle throughput)")
PY
