#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT_DIR="$(cd "${SCRIPT_DIR}/.." && pwd)"

if command -v lake >/dev/null 2>&1; then
  LAKE_BIN="$(command -v lake)"
elif [[ -x "${HOME}/.elan/bin/lake" ]]; then
  LAKE_BIN="${HOME}/.elan/bin/lake"
else
  echo "error: lake not found in PATH or ~/.elan/bin/lake" >&2
  exit 1
fi

SDK_ROOT="$(xcrun --show-sdk-path)"
BIN="${ROOT_DIR}/.lake/build/bin/arm64-compile"
WORKDIR="$(mktemp -d "${TMPDIR:-/tmp}/arm64-macho-test.XXXXXX")"
trap 'rm -rf "${WORKDIR}"' EXIT

echo "==> Building arm64-compile"
(cd "${ROOT_DIR}" && "${LAKE_BIN}" build)

if [[ ! -x "${BIN}" ]]; then
  echo "error: expected binary at ${BIN}" >&2
  exit 1
fi

CASES=(
  "const_zero|0"
  "const_42|42"
  "const_255|255"
  "const_256_wrap|256"
  "add_basic|1 2 add"
  "add_mul|1 2 add 7 mul"
  "sub_pos|100 58 sub"
  "sub_wrap_neg|3 10 sub"
  "neg_one|1 neg"
  "neg_zero|0 neg"
  "double_neg|42 neg neg"
  "mul_large|123456789 987654321 mul"
  "u64_max_plus_one|18446744073709551615 1 add"
  "u64_max_plus_43|18446744073709551615 43 add"
  "u64_min_minus_one|0 1 sub"
  "u64_wrap_mul|9223372036854775808 2 mul"
  "nested_mix_1|10 3 add 4 2 sub mul 5 add"
  "nested_mix_2|99 100 sub neg 17 mul 3 add"
  "nested_mix_3|1000000007 42 mul 12345 add 6789 sub"
  "deep_tree|1 2 add 3 4 add mul 5 6 add 7 8 add mul add neg"
)

PASS=0
TOTAL="${#CASES[@]}"

echo "==> Running ${TOTAL} native ARM64 Mach-O tests on $(uname -s) $(uname -m)"
for entry in "${CASES[@]}"; do
  name="${entry%%|*}"
  expr_str="${entry#*|}"
  obj="${WORKDIR}/${name}.o"
  exe="${WORKDIR}/${name}"

  # Reference values from Lean evaluator and ARM64 operational model
  # shellcheck disable=SC2086
  model_out="$("${BIN}" --run-model ${expr_str})"
  eval_val="$(printf '%s\n' "${model_out}" | sed -n 's/.*eval=\([0-9]*\).*/\1/p')"
  model_x0="$(printf '%s\n' "${model_out}" | sed -n 's/.*model_x0=\([0-9]*\).*/\1/p')"
  model_exit="$(printf '%s\n' "${model_out}" | sed -n 's/.*model_exit=\([0-9]*\).*/\1/p')"
  expected_exit="$((eval_val & 255))"

  if [[ "${eval_val}" != "${model_x0}" || "${model_exit}" != "${expected_exit}" ]]; then
    echo "FAIL [${name}]: model mismatch (${model_out})" >&2
    exit 1
  fi

  # Emit Mach-O 64-bit relocatable object
  # shellcheck disable=SC2086
  "${BIN}" --macho --output "${obj}" ${expr_str}

  # Verify Mach-O metadata on the first case and symbol export on all cases
  if [[ "${PASS}" -eq 0 ]]; then
    echo "--- file ${name}.o ---"
    file "${obj}"
    echo "--- otool -hv ${name}.o ---"
    otool -hv "${obj}"
    echo "--- nm ${name}.o ---"
    nm "${obj}"
  fi

  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  # Link natively against libSystem
  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  # Execute directly on Apple Silicon macOS
  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [${name}]: expr='${expr_str}' expected exit ${expected_exit} (eval=${eval_val}, model_x0=${model_x0}), got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] %-20s eval=%-20s exit=%d\n" "$((PASS + 1))" "${TOTAL}" "${name}" "${eval_val}" "${actual_exit}"
  PASS=$((PASS + 1))
done

echo "==> Result: ${PASS}/${TOTAL} native ARM64 Mach-O expression tests passed!"

IMP_CASES=(
  "sum10|55"
  "sum20|210"
  "fib10|55"
  "fib12|144"
  "max|42"
  "countdown|30"
)

IMP_PASS=0
IMP_TOTAL="${#IMP_CASES[@]}"

echo "==> Running ${IMP_TOTAL} native ARM64 Mach-O Imp control-flow tests on $(uname -s) $(uname -m)"
for entry in "${IMP_CASES[@]}"; do
  name="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/imp_${name}.o"
  exe="${WORKDIR}/imp_${name}"

  "${BIN}" --imp "${name}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [imp:${name}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] imp:%-16s exit=%d\n" "$((IMP_PASS + 1))" "${IMP_TOTAL}" "${name}" "${actual_exit}"
  IMP_PASS=$((IMP_PASS + 1))
done

echo "==> Result: ${IMP_PASS}/${IMP_TOTAL} native ARM64 Mach-O Imp tests passed! (Total: $((PASS + IMP_PASS))/$((TOTAL + IMP_TOTAL)))"

echo "==> Running Lean-verified DarwinAbi _write hello test on $(uname -s) $(uname -m)"
DARWIN_OBJ="${WORKDIR}/darwin_hello.o"
DARWIN_EXE="${WORKDIR}/darwin_hello"
"${BIN}" --darwin-hello --output "${DARWIN_OBJ}"
echo "--- otool -r darwin_hello.o ---"
otool -r "${DARWIN_OBJ}"
echo "--- nm darwin_hello.o ---"
nm "${DARWIN_OBJ}"
file "${DARWIN_OBJ}" | grep -q "Mach-O 64-bit object arm64"
otool -hv "${DARWIN_OBJ}" | grep -q "MH_MAGIC_64"
nm "${DARWIN_OBJ}" | grep -q " T _main$"
nm "${DARWIN_OBJ}" | grep -q " U _write$"

/usr/bin/ld -arch arm64 -lSystem \
  -syslibroot "${SDK_ROOT}" \
  -platform_version macos 15.0 15.0 \
  -o "${DARWIN_EXE}" "${DARWIN_OBJ}"

DARWIN_OUT="$("${DARWIN_EXE}")"
EXPECTED_OUT="Hello from Lean-verified Mach-O!"
if [[ "${DARWIN_OUT}" != "${EXPECTED_OUT}" ]]; then
  echo "FAIL [darwin-hello]: expected stdout '${EXPECTED_OUT}', got '${DARWIN_OUT}'" >&2
  exit 1
fi
echo "PASS [darwin-hello] stdout='${DARWIN_OUT}' exit=0"

BITWISE_CASES=(
  "bitmix|26"
  "udivzero|0"
  "crc32c|131"
)
BW_PASS=0
BW_TOTAL="${#BITWISE_CASES[@]}"

echo "==> Running ${BW_TOTAL} native ARM64 Mach-O Bitwise/UDIV tests on $(uname -s) $(uname -m)"
for entry in "${BITWISE_CASES[@]}"; do
  name="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/bw_${name}.o"
  exe="${WORKDIR}/bw_${name}"

  "${BIN}" --bitwise "${name}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [bw:${name}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] bw:%-17s exit=%d\n" "$((BW_PASS + 1))" "${BW_TOTAL}" "${name}" "${actual_exit}"
  BW_PASS=$((BW_PASS + 1))
done

echo "==> Running multi-function Mach-O test (bl _helper via BRANCH26) on $(uname -s) $(uname -m)"
MF_OBJ="${WORKDIR}/multi_func.o"
MF_EXE="${WORKDIR}/multi_func"
"${BIN}" --multi-func --output "${MF_OBJ}"
echo "--- otool -r multi_func.o ---"
otool -r "${MF_OBJ}"
echo "--- nm multi_func.o ---"
nm "${MF_OBJ}"
file "${MF_OBJ}" | grep -q "Mach-O 64-bit object arm64"
otool -hv "${MF_OBJ}" | grep -q "MH_MAGIC_64"
nm "${MF_OBJ}" | grep -q " T _main$"
nm "${MF_OBJ}" | grep -q " T _helper$"

/usr/bin/ld -arch arm64 -lSystem \
  -syslibroot "${SDK_ROOT}" \
  -platform_version macos 15.0 15.0 \
  -o "${MF_EXE}" "${MF_OBJ}"

set +e
"${MF_EXE}"
mf_exit=$?
set -e
if [[ "${mf_exit}" -ne 43 ]]; then
  echo "FAIL [multi-func]: expected exit 43, got ${mf_exit}" >&2
  exit 1
fi
echo "PASS [multi-func] _main -> bl _helper(12) = 43 (exit=43)"

BSEARCH_CASES=(
  "5|0"
  "27|3"
  "75|7"
  "99|255"
)
BS_PASS=0
BS_TOTAL="${#BSEARCH_CASES[@]}"

echo "==> Running ${BS_TOTAL} native ARM64 Mach-O BSearch tests on $(uname -s) $(uname -m)"
for entry in "${BSEARCH_CASES[@]}"; do
  target="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/bs_${target}.o"
  exe="${WORKDIR}/bs_${target}"

  "${BIN}" --bsearch "${target}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [bsearch:${target}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] bsearch:%-12s exit=%d\n" "$((BS_PASS + 1))" "${BS_TOTAL}" "${target}" "${actual_exit}"
  BS_PASS=$((BS_PASS + 1))
done

DATA_CASES=(
  "basic|42"
  "loop|45"
)
DATA_PASS=0
DATA_TOTAL="${#DATA_CASES[@]}"

echo "==> Running ${DATA_TOTAL} native ARM64 Mach-O __DATA,__data tests on $(uname -s) $(uname -m)"
for entry in "${DATA_CASES[@]}"; do
  variant="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/data_${variant}.o"
  exe="${WORKDIR}/data_${variant}"

  "${BIN}" --data-demo "${variant}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"
  nm "${obj}" | grep -q " D _g_counter$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [data:${variant}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] data:%-15s exit=%d\n" "$((DATA_PASS + 1))" "${DATA_TOTAL}" "${variant}" "${actual_exit}"
  DATA_PASS=$((DATA_PASS + 1))
done

RB_CASES=(
  "fifo|30"
  "wrap|9"
)
RB_PASS=0
RB_TOTAL="${#RB_CASES[@]}"

echo "==> Running ${RB_TOTAL} native ARM64 Mach-O RingBuf tests on $(uname -s) $(uname -m)"
for entry in "${RB_CASES[@]}"; do
  variant="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/rb_${variant}.o"
  exe="${WORKDIR}/rb_${variant}"

  "${BIN}" --ringbuf "${variant}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [ringbuf:${variant}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] ringbuf:%-12s exit=%d\n" "$((RB_PASS + 1))" "${RB_TOTAL}" "${variant}" "${actual_exit}"
  RB_PASS=$((RB_PASS + 1))
done

LRU_CASES=(
  "hit|10"
  "evict|20"
)
LRU_PASS=0
LRU_TOTAL="${#LRU_CASES[@]}"

echo "==> Running ${LRU_TOTAL} native ARM64 Mach-O LRU Cache tests on $(uname -s) $(uname -m)"
for entry in "${LRU_CASES[@]}"; do
  variant="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/lru_${variant}.o"
  exe="${WORKDIR}/lru_${variant}"

  "${BIN}" --lru "${variant}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [lru:${variant}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] lru:%-16s exit=%d\n" "$((LRU_PASS + 1))" "${LRU_TOTAL}" "${variant}" "${actual_exit}"
  LRU_PASS=$((LRU_PASS + 1))
done

LOCK_CASES=(
  "shared|2"
  "conflict|1"
)
LOCK_PASS=0
LOCK_TOTAL="${#LOCK_CASES[@]}"

echo "==> Running ${LOCK_TOTAL} native ARM64 Mach-O RW-Lock tests on $(uname -s) $(uname -m)"
for entry in "${LOCK_CASES[@]}"; do
  variant="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/lock_${variant}.o"
  exe="${WORKDIR}/lock_${variant}"

  "${BIN}" --lock "${variant}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [lock:${variant}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] lock:%-15s exit=%d\n" "$((LOCK_PASS + 1))" "${LOCK_TOTAL}" "${variant}" "${actual_exit}"
  LOCK_PASS=$((LOCK_PASS + 1))
done

GC_CASES=(
  "batch|5"
  "empty|1"
)
GC_PASS=0
GC_TOTAL="${#GC_CASES[@]}"

echo "==> Running ${GC_TOTAL} native ARM64 Mach-O GroupCommit tests on $(uname -s) $(uname -m)"
for entry in "${GC_CASES[@]}"; do
  variant="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/gc_${variant}.o"
  exe="${WORKDIR}/gc_${variant}"

  "${BIN}" --group-commit "${variant}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [gc:${variant}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] gc:%-17s exit=%d\n" "$((GC_PASS + 1))" "${GC_TOTAL}" "${variant}" "${actual_exit}"
  GC_PASS=$((GC_PASS + 1))
done

CP_CASES=(
  "advance|5"
  "truncate|3"
)
CP_PASS=0
CP_TOTAL="${#CP_CASES[@]}"

echo "==> Running ${CP_TOTAL} native ARM64 Mach-O Checkpoint tests on $(uname -s) $(uname -m)"
for entry in "${CP_CASES[@]}"; do
  variant="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/cp_${variant}.o"
  exe="${WORKDIR}/cp_${variant}"

  "${BIN}" --checkpoint "${variant}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [cp:${variant}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] cp:%-17s exit=%d\n" "$((CP_PASS + 1))" "${CP_TOTAL}" "${variant}" "${actual_exit}"
  CP_PASS=$((CP_PASS + 1))
done

IPC_CASES=(
  "allow|42"
  "deny|0"
)
IPC_PASS=0
IPC_TOTAL="${#IPC_CASES[@]}"

echo "==> Running ${IPC_TOTAL} native ARM64 Mach-O IPC capability tests on $(uname -s) $(uname -m)"
for entry in "${IPC_CASES[@]}"; do
  variant="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/ipc_${variant}.o"
  exe="${WORKDIR}/ipc_${variant}"

  "${BIN}" --ipc "${variant}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [ipc:${variant}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] ipc:%-16s exit=%d\n" "$((IPC_PASS + 1))" "${IPC_TOTAL}" "${variant}" "${actual_exit}"
  IPC_PASS=$((IPC_PASS + 1))
done

PT_CASES=(
  "map|12"
  "wx|0"
)
PT_PASS=0
PT_TOTAL="${#PT_CASES[@]}"

echo "==> Running ${PT_TOTAL} native ARM64 Mach-O PageTable W^X tests on $(uname -s) $(uname -m)"
for entry in "${PT_CASES[@]}"; do
  variant="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/pt_${variant}.o"
  exe="${WORKDIR}/pt_${variant}"

  "${BIN}" --pagetable "${variant}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [pt:${variant}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] pt:%-17s exit=%d\n" "$((PT_PASS + 1))" "${PT_TOTAL}" "${variant}" "${actual_exit}"
  PT_PASS=$((PT_PASS + 1))
done

RL_CASES=(
  "allow|7"
  "clamp|10"
)
RL_PASS=0
RL_TOTAL="${#RL_CASES[@]}"

echo "==> Running ${RL_TOTAL} native ARM64 Mach-O RateLimit tests on $(uname -s) $(uname -m)"
for entry in "${RL_CASES[@]}"; do
  variant="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/rl_${variant}.o"
  exe="${WORKDIR}/rl_${variant}"

  "${BIN}" --ratelimit "${variant}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [rl:${variant}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] rl:%-17s exit=%d\n" "$((RL_PASS + 1))" "${RL_TOTAL}" "${variant}" "${actual_exit}"
  RL_PASS=$((RL_PASS + 1))
done

Q_CASES=(
  "latest|7"
  "overlap|1"
)
Q_PASS=0
Q_TOTAL="${#Q_CASES[@]}"

echo "==> Running ${Q_TOTAL} native ARM64 Mach-O Quorum tests on $(uname -s) $(uname -m)"
for entry in "${Q_CASES[@]}"; do
  variant="${entry%%|*}"
  expected_exit="${entry#*|}"
  obj="${WORKDIR}/q_${variant}.o"
  exe="${WORKDIR}/q_${variant}"

  "${BIN}" --quorum "${variant}" --output "${obj}"
  file "${obj}" | grep -q "Mach-O 64-bit object arm64"
  otool -hv "${obj}" | grep -q "MH_MAGIC_64"
  nm "${obj}" | grep -q " T _main$"

  /usr/bin/ld -arch arm64 -lSystem \
    -syslibroot "${SDK_ROOT}" \
    -platform_version macos 15.0 15.0 \
    -o "${exe}" "${obj}"

  set +e
  "${exe}"
  actual_exit=$?
  set -e

  if [[ "${actual_exit}" -ne "${expected_exit}" ]]; then
    echo "FAIL [q:${variant}]: expected exit ${expected_exit}, got ${actual_exit}" >&2
    exit 1
  fi

  printf "PASS [%02d/%02d] q:%-18s exit=%d\n" "$((Q_PASS + 1))" "${Q_TOTAL}" "${variant}" "${actual_exit}"
  Q_PASS=$((Q_PASS + 1))
done

echo "==> Grand Total: $((PASS + IMP_PASS + 1 + BW_PASS + 1 + BS_PASS + DATA_PASS + RB_PASS + LRU_PASS + LOCK_PASS + GC_PASS + CP_PASS + IPC_PASS + PT_PASS + RL_PASS + Q_PASS))/$((TOTAL + IMP_TOTAL + 1 + BW_TOTAL + 1 + BS_TOTAL + DATA_TOTAL + RB_TOTAL + LRU_TOTAL + LOCK_TOTAL + GC_TOTAL + CP_TOTAL + IPC_TOTAL + PT_TOTAL + RL_TOTAL + Q_TOTAL)) native ARM64 Mach-O tests passed!"
