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

echo "==> Result: ${PASS}/${TOTAL} native ARM64 Mach-O tests passed!"
