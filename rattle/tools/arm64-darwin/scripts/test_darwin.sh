#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#
# End-to-end verification script for arm64-darwin:
# 1. Inspects Mach-O object files in OUT_DIR (default: /tmp/arm64-darwin-out)
#    with `file`, `otool -hv`, `otool -r`, and `nm`.
# 2. Links each `.o` natively on Apple Silicon macOS with `/usr/bin/ld` against
#    `libSystem.B.dylib`.
# 3. Executes all 30 binaries natively and asserts stdout + exit codes.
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
    "$TOOL_DIR/examples/crc32c_darwin.rt" \
    "$TOOL_DIR/examples/cat_darwin.rt" \
    "$TOOL_DIR/examples/rattle_sys_darwin.rt" \
    "$TOOL_DIR/examples/bench_crc32c_darwin.rt" \
    "$TOOL_DIR/examples/kv_darwin.rt" \
    "$TOOL_DIR/examples/bloom_darwin.rt" \
    "$TOOL_DIR/examples/lsm_merge_darwin.rt" \
    "$TOOL_DIR/examples/btree_darwin.rt" \
    "$TOOL_DIR/examples/manifest_darwin.rt" \
    "$TOOL_DIR/examples/wal_disk_darwin.rt" \
    "$TOOL_DIR/examples/raft_darwin.rt" \
    "$TOOL_DIR/examples/os_alloc_darwin.rt" \
    "$TOOL_DIR/examples/os_sched_darwin.rt" \
    "$TOOL_DIR/examples/ringbuf_darwin.rt" \
    "$TOOL_DIR/examples/lru_darwin.rt" \
    "$TOOL_DIR/examples/lock_darwin.rt" \
    "$TOOL_DIR/examples/group_commit_darwin.rt" \
    "$TOOL_DIR/examples/checkpoint_darwin.rt" \
    "$TOOL_DIR/examples/db_e2e_darwin.rt" \
    "$TOOL_DIR/examples/heap_darwin.rt" \
    "$TOOL_DIR/examples/heap_wal_darwin.rt" \
    "$TOOL_DIR/examples/vfs_darwin.rt" \
    "$TOOL_DIR/examples/ipc_darwin.rt" \
    "$TOOL_DIR/examples/pagetable_darwin.rt" \
    "$TOOL_DIR/examples/ratelimit_darwin.rt" \
    "$TOOL_DIR/examples/quorum_darwin.rt" \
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
    for name in hello_darwin arith_darwin fib_darwin crc32c_darwin cat_darwin rattle_sys_darwin bench_crc32c_darwin kv_darwin bloom_darwin lsm_merge_darwin btree_darwin manifest_darwin wal_disk_darwin raft_darwin os_alloc_darwin os_sched_darwin ringbuf_darwin lru_darwin lock_darwin group_commit_darwin checkpoint_darwin db_e2e_darwin heap_darwin heap_wal_darwin vfs_darwin ipc_darwin pagetable_darwin ratelimit_darwin quorum_darwin; do
      \"\$RATTLE\" bodies --crate-name \"\$name\" --output \"$REMOTE_TMP/\$name.rtb\" \$IFACES \"$REMOTE_TMP/\$name.rt\"
      \"\$BIN\" \"$REMOTE_TMP/\$name.rtb\" --output \"$REMOTE_TMP/\$name.o\"
    done
    \"\$BIN\" --demo-hello --output \"$REMOTE_TMP/demo_hello.o\"
  "
  scp -q \
    "$REMOTE_HOST:$REMOTE_TMP/hello_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/arith_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/fib_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/crc32c_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/cat_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/rattle_sys_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/bench_crc32c_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/kv_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/bloom_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/lsm_merge_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/btree_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/manifest_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/wal_disk_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/raft_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/os_alloc_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/os_sched_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/ringbuf_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/lru_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/lock_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/group_commit_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/checkpoint_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/db_e2e_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/heap_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/heap_wal_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/vfs_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/ipc_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/pagetable_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/ratelimit_darwin.o" \
    "$REMOTE_HOST:$REMOTE_TMP/quorum_darwin.o" \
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
check_and_link demo_hello
check_and_link crc32c_darwin
check_and_link cat_darwin
check_and_link rattle_sys_darwin
check_and_link bench_crc32c_darwin
check_and_link kv_darwin
check_and_link bloom_darwin
check_and_link lsm_merge_darwin
check_and_link btree_darwin
check_and_link manifest_darwin
check_and_link wal_disk_darwin
check_and_link raft_darwin
check_and_link os_alloc_darwin
check_and_link os_sched_darwin
check_and_link ringbuf_darwin
check_and_link lru_darwin
check_and_link lock_darwin
check_and_link group_commit_darwin
check_and_link checkpoint_darwin
check_and_link db_e2e_darwin
check_and_link heap_darwin
check_and_link heap_wal_darwin
check_and_link vfs_darwin
check_and_link ipc_darwin
check_and_link pagetable_darwin
check_and_link ratelimit_darwin
check_and_link quorum_darwin

echo "=== Executing native Apple Silicon binaries ==="

hello_out="$("$OUT_DIR/hello_darwin")"
echo "hello_darwin stdout: $hello_out"
test "$hello_out" = "Hello from Rattle on Apple Silicon!"

demo_out="$("$OUT_DIR/demo_hello")"
echo "demo_hello stdout: $demo_out"
test "$demo_out" = "Hello from Rattle on Apple Silicon!"

crc_out="$("$OUT_DIR/crc32c_darwin")"
echo "crc32c_darwin stdout: $crc_out"
test "$crc_out" = "crc32c: 0xe3069283 OK"

cat_out="$(printf 'hello rattle darwin\n' | "$OUT_DIR/cat_darwin")"
echo "cat_darwin stdout: $cat_out"
test "$cat_out" = "hello rattle darwin"

rsys_out="$("$OUT_DIR/rattle_sys_darwin")"
echo "rattle_sys_darwin stdout: $rsys_out"
test "$rsys_out" = "rattle-sys darwin: u64+u32+crc32c=0xe3069283 OK"

kv_out="$("$OUT_DIR/kv_darwin")"
echo "kv_darwin stdout: $kv_out"
test "$kv_out" = "kv_darwin: put/get/crc32c OK"

bloom_out="$("$OUT_DIR/bloom_darwin")"
echo "bloom_darwin stdout: $bloom_out"
test "$bloom_out" = "bloom_darwin: insert/query/union OK"

lsm_out="$("$OUT_DIR/lsm_merge_darwin")"
echo "lsm_merge_darwin stdout: $lsm_out"
test "$lsm_out" = "lsm_merge_darwin: 2-way merge OK"

btree_out="$("$OUT_DIR/btree_darwin")"
echo "btree_darwin stdout: $btree_out"
test "$btree_out" = "btree_darwin: bsearch/insert/split/range OK"

manifest_out="$("$OUT_DIR/manifest_darwin")"
echo "manifest_darwin stdout: $manifest_out"
test "$manifest_out" = "manifest_darwin: atomic compact/recovery OK"

wal_disk_out="$("$OUT_DIR/wal_disk_darwin")"
echo "wal_disk_darwin stdout: $wal_disk_out"
test "$wal_disk_out" = "wal_disk_darwin: persistent write/crash/recover OK"

raft_out="$("$OUT_DIR/raft_darwin")"
echo "raft_darwin stdout: $raft_out"
test "$raft_out" = "raft_darwin: election/log/commit safety OK"

os_alloc_out="$("$OUT_DIR/os_alloc_darwin")"
echo "os_alloc_darwin stdout: $os_alloc_out"
test "$os_alloc_out" = "os_alloc_darwin: alloc/free/conservation OK"

os_sched_out="$("$OUT_DIR/os_sched_darwin")"
echo "os_sched_darwin stdout: $os_sched_out"
test "$os_sched_out" = "os_sched_darwin: rr/block/wake/conservation OK"

ringbuf_out="$("$OUT_DIR/ringbuf_darwin")"
echo "ringbuf_darwin stdout: $ringbuf_out"
test "$ringbuf_out" = "ringbuf_darwin: fifo/wrap/full/empty OK"

lru_out="$("$OUT_DIR/lru_darwin")"
echo "lru_darwin stdout: $lru_out"
test "$lru_out" = "lru_darwin: mru/evict/bounds OK"

lock_out="$("$OUT_DIR/lock_darwin")"
echo "lock_darwin stdout: $lock_out"
test "$lock_out" = "lock_darwin: s/x mutex/compat/release OK"

gc_out="$("$OUT_DIR/group_commit_darwin")"
echo "group_commit_darwin stdout: $gc_out"
test "$gc_out" = "group_commit_darwin: lsn/batch/flush OK"

cp_out="$("$OUT_DIR/checkpoint_darwin")"
echo "checkpoint_darwin stdout: $cp_out"
test "$cp_out" = "checkpoint_darwin: advance/truncate/safe OK"

e2e_out="$("$OUT_DIR/db_e2e_darwin")"
echo "db_e2e_darwin stdout: $e2e_out"
test "$e2e_out" = "db_e2e_darwin: memtable/bloom/crc32c/mvcc/lru/cp OK"

heap_out="$("$OUT_DIR/heap_darwin")"
echo "heap_darwin stdout: $heap_out"
test "$heap_out" = "heap_darwin: malloc/write/crc32c/free OK"

heap_wal_out="$("$OUT_DIR/heap_wal_darwin")"
echo "heap_wal_darwin stdout: $heap_wal_out"
test "$heap_wal_out" = "heap_wal_darwin: malloc/wal/disk/recover/free OK"

vfs_out="$("$OUT_DIR/vfs_darwin")"
echo "vfs_darwin stdout: $vfs_out"
test "$vfs_out" = "vfs_darwin: create/lookup/write/unlink OK"

ipc_out="$("$OUT_DIR/ipc_darwin")"
echo "ipc_darwin stdout: $ipc_out"
test "$ipc_out" = "ipc_darwin: cap/fifo/bounded OK"

pt_out="$("$OUT_DIR/pagetable_darwin")"
echo "pagetable_darwin stdout: $pt_out"
test "$pt_out" = "pagetable_darwin: map/translate/unmap/wx OK"

rl_out="$("$OUT_DIR/ratelimit_darwin")"
echo "ratelimit_darwin stdout: $rl_out"
test "$rl_out" = "ratelimit_darwin: refill/take/cap OK"

q_out="$("$OUT_DIR/quorum_darwin")"
echo "quorum_darwin stdout: $q_out"
test "$q_out" = "quorum_darwin: intersect/latest/mono OK"

set +e
"$OUT_DIR/arith_darwin"
arith_rc=$?
"$OUT_DIR/fib_darwin"
fib_rc=$?
"$OUT_DIR/bench_crc32c_darwin"
bench_rc=$?
set -e

echo "arith_darwin exit: $arith_rc"
echo "fib_darwin exit: $fib_rc"
echo "bench_crc32c_darwin exit: $bench_rc"

test "$arith_rc" -eq 42
test "$fib_rc" -eq 55
test "$bench_rc" -eq 0

echo "PASS: all 30 arm64-darwin binaries linked and verified natively."
