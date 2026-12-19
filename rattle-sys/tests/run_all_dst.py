#!/usr/bin/env python3
"""Master DST runner for all 18 verified crates in rattle-sys."""

import os
import re
import subprocess
import sys
import time
from pathlib import Path

SUITES = [
    ("wal", "wal/tests/crash_test.py", "bazel-bin/wal/cli/wal_cli"),
    ("kv", "kv/tests/dst_test.py", "bazel-bin/kv/cli/kv_cli"),
    ("tx", "tx/tests/bank_dst.py", "bazel-bin/tx/cli/tx_cli"),
    ("page", "page/tests/page_dst.py", "bazel-bin/page/cli/page_cli"),
    ("btree", "btree/tests/btree_dst.py", "bazel-bin/btree/cli/btree_cli"),
    ("lsm", "lsm/tests/lsm_dst.py", "bazel-bin/lsm/cli/lsm_cli"),
    ("bloom", "bloom/tests/bloom_dst.py", "bazel-bin/bloom/cli/bloom_cli"),
    ("manifest", "manifest/tests/manifest_dst.py", "bazel-bin/manifest/cli/manifest_cli"),
    ("mvcc", "mvcc/tests/mvcc_dst.py", "bazel-bin/mvcc/cli/mvcc_cli"),
    ("db", "db/tests/db_dst.py", "bazel-bin/db/cli/db_cli"),
    ("raft", "raft/tests/raft_dst.py", "bazel-bin/raft/cli/raft_cli"),
    ("os_alloc", "os_alloc/tests/alloc_dst.py", "bazel-bin/os_alloc/cli/os_alloc_cli"),
    ("os_sched", "os_sched/tests/sched_dst.py", "bazel-bin/os_sched/cli/os_sched_cli"),
    ("ringbuf", "ringbuf/tests/ringbuf_dst.py", "bazel-bin/ringbuf/cli/ringbuf_cli"),
    ("lru", "lru/tests/lru_dst.py", "bazel-bin/lru/cli/lru_cli"),
    ("lock", "lock/tests/lock_dst.py", "bazel-bin/lock/cli/lock_cli"),
    ("wal_group", "wal_group/tests/wal_group_dst.py", "bazel-bin/wal_group/cli/wal_group_cli"),
    ("checkpoint", "checkpoint/tests/checkpoint_dst.py", "bazel-bin/checkpoint/cli/checkpoint_cli"),
    ("heap", "heap/tests/heap_dst.py", "bazel-bin/heap/cli/heap_cli"),
    ("cow", "cow/tests/cow_dst.py", "bazel-bin/cow/cli/cow_cli"),
    ("lamport", "lamport/tests/lamport_dst.py", "bazel-bin/lamport/cli/lamport_cli"),
    ("vfs", "vfs/tests/vfs_dst.py", "bazel-bin/vfs/cli/vfs_cli"),
    ("ipc", "ipc/tests/ipc_dst.py", "bazel-bin/ipc/cli/ipc_cli"),
    ("pagetable", "pagetable/tests/pagetable_dst.py", "bazel-bin/pagetable/cli/pagetable_cli"),
    ("ratelimit", "ratelimit/tests/ratelimit_dst.py", "bazel-bin/ratelimit/cli/ratelimit_cli"),
    ("quorum", "quorum/tests/quorum_dst.py", "bazel-bin/quorum/cli/quorum_cli"),
]

STEP_RE = re.compile(r"(\d+)\s+steps?\b", re.IGNORECASE)


def extract_steps(text: str) -> int:
    m = STEP_RE.search(text)
    return int(m.group(1)) if m else 0


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    os.chdir(root)

    passed = 0
    failed = 0
    total_steps = 0
    total_elapsed = 0.0

    print(f"{'SUITE':<12} {'STATUS':<6} {'TIME':>7} {'STEPS':>7}  OUTPUT")
    print("-" * 96)

    for name, script_rel, bin_rel in SUITES:
        script_path = root / script_rel
        bin_path = root / bin_rel
        if not script_path.is_file():
            print(f"{name:<12} {'FAIL':<6} {'0.00s':>7} {'0':>7}  missing script: {script_rel}")
            failed += 1
            continue
        if not bin_path.is_file():
            print(f"{name:<12} {'FAIL':<6} {'0.00s':>7} {'0':>7}  missing binary: {bin_rel}")
            failed += 1
            continue

        t0 = time.monotonic()
        proc = subprocess.run(
            [sys.executable, str(script_path), str(bin_path)],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        elapsed = time.monotonic() - t0
        total_elapsed += elapsed

        lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
        summary = lines[-1] if lines else "(no output)"
        steps = extract_steps(proc.stdout)
        total_steps += steps

        if proc.returncode == 0:
            passed += 1
            status = "PASS"
        else:
            failed += 1
            status = "FAIL"

        print(f"{name:<12} {status:<6} {elapsed:6.2f}s {steps:>7}  {summary}")
        if proc.returncode != 0:
            for ln in lines[:-1]:
                print(f"    | {ln}")

    print("-" * 96)
    print(
        f"SUMMARY: {passed}/{len(SUITES)} passed, {failed} failed, "
        f"{total_steps} reported DST steps, {total_elapsed:.2f}s total"
    )
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
