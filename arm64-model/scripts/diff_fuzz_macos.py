#!/usr/bin/env python3
"""400-case native macOS Apple Silicon differential fuzzer (zero Docker, zero VM).

Tests 190 nested Expr programs (depth <= 6, 64-bit wrapping edge cases),
80 randomized Imp loop/branch programs (sum, fib, max, countdown),
80 randomized bitwise/shift/udiv programs, and 50 BSearch hit/miss queries,
asserting exact 400/400 agreement across:
  1. Lean evaluator (Expr.eval / Imp.evalProg / BSearch.bsearchRef)
  2. Lean ARM64 operational model (Arm64.run for Expr)
  3. Natively linked & executed macOS ARM64 Mach-O binaries (/usr/bin/ld -lSystem)
"""

from __future__ import annotations

import concurrent.futures
import os
import random
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake" / "build" / "bin" / "arm64-compile"
U64_MAX = (1 << 64) - 1

EDGE_CONSTS = [
    0,
    1,
    2,
    7,
    42,
    127,
    128,
    255,
    256,
    0x7FFF,
    0xFFFF,
    0x10000,
    0x7FFFFFFF,
    0xFFFFFFFF,
    0x100000000,
    (1 << 63) - 1,
    1 << 63,
    U64_MAX - 1,
    U64_MAX,
]


def find_lake() -> str:
    lake = shutil.which("lake")
    if lake:
        return lake
    fallback = Path.home() / ".elan" / "bin" / "lake"
    if fallback.is_file():
        return str(fallback)
    raise FileNotFoundError("lake not found in PATH or ~/.elan/bin/lake")


def gen_expr(rng: random.Random, max_depth: int) -> str:
    if max_depth <= 0 or rng.random() < 0.25:
        if rng.random() < 0.45:
            return str(rng.choice(EDGE_CONSTS))
        return str(rng.randint(0, U64_MAX))
    op = rng.choice(["add", "sub", "mul", "neg"])
    if op == "neg":
        return f"{gen_expr(rng, max_depth - 1)} neg"
    left = gen_expr(rng, max_depth - 1)
    right = gen_expr(rng, max_depth - 1)
    return f"{left} {right} {op}"


def gen_cases(seed: int = 20261218) -> list[tuple[str, str, str]]:
    rng = random.Random(seed)
    cases: list[tuple[str, str, str]] = []

    # 190 expression cases (8 fixed edge cases + 182 random nested depth <= 6)
    fixed_exprs = [
        "0",
        f"{U64_MAX} 1 add",
        "0 1 sub",
        f"{1 << 63} 2 mul",
        f"{U64_MAX} neg",
        f"{1 << 63} neg",
        "1 2 add 3 4 add mul 5 6 add 7 8 add mul add neg",
        f"{U64_MAX} {U64_MAX} mul {U64_MAX} add",
    ]
    for i, expr_str in enumerate(fixed_exprs):
        cases.append(("expr", f"expr_edge_{i:02d}", expr_str))
    for i in range(190 - len(fixed_exprs)):
        depth = rng.randint(1, 6)
        cases.append(("expr", f"expr_rand_{i:03d}", gen_expr(rng, depth)))

    # 80 Imp control-flow cases (sum, fib, max, countdown)
    for i in range(20):
        n = rng.randint(0, 60)
        cases.append(("imp", f"imp_sum_{i:02d}", f"sum {n}"))
    for i in range(20):
        n = rng.randint(0, 40)
        cases.append(("imp", f"imp_fib_{i:02d}", f"fib {n}"))
    for i in range(20):
        a = rng.randint(0, U64_MAX)
        b = rng.randint(0, U64_MAX)
        cases.append(("imp", f"imp_max_{i:02d}", f"max {a} {b}"))
    for i in range(20):
        n = rng.randint(0, 80)
        cases.append(("imp", f"imp_countdown_{i:02d}", f"countdown {n}"))

    # 80 bitwise/shift/udiv cases (and, orr, eor, lsl, lsr, udiv including div-by-zero)
    bw_ops = ["and", "orr", "eor", "lsl", "lsr", "udiv"]
    cases.append(("bw", "bw_udiv_zero", f"udiv {U64_MAX} 0"))
    cases.append(("bw", "bw_udiv_one", f"udiv 123456789 1"))
    for i in range(78):
        op = bw_ops[i % len(bw_ops)]
        a = rng.choice(EDGE_CONSTS) if rng.random() < 0.35 else rng.randint(0, U64_MAX)
        if op in ("lsl", "lsr"):
            b = rng.randint(0, 63)
        elif op == "udiv":
            b = 0 if rng.random() < 0.1 else (rng.choice(EDGE_CONSTS) if rng.random() < 0.35 else rng.randint(1, U64_MAX))
        else:
            b = rng.choice(EDGE_CONSTS) if rng.random() < 0.35 else rng.randint(0, U64_MAX)
        cases.append(("bw", f"bw_{op}_{i:02d}", f"{op} {a} {b}"))

    # 50 BSearch cases (all 8 exact hits + boundary misses + random hits/misses)
    table = [5, 12, 19, 27, 34, 48, 61, 75]
    bs_fixed = table + [0, 4, 6, 11, 26, 28, 74, 76, 255, U64_MAX]
    for i, target in enumerate(bs_fixed):
        cases.append(("bsearch", f"bs_edge_{i:02d}", str(target)))
    for i in range(50 - len(bs_fixed)):
        target = rng.choice(table) if rng.random() < 0.45 else rng.randint(0, 100)
        cases.append(("bsearch", f"bs_rand_{i:02d}", str(target)))

    assert len(cases) == 400
    return cases


def link_and_run(args: tuple[str, str, str, int, int, str, Path]) -> tuple[str, str, int, int, str | None]:
    kind, name, ev, mx0, mex, sdk_root, workdir = args
    obj = workdir / f"{name}.o"
    exe = workdir / name
    link_res = subprocess.run(
        [
            "/usr/bin/ld",
            "-arch", "arm64",
            "-lSystem",
            "-syslibroot", sdk_root,
            "-platform_version", "macos", "15.0", "15.0",
            "-o", str(exe),
            str(obj),
        ],
        capture_output=True,
        text=True,
        check=False,
    )
    if link_res.returncode != 0:
        return kind, name, mex, -1, f"ld failed: {link_res.stderr.strip()}"
    run_res = subprocess.run([str(exe)], capture_output=True, check=False)
    actual = run_res.returncode
    if actual != mex:
        return kind, name, mex, actual, f"exit mismatch: eval={ev} model_x0={mx0} expected={mex} actual={actual}"
    return kind, name, mex, actual, None


def main() -> int:
    t0 = time.monotonic()
    lake = find_lake()
    build_res = subprocess.run([lake, "build", "arm64-compile"], cwd=ROOT, check=False)
    if build_res.returncode != 0:
        return build_res.returncode

    sdk_root = subprocess.check_output(["xcrun", "--show-sdk-path"], text=True).strip()
    cases = gen_cases()

    with tempfile.TemporaryDirectory(prefix="arm64_diff_fuzz_macos_") as tmp:
        workdir = Path(tmp)
        stdin_data = "\n".join(f"{kind}\t{name}\t{spec}" for kind, name, spec in cases) + "\n"
        gen_res = subprocess.run(
            [str(BIN), "--batch-macho", str(workdir)],
            input=stdin_data,
            capture_output=True,
            text=True,
            check=False,
        )
        if gen_res.returncode != 0:
            sys.stderr.write(gen_res.stderr)
            return gen_res.returncode

        jobs = []
        expr_count = 0
        imp_count = 0
        bw_count = 0
        bs_count = 0
        for line in gen_res.stdout.splitlines():
            if not line.strip():
                continue
            kind, name, ev_s, mx0_s, mex_s, halt_s = line.split("\t")
            if ev_s != mx0_s or halt_s != "true":
                print(f"FAIL [{kind}:{name}] Lean model mismatch: {line}", file=sys.stderr)
                return 1
            if int(ev_s) & 255 != int(mex_s):
                print(f"FAIL [{kind}:{name}] exit byte mismatch: {line}", file=sys.stderr)
                return 1
            if kind == "expr":
                expr_count += 1
            elif kind == "imp":
                imp_count += 1
            elif kind == "bw":
                bw_count += 1
            else:
                bs_count += 1
            jobs.append((kind, name, ev_s, int(mx0_s), int(mex_s), sdk_root, workdir))

        if len(jobs) != len(cases):
            print(f"FAIL: expected {len(cases)} batch rows, got {len(jobs)}", file=sys.stderr)
            return 1

        max_workers = min(8, os.cpu_count() or 4)
        failures = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=max_workers) as pool:
            for kind, name, _mex, _actual, err in pool.map(link_and_run, jobs):
                if err is not None:
                    failures.append(f"{kind}:{name}: {err}")

        elapsed = time.monotonic() - t0
        if failures:
            for msg in failures[:10]:
                print(f"FAIL [{msg}]", file=sys.stderr)
            print(f"FAILED: {len(failures)}/{len(cases)} mismatches", file=sys.stderr)
            return 1

        print(
            f"PASS: {len(jobs)}/{len(cases)} exact matches on native Apple Silicon "
            f"(expr={expr_count}, imp={imp_count}, bw={bw_count}, bsearch={bs_count}) in {elapsed:.2f}s (zero Docker, zero VM)"
        )
        return 0


if __name__ == "__main__":
    raise SystemExit(main())
