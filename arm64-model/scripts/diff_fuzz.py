#!/usr/bin/env python3
"""100-case hardware differential fuzzer for the verified Arm64 compiler.

Compares:
  1. Independent Python reference evaluation (mod 2^64)
  2. Lean 4 Expr.eval + formal Arm64.run over encoded 32-bit machine bytes (mod 2^64 and mod 256)
  3. Native Apple Silicon execution inside one batched linux/arm64 Docker container (mod 256 exit code)
"""

from __future__ import annotations

import pathlib
import random
import subprocess
import sys
import tempfile
import time

MASK64 = (1 << 64) - 1
ROOT = pathlib.Path(__file__).resolve().parent.parent
BIN = ROOT / ".lake" / "build" / "bin" / "arm64-compile"


def gen_expr(rng: random.Random, depth: int):
    if depth <= 0 or (depth < 6 and rng.random() < 0.35):
        bucket = rng.randrange(5)
        if bucket == 0:
            val = rng.choice([0, 1, 2, 7, 42, 127, 128, 255, 256, 65535, 65536])
        elif bucket == 1:
            val = rng.choice([
                (1 << 32) - 1,
                1 << 32,
                (1 << 63) - 1,
                1 << 63,
                (1 << 64) - 1,
                (1 << 64) - 2,
            ])
        else:
            val = rng.getrandbits(64)
        return ("const", val)

    op = rng.choice(["add", "sub", "mul", "neg"])
    if op == "neg":
        return ("neg", gen_expr(rng, depth - 1))
    return (op, gen_expr(rng, depth - 1), gen_expr(rng, depth - 1))


def eval_py(expr) -> int:
    tag = expr[0]
    if tag == "const":
        return expr[1] & MASK64
    if tag == "neg":
        return (-eval_py(expr[1])) & MASK64
    if tag == "add":
        return (eval_py(expr[1]) + eval_py(expr[2])) & MASK64
    if tag == "sub":
        return (eval_py(expr[1]) - eval_py(expr[2])) & MASK64
    if tag == "mul":
        return (eval_py(expr[1]) * eval_py(expr[2])) & MASK64
    raise ValueError(f"unknown op: {tag}")


def to_postfix(expr) -> str:
    tag = expr[0]
    if tag == "const":
        return str(expr[1])
    if tag == "neg":
        return f"{to_postfix(expr[1])} neg"
    return f"{to_postfix(expr[1])} {to_postfix(expr[2])} {tag}"


def expr_depth(expr) -> int:
    if expr[0] == "const":
        return 0
    if expr[0] == "neg":
        return 1 + expr_depth(expr[1])
    return 1 + max(expr_depth(expr[1]), expr_depth(expr[2]))


def build_edge_cases():
    return [
        ("const", 0),
        ("const", 255),
        ("const", 256),
        ("sub", ("const", 0), ("const", 1)),
        ("add", ("const", MASK64), ("const", 1)),
        ("mul", ("const", 1 << 32), ("const", 1 << 32)),
        ("mul", ("const", (1 << 32) - 1), ("const", (1 << 32) - 1)),
        ("neg", ("const", 0)),
        ("neg", ("const", 1 << 63)),
        ("neg", ("const", 5)),
        ("mul", ("add", ("const", 1), ("const", 2)), ("const", 7)),
        ("sub", ("mul", ("const", 7), ("const", 7)), ("const", 7)),
    ]


def main() -> int:
    if not BIN.exists():
        print(f"Missing binary: {BIN} (run `lake build` first)", file=sys.stderr)
        return 1

    rng = random.Random(20261218)
    cases = build_edge_cases()
    while len(cases) < 100:
        max_d = rng.randint(1, 6)
        cases.append(gen_expr(rng, max_d))

    assert len(cases) == 100
    t0 = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="arm64-fuzz-") as tmp:
        tmp_path = pathlib.Path(tmp)
        batch_lines = []
        expected = {}
        depths = []
        for idx, expr in enumerate(cases):
            name = f"case_{idx:03d}"
            postfix = to_postfix(expr)
            py_val = eval_py(expr)
            expected[name] = (py_val, py_val & 0xFF, postfix)
            depths.append(expr_depth(expr))
            batch_lines.append(f"{name}\t{postfix}")

        lean_res = subprocess.run(
            [str(BIN), "--batch-fuzz", str(tmp_path)],
            input="\n".join(batch_lines) + "\n",
            text=True,
            capture_output=True,
            timeout=30,
            check=False,
        )
        if lean_res.returncode != 0:
            print("Lean --batch-fuzz failed:", lean_res.stderr, file=sys.stderr)
            return 1

        model_rows = {}
        for line in lean_res.stdout.strip().splitlines():
            name, ev_s, mx0_s, mex_s, mhalt_s = line.split("\t")
            model_rows[name] = (int(ev_s), int(mx0_s), int(mex_s), mhalt_s)

        if len(model_rows) != 100:
            print(f"Expected 100 model outputs, got {len(model_rows)}", file=sys.stderr)
            return 1

        shell_script = (
            "chmod +x /work/case_* && "
            "for f in /work/case_*; do "
            "\"$f\"; echo \"$(basename \"$f\")\t$?\"; "
            "done"
        )
        docker_res = subprocess.run(
            [
                "docker",
                "run",
                "--rm",
                "--platform",
                "linux/arm64",
                "-v",
                f"{tmp_path}:/work",
                "rattle-arm64-as:latest",
                "sh",
                "-c",
                shell_script,
            ],
            text=True,
            capture_output=True,
            timeout=30,
            check=False,
        )
        if docker_res.returncode != 0:
            print("Docker ARM64 execution failed:", docker_res.stderr, file=sys.stderr)
            return 1

        hw_rows = {}
        for line in docker_res.stdout.strip().splitlines():
            name, hw_exit_s = line.split("\t")
            hw_rows[name] = int(hw_exit_s)

        if len(hw_rows) != 100:
            print(f"Expected 100 hardware outputs, got {len(hw_rows)}", file=sys.stderr)
            return 1

        mismatches = []
        for idx in range(100):
            name = f"case_{idx:03d}"
            py_val, py_exit, postfix = expected[name]
            lean_ev, lean_x0, lean_exit, lean_halted = model_rows[name]
            hw_exit = hw_rows[name]
            if not (
                lean_halted == "true"
                and py_val == lean_ev == lean_x0
                and py_exit == lean_exit == hw_exit
            ):
                mismatches.append((name, postfix, py_val, lean_ev, lean_x0, lean_exit, hw_exit, lean_halted))

        elapsed = time.monotonic() - t0
        if mismatches:
            print(f"FAILED: {len(mismatches)}/100 mismatches:", file=sys.stderr)
            for m in mismatches[:5]:
                print(" ", m, file=sys.stderr)
            return 1

        print(
            f"PASS: 100/100 exact matches in {elapsed:.2f}s "
            f"(depth min={min(depths)} max={max(depths)}; "
            f"64-bit Expr.eval == Arm64.run X0: 100/100; "
            f"mod-256 exitCode == Apple Silicon linux/arm64 hardware: 100/100)"
        )
        return 0


if __name__ == "__main__":
    raise SystemExit(main())
