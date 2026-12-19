-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Demo
import Arm64.BareMetal
import Arm64.MachO

open Arm64
open Arm64.Demo

/-- Parses postfix integer expression tokens into `Expr`. -/
def parseExpr : List Expr → List String → Option Expr
  | [e], [] => some e
  | a :: stack, "neg" :: rest => parseExpr (.neg a :: stack) rest
  | b :: a :: stack, "add" :: rest => parseExpr (.add a b :: stack) rest
  | b :: a :: stack, "sub" :: rest => parseExpr (.sub a b :: stack) rest
  | b :: a :: stack, "mul" :: rest => parseExpr (.mul a b :: stack) rest
  | stack, word :: rest => do
    let n ← word.toInt?
    let u := UInt64.ofNat (Int.toNat (n % (2 ^ 64 : Int)))
    parseExpr (.const u :: stack) rest
  | _, [] => none

private inductive RunMode where
  | emitElf
  | emitMachO
  | runModel
  | batchFuzz (dir : System.FilePath)
  | bareMetal

private structure CliArgs where
  mode : RunMode := .emitElf
  output : Option System.FilePath := none
  tokens : List String := []

private def parseCli : List String → Option CliArgs
  | [] => some {}
  | "--output" :: path :: rest | "-o" :: path :: rest => do
    let parsed ← parseCli rest
    some { parsed with output := some path }
  | "--output" :: [] | "-o" :: [] => none
  | "--run-model" :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .runModel }
  | "--batch-fuzz" :: dir :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .batchFuzz dir }
  | "--batch-fuzz" :: [] => none
  | "--bare-metal" :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .bareMetal }
  | "--macho" :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitMachO }
  | tok :: rest => do
    let parsed ← parseCli rest
    some { parsed with tokens := tok :: parsed.tokens }

private def fitsBool (e : Expr) : Bool :=
  16 * e.stackSlots ≤ INIT_SP.toNat &&
  ENTRY_VADDR.toNat + 4 * (compile e).length ≤ INIT_SP.toNat - 16 * e.stackSlots

private def evalViaModel (e : Expr) : UInt64 × UInt64 × UInt8 × Bool :=
  let s' := Arm64.run (compileSteps e) (initialState e)
  (e.eval, s'.getReg X0, s'.exitCode, s'.halted)

private def splitTokens (toks : List String) : List String :=
  match toks with
  | [single] => single.splitOn " " |>.filter (!·.isEmpty)
  | many => many

def main (args : List String) : IO UInt32 := do
  let some cli := parseCli args
    | IO.eprintln "usage: arm64-compile [--output <file>] [--macho | --run-model | --batch-fuzz <dir> | --bare-metal] EXPRESSION..."
      return 1
  match cli.mode with
  | .bareMetal =>
    let bytes := Arm64.BareMetal.helloUartFlatBin
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .batchFuzz dir =>
    let stdin ← IO.getStdin
    let raw ← stdin.readToEnd
    let lines := raw.splitOn "\n" |>.filter (fun l => !l.trimAscii.isEmpty)
    for line in lines do
      let parts := line.splitOn "\t"
      match parts with
      | [name, exprStr] =>
        let toks := exprStr.splitOn " " |>.filter (!·.isEmpty)
        let some e := parseExpr [] toks
          | IO.eprintln s!"parse error on {name}: {exprStr}"
            return 1
        unless fitsBool e do
          IO.eprintln s!"bounds error on {name}"
          return 1
        let (ev, mx0, mex, mhalt) := evalViaModel e
        IO.FS.writeBinFile (dir / name) (executable e)
        IO.println s!"{name}\t{ev}\t{mx0}\t{mex}\t{mhalt}"
      | _ =>
        IO.eprintln s!"malformed batch line: {line}"
        return 1
    return 0
  | .runModel =>
    let toks := splitTokens cli.tokens
    let some e := parseExpr [] toks
      | IO.eprintln "usage: arm64-compile --run-model EXPRESSION..."
        return 1
    unless fitsBool e do
      IO.eprintln "The expression exceeds the verified code/stack memory bound."
      return 1
    let (ev, mx0, mex, mhalt) := evalViaModel e
    IO.println s!"eval={ev} model_x0={mx0} model_exit={mex} halted={mhalt}"
    return 0
  | .emitMachO =>
    let toks := splitTokens cli.tokens
    let some e := parseExpr [] toks
      | IO.eprintln "usage: arm64-compile --macho [--output <file.o>] EXPRESSION...\n\
          EXPRESSION is in postfix, e.g.: 1 2 add 7 mul\n\
          Supported operators: add, sub, mul, neg"
        return 1
    let bytes := Arm64.MachO.machoObject e
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitElf =>
    let toks := splitTokens cli.tokens
    let some e := parseExpr [] toks
      | IO.eprintln "usage: arm64-compile [--output <file>] EXPRESSION...\n\
          EXPRESSION is in postfix, e.g.: 1 2 add 7 mul\n\
          Supported operators: add, sub, mul, neg"
        return 1
    unless fitsBool e do
      IO.eprintln "The expression exceeds the verified code/stack memory bound."
      return 1
    let bytes := executable e
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
