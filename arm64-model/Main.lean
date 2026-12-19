-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Demo
import Arm64.BareMetal
import Arm64.MachO
import Arm64.Imp
import Arm64.DarwinAbi
import Arm64.Bitwise
import Arm64.MultiFunc
import Arm64.BSearch
import Arm64.DataSection
import Arm64.BareKernel
import Arm64.RingBuf
import Arm64.LruCache
import Arm64.LockMgr
import Arm64.GroupCommit
import Arm64.Checkpoint
import Arm64.IpcCap
import Arm64.PageTable
import Arm64.RateLimit
import Arm64.Quorum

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
  | emitImp (progName : String)
  | emitDarwinHello
  | emitBitwise (progName : String)
  | emitMultiFunc
  | emitBSearch (target : UInt64)
  | emitDataDemo (variant : String)
  | emitRingBuf (variant : String)
  | emitLru (variant : String)
  | emitLock (variant : String)
  | emitGroupCommit (variant : String)
  | emitCheckpoint (variant : String)
  | emitIpc (variant : String)
  | emitPageTable (variant : String)
  | emitRateLimit (variant : String)
  | emitQuorum (variant : String)
  | runModel
  | batchFuzz (dir : System.FilePath)
  | batchMachO (dir : System.FilePath)
  | bareMetal
  | bareMetalFib
  | bareKernel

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
  | "--batch-macho" :: dir :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .batchMachO dir }
  | "--batch-macho" :: [] => none
  | "--bare-metal" :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .bareMetal }
  | "--bare-metal-fib" :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .bareMetalFib }
  | "--bare-kernel" :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .bareKernel }
  | "--macho" :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitMachO }
  | "--imp" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitImp name }
  | "--imp" :: [] => none
  | "--darwin-hello" :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitDarwinHello }
  | "--bitwise" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitBitwise name }
  | "--bitwise" :: [] => none
  | "--multi-func" :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitMultiFunc }
  | "--bsearch" :: tStr :: rest => do
    let n ← tStr.toNat?
    let parsed ← parseCli rest
    some { parsed with mode := .emitBSearch (UInt64.ofNat n) }
  | "--bsearch" :: [] => none
  | "--data-demo" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitDataDemo name }
  | "--data-demo" :: [] => none
  | "--ringbuf" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitRingBuf name }
  | "--ringbuf" :: [] => none
  | "--lru" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitLru name }
  | "--lru" :: [] => none
  | "--lock" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitLock name }
  | "--lock" :: [] => none
  | "--group-commit" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitGroupCommit name }
  | "--group-commit" :: [] => none
  | "--checkpoint" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitCheckpoint name }
  | "--checkpoint" :: [] => none
  | "--ipc" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitIpc name }
  | "--ipc" :: [] => none
  | "--pagetable" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitPageTable name }
  | "--pagetable" :: [] => none
  | "--ratelimit" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitRateLimit name }
  | "--ratelimit" :: [] => none
  | "--quorum" :: name :: rest => do
    let parsed ← parseCli rest
    some { parsed with mode := .emitQuorum name }
  | "--quorum" :: [] => none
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
    | IO.eprintln "usage: arm64-compile [--output <file>] [--macho | --imp <name> | --darwin-hello | --bitwise <name> | --multi-func | --bsearch <target> | --run-model | --batch-fuzz <dir> | --batch-macho <dir> | --bare-metal | --bare-metal-fib] EXPRESSION..."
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
  | .bareMetalFib =>
    let bytes := Arm64.BareMetal.fibUartFlatBin
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .bareKernel =>
    let bytes := Arm64.BareKernel.kernelFlatBin
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .batchMachO dir =>
    let stdin ← IO.getStdin
    let raw ← stdin.readToEnd
    let lines := raw.splitOn "\n" |>.filter (fun l => !l.trimAscii.isEmpty)
    for line in lines do
      let parts := line.splitOn "\t"
      match parts with
      | ["expr", name, exprStr] =>
        let toks := exprStr.splitOn " " |>.filter (!·.isEmpty)
        let some e := parseExpr [] toks
          | IO.eprintln s!"parse error on {name}: {exprStr}"
            return 1
        unless fitsBool e do
          IO.eprintln s!"bounds error on {name}"
          return 1
        let (ev, mx0, mex, mhalt) := evalViaModel e
        IO.FS.writeBinFile (dir / s!"{name}.o") (Arm64.MachO.machoObject e)
        IO.println s!"expr\t{name}\t{ev}\t{mx0}\t{mex}\t{mhalt}"
      | ["imp", name, specStr] =>
        let toks := specStr.splitOn " " |>.filter (!·.isEmpty)
        let parseU64 (s : String) : Option UInt64 := s.toNat?.map UInt64.ofNat
        let parsedImp : Option (Arm64.Imp.Stmt × Arm64.Imp.Var) := match toks with
          | ["sum", nStr] => (parseU64 nStr).map (fun n => (Arm64.Imp.sumProg n, (1 : Arm64.Imp.Var)))
          | ["fib", nStr] => (parseU64 nStr).map (fun n => (Arm64.Imp.fibProg n, (0 : Arm64.Imp.Var)))
          | ["max", aStr, bStr] => do
            let a ← parseU64 aStr
            let b ← parseU64 bStr
            some (Arm64.Imp.maxProg a b, (2 : Arm64.Imp.Var))
          | ["countdown", nStr] => (parseU64 nStr).map (fun n => (Arm64.Imp.countdownProg n, (1 : Arm64.Imp.Var)))
          | _ => none
        let some (stmt, retVar) := parsedImp
          | IO.eprintln s!"parse error on imp {name}: {specStr}"
            return 1
        let some ev := Arm64.Imp.evalProg stmt retVar 2000
          | IO.eprintln s!"fuel exhausted on imp {name}: {specStr}"
            return 1
        IO.FS.writeBinFile (dir / s!"{name}.o") (Arm64.Imp.impMachOObject stmt retVar)
        IO.println s!"imp\t{name}\t{ev}\t{ev}\t{ev.toUInt8}\ttrue"
      | ["bw", name, specStr] =>
        let toks := specStr.splitOn " " |>.filter (!·.isEmpty)
        let parseU64 (s : String) : Option UInt64 := s.toNat?.map UInt64.ofNat
        let parsedBw : Option (ByteArray × UInt64) := match toks with
          | [op, aStr, bStr] => do
            let a ← parseU64 aStr
            let b ← parseU64 bStr
            Arm64.Bitwise.emitBitwiseCaseMachO op a b
          | _ => none
        let some (objBytes, ev) := parsedBw
          | IO.eprintln s!"parse error on bw {name}: {specStr}"
            return 1
        IO.FS.writeBinFile (dir / s!"{name}.o") objBytes
        IO.println s!"bw\t{name}\t{ev}\t{ev}\t{ev.toUInt8}\ttrue"
      | ["bsearch", name, tStr] =>
        let some n := tStr.toNat?
          | IO.eprintln s!"parse error on bsearch {name}: {tStr}"
            return 1
        let target := UInt64.ofNat n
        let ev := Arm64.BSearch.bsearchRef target
        IO.FS.writeBinFile (dir / s!"{name}.o") (Arm64.BSearch.bsearchMachO target)
        IO.println s!"bsearch\t{name}\t{ev}\t{ev}\t{ev.toUInt8}\ttrue"
      | _ =>
        IO.eprintln s!"malformed batch-macho line: {line}"
        return 1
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
  | .emitBSearch target =>
    let bytes := Arm64.BSearch.bsearchMachO target
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitDataDemo variant =>
    let selected : Option ByteArray := match variant with
      | "basic" => some Arm64.DataSection.dataDemoMachO
      | "loop"  => some Arm64.DataSection.dataLoopMachO
      | _       => none
    let some bytes := selected
      | IO.eprintln s!"unknown --data-demo variant '{variant}' (expected: basic, loop)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitRingBuf variant =>
    let selected : Option ByteArray := match variant with
      | "fifo" => some Arm64.RingBuf.rbFifoMachO
      | "wrap" => some Arm64.RingBuf.rbWrapMachO
      | _      => none
    let some bytes := selected
      | IO.eprintln s!"unknown --ringbuf variant '{variant}' (expected: fifo, wrap)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitLru variant =>
    let selected : Option ByteArray := match variant with
      | "hit"   => some Arm64.LruCache.lruHitMachO
      | "evict" => some Arm64.LruCache.lruEvictMachO
      | _       => none
    let some bytes := selected
      | IO.eprintln s!"unknown --lru variant '{variant}' (expected: hit, evict)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitLock variant =>
    let selected : Option ByteArray := match variant with
      | "shared"   => some Arm64.LockMgr.lockSharedMachO
      | "conflict" => some Arm64.LockMgr.lockConflictMachO
      | _          => none
    let some bytes := selected
      | IO.eprintln s!"unknown --lock variant '{variant}' (expected: shared, conflict)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitGroupCommit variant =>
    let selected : Option ByteArray := match variant with
      | "batch" => some Arm64.GroupCommit.gcBatchMachO
      | "empty" => some Arm64.GroupCommit.gcEmptyMachO
      | _       => none
    let some bytes := selected
      | IO.eprintln s!"unknown --group-commit variant '{variant}' (expected: batch, empty)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitCheckpoint variant =>
    let selected : Option ByteArray := match variant with
      | "advance"  => some Arm64.Checkpoint.cpAdvanceMachO
      | "truncate" => some Arm64.Checkpoint.cpTruncateMachO
      | _          => none
    let some bytes := selected
      | IO.eprintln s!"unknown --checkpoint variant '{variant}' (expected: advance, truncate)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitIpc variant =>
    let selected : Option ByteArray := match variant with
      | "allow" => some Arm64.IpcCap.ipcAllowMachO
      | "deny"  => some Arm64.IpcCap.ipcDenyMachO
      | _       => none
    let some bytes := selected
      | IO.eprintln s!"unknown --ipc variant '{variant}' (expected: allow, deny)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitPageTable variant =>
    let selected : Option ByteArray := match variant with
      | "map" => some Arm64.PageTable.ptMapMachO
      | "wx"  => some Arm64.PageTable.ptWxMachO
      | _     => none
    let some bytes := selected
      | IO.eprintln s!"unknown --pagetable variant '{variant}' (expected: map, wx)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitRateLimit variant =>
    let selected : Option ByteArray := match variant with
      | "allow" => some Arm64.RateLimit.tbAllowMachO
      | "clamp" => some Arm64.RateLimit.tbClampMachO
      | _       => none
    let some bytes := selected
      | IO.eprintln s!"unknown --ratelimit variant '{variant}' (expected: allow, clamp)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitQuorum variant =>
    let selected : Option ByteArray := match variant with
      | "latest"  => some Arm64.Quorum.quorumLatestMachO
      | "overlap" => some Arm64.Quorum.quorumOverlapMachO
      | _         => none
    let some bytes := selected
      | IO.eprintln s!"unknown --quorum variant '{variant}' (expected: latest, overlap)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitMultiFunc =>
    let bytes := Arm64.MultiFunc.multiFuncMachO
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitBitwise name =>
    let selected : Option ByteArray := match name with
      | "bitmix" => some Arm64.Bitwise.bitMixMachO
      | "udivzero" => some Arm64.Bitwise.udivZeroMachO
      | "crc32c" => some Arm64.Bitwise.crc32cCheckMachO
      | _ => none
    let some bytes := selected
      | IO.eprintln s!"unknown --bitwise program '{name}' (expected: bitmix, udivzero, crc32c)"
        return 1
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitDarwinHello =>
    let bytes := Arm64.DarwinAbi.helloCallerMachO
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
    return 0
  | .emitImp name =>
    let selected : Option (Arm64.Imp.Stmt × Arm64.Imp.Var) := match name with
      | "sum10" => some (Arm64.Imp.sumProg 10, (1 : Arm64.Imp.Var))
      | "sum20" => some (Arm64.Imp.sumProg 20, (1 : Arm64.Imp.Var))
      | "fib10" => some (Arm64.Imp.fibProg 10, (0 : Arm64.Imp.Var))
      | "fib12" => some (Arm64.Imp.fibProg 12, (0 : Arm64.Imp.Var))
      | "max" => some (Arm64.Imp.maxProg 17 42, (2 : Arm64.Imp.Var))
      | "countdown" => some (Arm64.Imp.countdownProg 10, (1 : Arm64.Imp.Var))
      | _ => none
    let some (stmt, retVar) := selected
      | IO.eprintln s!"unknown --imp program '{name}' (expected: sum10, sum20, fib10, fib12, max, countdown)"
        return 1
    let bytes := Arm64.Imp.impMachOObject stmt retVar
    match cli.output with
    | some path =>
      IO.FS.writeBinFile path bytes
    | none =>
      let out ← IO.getStdout
      out.write bytes
      out.flush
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
