-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO
import Arm64.Imp

namespace Arm64.Checkpoint

open Arm64
open Arm64.MachO

/-- Database checkpoint and WAL truncation state (`cp ≤ committed`). -/
structure CPState where
  cp : Nat
  committed : Nat
  wal : List Nat
  deriving DecidableEq, Repr

/-- Advances `cp` monotonically up to `min target committed`. -/
def cpAdvance (s : CPState) (target : Nat) : CPState :=
  let clamped := min target s.committed
  { cp := max s.cp clamped, committed := s.committed, wal := s.wal }

/-- Truncates WAL entries with `lsn ≤ cp`, retaining every entry with `lsn > cp`. -/
def cpTruncateWal (s : CPState) : List Nat :=
  s.wal.filter (fun lsn => decide (lsn > s.cp))

/-! ### AArch64 checkpoint & WAL truncation codegen (`X1 = cp`, `X2 = committed`, `X0 = retained`) -/

/-- Emits `cp := max cp (min target committed)`. -/
private def emitAdvance (target : BitVec 16) : List Instr :=
  [ .movz X3 target 0#2,
    .cmpReg X3 X2,                -- clamped = min(target, committed)
    .bCond Cond.LS 2#19,          -- if target <= committed, keep X3
    .orrReg X3 XZR X2,            -- else X3 = committed
    .cmpReg X3 X1,                -- cp = max(cp, clamped)
    .bCond Cond.LS 2#19,          -- if clamped <= cp, keep X1
    .orrReg X1 XZR X3 ]           -- else X1 = clamped

/-- Emits conditional increment of `X0` when literal `lsn > cp (X1)`. -/
private def emitKeepIfGt (lsn : BitVec 16) : List Instr :=
  [ .movz X3 lsn 0#2,
    .cmpReg X3 X1,
    .bCond Cond.LS 2#19,          -- if lsn <= cp, skip
    .addImm X0 X0 1#12 0#1 ]      -- retained += 1

/-- Compiles `--checkpoint advance`: `cp=2, committed=5`, advance `9` (clamped->`5`), advance `3` (stays `5`) -> `5`. -/
def cpAdvanceInstrs : List Instr :=
  [ .movz X1 2#16 0#2,            -- cp = 2
    .movz X2 5#16 0#2 ] ++        -- committed = 5
  emitAdvance 9#16 ++             -- cp = max(2, min(9, 5)) = 5
  emitAdvance 3#16 ++             -- cp = max(5, min(3, 5)) = 5
  [ .orrReg X0 XZR X1,            -- return cp = 5
    .ret X30 ]

/-- Compiles `--checkpoint truncate`: `cp=3`, WAL `[1,2,3,4,5,6]`, retains `{4,5,6}` -> returns count `3`. -/
def cpTruncateInstrs : List Instr :=
  [ .movz X1 3#16 0#2,            -- cp = 3
    .movz X0 0#16 0#2 ] ++        -- retained = 0
  emitKeepIfGt 1#16 ++
  emitKeepIfGt 2#16 ++
  emitKeepIfGt 3#16 ++
  emitKeepIfGt 4#16 ++
  emitKeepIfGt 5#16 ++
  emitKeepIfGt 6#16 ++
  [ .ret X30 ]

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--checkpoint advance` (returns `5`). -/
def cpAdvanceMachO : ByteArray :=
  buildMachO64 (cpAdvanceInstrs.map encode)

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--checkpoint truncate` (returns `3`). -/
def cpTruncateMachO : ByteArray :=
  buildMachO64 (cpTruncateInstrs.map encode)

/-! ### Machine-checked checkpoint safety, Darwin ABI, and Mach-O preservation theorems -/

theorem cpRef_monotone (s : CPState) (target : Nat) :
    s.cp ≤ (cpAdvance s target).cp :=
  Nat.le_max_left ..

theorem cpRef_le_committed (s : CPState) (target : Nat) (h : s.cp ≤ s.committed) :
    (cpAdvance s target).cp ≤ s.committed := by
  simp [cpAdvance]
  omega

theorem cpRef_truncate_retains_gt (s : CPState) (lsn : Nat)
    (hin : lsn ∈ s.wal) (hgt : lsn > s.cp) :
    lsn ∈ cpTruncateWal s := by
  simp [cpTruncateWal, hin, hgt]

theorem cpAdvance_no_x18 : ∀ i ∈ cpAdvanceInstrs, usesReg X18 i = false := by
  decide

theorem cpTruncate_no_x18 : ∀ i ∈ cpTruncateInstrs, usesReg X18 i = false := by
  decide

theorem cpAdvance_sp_aligned_16 : ∀ i ∈ cpAdvanceInstrs, Imp.preservesSPAlign16 i = true := by
  decide

theorem cpTruncate_sp_aligned_16 : ∀ i ∈ cpTruncateInstrs, Imp.preservesSPAlign16 i = true := by
  decide

theorem cpAdvance_preserves_fp_lr :
    ∀ i ∈ cpAdvanceInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem cpTruncate_preserves_fp_lr :
    ∀ i ∈ cpTruncateInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem cpAdvance_instr_preserved (k : Nat) (hk : k < cpAdvanceInstrs.length) :
    ((buildMachO64Bytes (cpAdvanceInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode cpAdvanceInstrs[k]) :=
  buildMachO64_instr_preserved cpAdvanceInstrs k hk

theorem cpTruncate_instr_preserved (k : Nat) (hk : k < cpTruncateInstrs.length) :
    ((buildMachO64Bytes (cpTruncateInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode cpTruncateInstrs[k]) :=
  buildMachO64_instr_preserved cpTruncateInstrs k hk

#print axioms cpRef_monotone
#print axioms cpRef_le_committed
#print axioms cpRef_truncate_retains_gt
#print axioms cpAdvance_no_x18
#print axioms cpTruncate_no_x18
#print axioms cpAdvance_sp_aligned_16
#print axioms cpTruncate_sp_aligned_16
#print axioms cpAdvance_preserves_fp_lr
#print axioms cpTruncate_preserves_fp_lr
#print axioms cpAdvance_instr_preserved
#print axioms cpTruncate_instr_preserved

end Arm64.Checkpoint
