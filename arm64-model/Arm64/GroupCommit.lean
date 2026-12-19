-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO
import Arm64.Imp

namespace Arm64.GroupCommit

open Arm64
open Arm64.MachO

/-- Group-commit WAL LSN batcher state (`committed ≤ next`, `pending` count of buffered writes). -/
structure GCState where
  committed : Nat
  next : Nat
  pending : Nat
  deriving DecidableEq, Repr

/-- Initial state: no committed writes, next LSN = `1`, `0` pending. -/
def gcInit : GCState := { committed := 0, next := 1, pending := 0 }

/-- Enqueues one write: assigns `next`, advances `next`, increments `pending`. -/
def gcEnqueue (s : GCState) : GCState :=
  { committed := s.committed, next := s.next + 1, pending := s.pending + 1 }

/-- Flushes all pending writes: if `pending > 0`, advances `committed` to `next - 1` and clears `pending`. -/
def gcFlush (s : GCState) : GCState :=
  if s.pending > 0 then
    { committed := s.next - 1, next := s.next, pending := 0 }
  else
    s

/-! ### AArch64 group-commit LSN batcher codegen (`X1 = committed`, `X2 = next`, `X3 = pending`) -/

private def emitEnqueue : List Instr :=
  [ .addImm X2 X2 1#12 0#1,       -- next += 1
    .addImm X3 X3 1#12 0#1 ]      -- pending += 1

private def emitFlush : List Instr :=
  [ .cmpReg X3 XZR,               -- if pending == 0 -> skip
    .bCond Cond.EQ 3#19,
    .subImm X1 X2 1#12 0#1,       -- committed = next - 1
    .movz X3 0#16 0#2 ]           -- pending = 0

/-- Compiles `--group-commit batch`: enqueue 3, flush (`committed=3`), enqueue 2, flush (`committed=5`) -> returns `5`. -/
def gcBatchInstrs : List Instr :=
  [ .movz X1 0#16 0#2,            -- committed = 0
    .movz X2 1#16 0#2,            -- next = 1
    .movz X3 0#16 0#2 ] ++        -- pending = 0
  emitEnqueue ++ emitEnqueue ++ emitEnqueue ++
  emitFlush ++                    -- committed = 3, next = 4, pending = 0
  emitEnqueue ++ emitEnqueue ++
  emitFlush ++                    -- committed = 5, next = 6, pending = 0
  [ .orrReg X0 XZR X1,            -- return committed = 5
    .ret X30 ]

/-- Compiles `--group-commit empty`: enqueue 1, flush (`committed=1`), empty flush (idempotent) -> returns `1`. -/
def gcEmptyInstrs : List Instr :=
  [ .movz X1 0#16 0#2,
    .movz X2 1#16 0#2,
    .movz X3 0#16 0#2 ] ++
  emitEnqueue ++
  emitFlush ++                    -- committed = 1, next = 2, pending = 0
  emitFlush ++                    -- idempotent: committed stays 1
  emitFlush ++                    -- idempotent: committed stays 1
  [ .orrReg X0 XZR X1,            -- return committed = 1
    .ret X30 ]

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--group-commit batch` (returns `5`). -/
def gcBatchMachO : ByteArray :=
  buildMachO64 (gcBatchInstrs.map encode)

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--group-commit empty` (returns `1`). -/
def gcEmptyMachO : ByteArray :=
  buildMachO64 (gcEmptyInstrs.map encode)

/-! ### Machine-checked LSN monotonicity, Darwin ABI, and Mach-O preservation theorems -/

theorem gcRef_committed_le_next (s : GCState) (h : s.committed ≤ s.next) :
    (gcEnqueue s).committed ≤ (gcEnqueue s).next ∧
    (gcFlush s).committed ≤ (gcFlush s).next := by
  refine ⟨?_, ?_⟩
  · simp [gcEnqueue]; omega
  · unfold gcFlush; split
    · exact Nat.sub_le s.next 1
    · exact h

theorem gcRef_flush_monotone (s : GCState) (h : s.committed + s.pending ≤ s.next) :
    s.committed ≤ (gcFlush s).committed := by
  unfold gcFlush
  split
  · dsimp only; omega
  · exact Nat.le_refl _

theorem gcRef_flush_clears (s : GCState) :
    (gcFlush s).pending = 0 := by
  unfold gcFlush
  split
  · rfl
  · omega

theorem gcBatch_no_x18 : ∀ i ∈ gcBatchInstrs, usesReg X18 i = false := by
  decide

theorem gcEmpty_no_x18 : ∀ i ∈ gcEmptyInstrs, usesReg X18 i = false := by
  decide

theorem gcBatch_sp_aligned_16 : ∀ i ∈ gcBatchInstrs, Imp.preservesSPAlign16 i = true := by
  decide

theorem gcEmpty_sp_aligned_16 : ∀ i ∈ gcEmptyInstrs, Imp.preservesSPAlign16 i = true := by
  decide

theorem gcBatch_preserves_fp_lr :
    ∀ i ∈ gcBatchInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem gcEmpty_preserves_fp_lr :
    ∀ i ∈ gcEmptyInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem gcBatch_instr_preserved (k : Nat) (hk : k < gcBatchInstrs.length) :
    ((buildMachO64Bytes (gcBatchInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode gcBatchInstrs[k]) :=
  buildMachO64_instr_preserved gcBatchInstrs k hk

theorem gcEmpty_instr_preserved (k : Nat) (hk : k < gcEmptyInstrs.length) :
    ((buildMachO64Bytes (gcEmptyInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode gcEmptyInstrs[k]) :=
  buildMachO64_instr_preserved gcEmptyInstrs k hk

#print axioms gcRef_committed_le_next
#print axioms gcRef_flush_monotone
#print axioms gcRef_flush_clears
#print axioms gcBatch_no_x18
#print axioms gcEmpty_no_x18
#print axioms gcBatch_sp_aligned_16
#print axioms gcEmpty_sp_aligned_16
#print axioms gcBatch_preserves_fp_lr
#print axioms gcEmpty_preserves_fp_lr
#print axioms gcBatch_instr_preserved
#print axioms gcEmpty_instr_preserved

end Arm64.GroupCommit
