-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO
import Arm64.Imp

namespace Arm64.LockMgr

open Arm64
open Arm64.MachO

/-- Reader-writer (shared/exclusive) lock state (`writer = 0` means unlocked for writers). -/
structure LockState where
  readers : Nat
  writer : Nat
  deriving DecidableEq, Repr

/-- Mutual exclusion invariant: an exclusive writer never coexists with any shared reader. -/
def mutualExclusion (s : LockState) : Prop :=
  s.writer ≠ 0 → s.readers = 0

/-- Initial unlocked state. -/
def lockInit : LockState := { readers := 0, writer := 0 }

def acquireShared (s : LockState) : LockState × Bool :=
  if s.writer == 0 then
    ({ readers := s.readers + 1, writer := 0 }, true)
  else
    (s, false)

def acquireExclusive (s : LockState) (tid : Nat) : LockState × Bool :=
  if s.writer == 0 && s.readers == 0 && tid != 0 then
    ({ readers := 0, writer := tid }, true)
  else
    (s, false)

def releaseShared (s : LockState) : LockState × Bool :=
  if s.readers > 0 then
    ({ readers := s.readers - 1, writer := s.writer }, true)
  else
    (s, false)

def releaseExclusive (s : LockState) (tid : Nat) : LockState × Bool :=
  if s.writer == tid && tid != 0 then
    ({ readers := 0, writer := 0 }, true)
  else
    (s, false)

/-! ### AArch64 reader-writer lock codegen (`X1 = readers`, `X2 = writer`, `X0 = ok`) -/

private def emitAcqShared : List Instr :=
  [ .cmpReg X2 XZR,               -- if writer != 0 -> reject
    .bCond Cond.NE 4#19,
    .addImm X1 X1 1#12 0#1,       -- readers += 1
    .movz X0 1#16 0#2,
    .b 2#26,
    .movz X0 0#16 0#2 ]

private def emitAcqExcl (tid : BitVec 16) : List Instr :=
  [ .cmpReg X2 XZR,               -- if writer != 0 -> reject
    .bCond Cond.NE 6#19,
    .cmpReg X1 XZR,               -- if readers != 0 -> reject
    .bCond Cond.NE 4#19,
    .movz X2 tid 0#2,             -- writer = tid
    .movz X0 1#16 0#2,
    .b 2#26,
    .movz X0 0#16 0#2 ]

private def emitRelShared : List Instr :=
  [ .cmpReg X1 XZR,
    .bCond Cond.EQ 4#19,
    .subImm X1 X1 1#12 0#1,       -- readers -= 1
    .movz X0 1#16 0#2,
    .b 2#26,
    .movz X0 0#16 0#2 ]

private def emitRelExcl (tid : BitVec 16) : List Instr :=
  [ .movz X3 tid 0#2,
    .cmpReg X2 X3,
    .bCond Cond.NE 4#19,
    .movz X2 0#16 0#2,            -- writer = 0
    .movz X0 1#16 0#2,
    .b 2#26,
    .movz X0 0#16 0#2 ]

/-- Compiles `--lock shared`: acquires 3 shared readers, releases 1, returns `readers = 2`. -/
def lockSharedInstrs : List Instr :=
  [ .movz X1 0#16 0#2, .movz X2 0#16 0#2 ] ++
  emitAcqShared ++
  emitAcqShared ++
  emitAcqShared ++
  emitRelShared ++
  [ .orrReg X0 XZR X1,            -- return readers = 2
    .ret X30 ]

/-- Compiles `--lock conflict`: writer `7` blocks reader and writer `9`; after release, reader acquires (`readers = 1`). -/
def lockConflictInstrs : List Instr :=
  [ .movz X1 0#16 0#2, .movz X2 0#16 0#2 ] ++
  emitAcqExcl 7#16 ++             -- writer = 7 (ok)
  emitAcqShared ++                -- blocked (readers stays 0)
  emitAcqExcl 9#16 ++             -- blocked (writer stays 7)
  emitRelExcl 7#16 ++             -- writer = 0 (ok)
  emitAcqShared ++                -- ok (readers = 1)
  [ .orrReg X0 XZR X1,            -- return readers = 1
    .ret X30 ]

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--lock shared` (returns `2`). -/
def lockSharedMachO : ByteArray :=
  buildMachO64 (lockSharedInstrs.map encode)

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--lock conflict` (returns `1`). -/
def lockConflictMachO : ByteArray :=
  buildMachO64 (lockConflictInstrs.map encode)

/-! ### Machine-checked mutual exclusion, ABI, and Mach-O preservation theorems -/

theorem lockRef_mutual_exclusion (s : LockState) (tid : Nat) (h : mutualExclusion s) :
    mutualExclusion (acquireShared s).1 ∧
    mutualExclusion (acquireExclusive s tid).1 ∧
    mutualExclusion (releaseShared s).1 ∧
    mutualExclusion (releaseExclusive s tid).1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold acquireShared mutualExclusion
    split
    · intro hw; simp at hw
    · exact h
  · unfold acquireExclusive mutualExclusion
    split
    · intro _; rfl
    · exact h
  · unfold releaseShared mutualExclusion
    split
    · intro hw; simp [h hw]
    · exact h
  · unfold releaseExclusive mutualExclusion
    split
    · intro hw; simp at hw
    · exact h

theorem lockRef_shared_compatible (s : LockState) (hw : s.writer = 0) :
    acquireShared s = ({ readers := s.readers + 1, writer := 0 }, true) := by
  simp [acquireShared, hw]

theorem lockRef_writer_blocks_shared (s : LockState) (hw : s.writer ≠ 0) :
    acquireShared s = (s, false) := by
  simp [acquireShared, hw]

theorem lockShared_no_x18 : ∀ i ∈ lockSharedInstrs, usesReg X18 i = false := by
  decide

theorem lockConflict_no_x18 : ∀ i ∈ lockConflictInstrs, usesReg X18 i = false := by
  decide

theorem lockShared_sp_aligned_16 : ∀ i ∈ lockSharedInstrs, Imp.preservesSPAlign16 i = true := by
  decide

theorem lockConflict_sp_aligned_16 : ∀ i ∈ lockConflictInstrs, Imp.preservesSPAlign16 i = true := by
  decide

theorem lockShared_preserves_fp_lr :
    ∀ i ∈ lockSharedInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem lockConflict_preserves_fp_lr :
    ∀ i ∈ lockConflictInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem lockShared_instr_preserved (k : Nat) (hk : k < lockSharedInstrs.length) :
    ((buildMachO64Bytes (lockSharedInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode lockSharedInstrs[k]) :=
  buildMachO64_instr_preserved lockSharedInstrs k hk

theorem lockConflict_instr_preserved (k : Nat) (hk : k < lockConflictInstrs.length) :
    ((buildMachO64Bytes (lockConflictInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode lockConflictInstrs[k]) :=
  buildMachO64_instr_preserved lockConflictInstrs k hk

#print axioms lockRef_mutual_exclusion
#print axioms lockRef_shared_compatible
#print axioms lockRef_writer_blocks_shared
#print axioms lockShared_no_x18
#print axioms lockConflict_no_x18
#print axioms lockShared_sp_aligned_16
#print axioms lockConflict_sp_aligned_16
#print axioms lockShared_preserves_fp_lr
#print axioms lockConflict_preserves_fp_lr
#print axioms lockShared_instr_preserved
#print axioms lockConflict_instr_preserved

end Arm64.LockMgr
