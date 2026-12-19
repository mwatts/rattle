-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Imp

namespace Arm64.BSearch

open Arm64
open Arm64.MachO
open Arm64.Imp

/-- Sorted 8-element `UInt64` table searched by `bsearchInstrs`. -/
def sortedTable : List UInt64 := [5, 12, 19, 27, 34, 48, 61, 75]

/-- Reference half-open binary search returning index `0..7` on hit, or `255` on miss. -/
def bsearchLoop (tbl : List UInt64) (target : UInt64) : Nat → Nat → Nat → UInt64
  | 0, _, _ => 255
  | fuel + 1, lo, hi =>
    if lo ≥ hi then 255
    else
      let mid := (lo + hi) / 2
      match tbl[mid]? with
      | none => 255
      | some v =>
        if v == target then UInt64.ofNat mid
        else if v < target then bsearchLoop tbl target fuel (mid + 1) hi
        else bsearchLoop tbl target fuel lo mid

def bsearchRef (target : UInt64) : UInt64 :=
  bsearchLoop sortedTable target (sortedTable.length + 1) 0 sortedTable.length

def storeTableEntry (idx : Nat) (val : UInt64) : List Instr :=
  loadConst X4 val ++ [ .str64 X4 SP (BitVec.ofNat 12 idx) ]

/-- Compiles a Darwin AAPCS64 `int _main(void)` running binary search for `target` over `sortedTable`
in a 64-byte-aligned stack array, returning index `0..7` on hit or `255` on miss. -/
def bsearchInstrs (target : UInt64) : List Instr :=
  [ .subImm SP SP 64#12 0#1 ] ++
  storeTableEntry 0 5 ++
  storeTableEntry 1 12 ++
  storeTableEntry 2 19 ++
  storeTableEntry 3 27 ++
  storeTableEntry 4 34 ++
  storeTableEntry 5 48 ++
  storeTableEntry 6 61 ++
  storeTableEntry 7 75 ++
  [ .movz X1 0#16 0#2,                    -- lo = 0
    .movz X2 8#16 0#2 ] ++                -- hi = 8
  loadConst X3 target ++                  -- target
  [ .movz X6 1#16 0#2,                    -- const 1 (for >>> 1)
    .movz X7 3#16 0#2,                    -- const 3 (for <<< 3, byte stride 8)
    -- loop [+0]
    .cmpReg X1 X2,                        -- [+0]
    .bCond Cond.CS 14#19,                 -- [+1]  if lo >= hi -> miss [+15]
    .addReg X4 X1 X2,                     -- [+2]  lo + hi
    .lsrReg X4 X4 X6,                     -- [+3]  mid = (lo + hi) >>> 1
    .lslReg X9 X4 X7,                     -- [+4]  byte offset = mid <<< 3
    .addImm X8 SP 0#12 0#1,               -- [+5]  base = SP
    .addReg X8 X8 X9,                     -- [+6]  addr = SP + mid * 8
    .ldr64 X5 X8 0#12,                    -- [+7]  val = table[mid]
    .cmpReg X5 X3,                        -- [+8]
    .bCond Cond.EQ 8#19,                  -- [+9]  if val == target -> hit [+17]
    .bCond Cond.CS 3#19,                  -- [+10] if val > target -> hi = mid [+13]
    .addImm X1 X4 1#12 0#1,               -- [+11] lo = mid + 1
    .b (BitVec.ofInt 26 (-12)),           -- [+12] back to [+0]
    .orrReg X2 XZR X4,                    -- [+13] hi = mid
    .b (BitVec.ofInt 26 (-14)),           -- [+14] back to [+0]
    .movz X0 255#16 0#2,                  -- [+15] miss -> 255
    .b 2#26,                              -- [+16] -> epilogue [+18]
    .orrReg X0 XZR X4,                    -- [+17] hit -> mid
    .addImm SP SP 64#12 0#1,              -- [+18] restore SP
    .ret X30 ]                            -- [+19] return

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` running binary search for `target`. -/
def bsearchMachO (target : UInt64) : ByteArray :=
  buildMachO64 ((bsearchInstrs target).map encode)

/-! ### Machine-checked Darwin ABI, Mach-O, and binary-search correctness theorems -/

private theorem loadConst_no_x18 (rd : Reg) (n : UInt64) (hne : rd ≠ X18) :
    ∀ i ∈ loadConst rd n, usesReg X18 i = false := by
  intro i hi
  simp only [loadConst, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [usesReg, hne]

private theorem storeTableEntry_no_x18 (idx : Nat) (val : UInt64) :
    ∀ i ∈ storeTableEntry idx val, usesReg X18 i = false := by
  intro i hi
  simp only [storeTableEntry, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with h | rfl
  · exact loadConst_no_x18 X4 val (by decide) i h
  · simp [usesReg]; decide

theorem bsearch_no_x18 (target : UInt64) :
    ∀ i ∈ bsearchInstrs target, usesReg X18 i = false := by
  intro i hi
  unfold bsearchInstrs at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with
    ((((((((((rfl | h0) | h1) | h2) | h3) | h4) | h5) | h6) | h7) | hmid1) | hc3) | hrest
  · decide
  · exact storeTableEntry_no_x18 0 5 i h0
  · exact storeTableEntry_no_x18 1 12 i h1
  · exact storeTableEntry_no_x18 2 19 i h2
  · exact storeTableEntry_no_x18 3 27 i h3
  · exact storeTableEntry_no_x18 4 34 i h4
  · exact storeTableEntry_no_x18 5 48 i h5
  · exact storeTableEntry_no_x18 6 61 i h6
  · exact storeTableEntry_no_x18 7 75 i h7
  · rcases hmid1 with rfl | rfl <;> decide
  · exact loadConst_no_x18 X3 target (by decide) i hc3
  · rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem bsearch_sp_aligned_16 (target : UInt64) :
    ∀ i ∈ bsearchInstrs target, preservesSPAlign16 i = true := by
  have hlc : ∀ rd n, ∀ i ∈ loadConst rd n, preservesSPAlign16 i = true := by
    intro rd n i hi
    simp only [loadConst, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  have hst : ∀ idx val, ∀ i ∈ storeTableEntry idx val, preservesSPAlign16 i = true := by
    intro idx val i hi
    simp only [storeTableEntry, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | rfl
    · exact hlc X4 val i h
    · rfl
  intro i hi
  unfold bsearchInstrs at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with
    ((((((((((rfl | h0) | h1) | h2) | h3) | h4) | h5) | h6) | h7) | hmid1) | hc3) | hrest
  · decide
  · exact hst 0 5 i h0
  · exact hst 1 12 i h1
  · exact hst 2 19 i h2
  · exact hst 3 27 i h3
  · exact hst 4 34 i h4
  · exact hst 5 48 i h5
  · exact hst 6 61 i h6
  · exact hst 7 75 i h7
  · rcases hmid1 with rfl | rfl <;> rfl
  · exact hlc X3 target i hc3
  · rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem bsearch_preserves_fp_lr (target : UInt64) :
    ∀ i ∈ bsearchInstrs target, writesReg X29 i = false ∧ writesReg X30 i = false := by
  have hlc : ∀ rd n, rd ≠ X29 → rd ≠ X30 →
      ∀ i ∈ loadConst rd n, writesReg X29 i = false ∧ writesReg X30 i = false := by
    intro rd n h29 h30 i hi
    simp only [loadConst, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [writesReg, h29, h30]
  have hst : ∀ idx val, ∀ i ∈ storeTableEntry idx val, writesReg X29 i = false ∧ writesReg X30 i = false := by
    intro idx val i hi
    simp only [storeTableEntry, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | rfl
    · exact hlc X4 val (by decide) (by decide) i h
    · simp [writesReg]
  intro i hi
  unfold bsearchInstrs at hi
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with
    ((((((((((rfl | h0) | h1) | h2) | h3) | h4) | h5) | h6) | h7) | hmid1) | hc3) | hrest
  · decide
  · exact hst 0 5 i h0
  · exact hst 1 12 i h1
  · exact hst 2 19 i h2
  · exact hst 3 27 i h3
  · exact hst 4 34 i h4
  · exact hst 5 48 i h5
  · exact hst 6 61 i h6
  · exact hst 7 75 i h7
  · rcases hmid1 with rfl | rfl <;> decide
  · exact hlc X3 target (by decide) (by decide) i hc3
  · rcases hrest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem bsearch_decode_encode (target : UInt64) :
    ∀ i ∈ bsearchInstrs target, decode (encode i) = some i :=
  fun i _ => decode_encode i

theorem bsearch_instr_preserved (target : UInt64) (k : Nat) (hk : k < (bsearchInstrs target).length) :
    ((buildMachO64Bytes ((bsearchInstrs target).map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode (bsearchInstrs target)[k]) :=
  buildMachO64_instr_preserved (bsearchInstrs target) k hk

theorem bsearchRef_sorted_hit :
    bsearchRef 5 = 0 ∧ bsearchRef 12 = 1 ∧ bsearchRef 19 = 2 ∧ bsearchRef 27 = 3 ∧
    bsearchRef 34 = 4 ∧ bsearchRef 48 = 5 ∧ bsearchRef 61 = 6 ∧ bsearchRef 75 = 7 := by
  simp [bsearchRef, bsearchLoop, sortedTable]

theorem bsearchRef_miss :
    bsearchRef 0 = 255 ∧ bsearchRef 13 = 255 ∧ bsearchRef 50 = 255 ∧ bsearchRef 99 = 255 := by
  simp [bsearchRef, bsearchLoop, sortedTable]

#print axioms bsearch_no_x18
#print axioms bsearch_sp_aligned_16
#print axioms bsearch_preserves_fp_lr
#print axioms bsearch_instr_preserved
#print axioms bsearchRef_sorted_hit
#print axioms bsearchRef_miss

end Arm64.BSearch
