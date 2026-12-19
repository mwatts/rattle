-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO
import Arm64.Imp

namespace Arm64.LruCache

open Arm64
open Arm64.MachO

/-- Fixed 4-entry LRU page-cache capacity. -/
def LRU_CAP : Nat := 4

/-- Inserts or promotes `k` to the MRU head; evicts the LRU tail if full on miss. -/
def lruPut (cache : List UInt64) (k : UInt64) : List UInt64 :=
  if k ∈ cache then
    k :: cache.filter (· != k)
  else
    (k :: cache).take LRU_CAP

/-- Returns the key evicted by `lruPut cache k`, if the cache is full on a miss. -/
def lruEvicted (cache : List UInt64) (k : UInt64) : Option UInt64 :=
  if k ∈ cache then none
  else if cache.length = LRU_CAP then cache.getLast?
  else none

/-! ### AArch64 4-entry LRU cache codegen (`X1 = MRU`, `X2`, `X3`, `X4 = LRU`) -/

/-- Shifts `[X1, X2, X3, X4]` right by one slot (dropping `X4` into `X0`) and places `k` in `X1`. -/
private def emitMissInsert (k : BitVec 16) : List Instr :=
  [ .orrReg X0 XZR X4,            -- capture evicted LRU tail in X0
    .orrReg X4 XZR X3,
    .orrReg X3 XZR X2,
    .orrReg X2 XZR X1,
    .movz X1 k 0#2 ]

/-- Promotes slot 3 (`X4`) to MRU head (`X1`) on hit (`[X1, X2, X3, X4] -> [X4, X1, X2, X3]`). -/
private def emitHitPromoteTail : List Instr :=
  [ .orrReg X5 XZR X4,            -- tmp = LRU
    .orrReg X4 XZR X3,
    .orrReg X3 XZR X2,
    .orrReg X2 XZR X1,
    .orrReg X1 XZR X5 ]

/-- Compiles `--lru hit`: insert 10,20,30,40 -> hit 10 (promotes to MRU) -> returns MRU `10`. -/
def lruHitInstrs : List Instr :=
  [ .movz X1 0#16 0#2, .movz X2 0#16 0#2, .movz X3 0#16 0#2, .movz X4 0#16 0#2 ] ++
  emitMissInsert 10#16 ++
  emitMissInsert 20#16 ++
  emitMissInsert 30#16 ++
  emitMissInsert 40#16 ++         -- [40, 30, 20, 10]
  emitHitPromoteTail ++           -- hit 10 -> [10, 40, 30, 20]
  [ .orrReg X0 XZR X1,            -- return MRU = 10
    .ret X30 ]

/-- Compiles `--lru evict`: insert 10,20,30,40 -> hit 10 -> insert 50 (evicts `20`) -> returns `20`. -/
def lruEvictInstrs : List Instr :=
  [ .movz X1 0#16 0#2, .movz X2 0#16 0#2, .movz X3 0#16 0#2, .movz X4 0#16 0#2 ] ++
  emitMissInsert 10#16 ++
  emitMissInsert 20#16 ++
  emitMissInsert 30#16 ++
  emitMissInsert 40#16 ++         -- [40, 30, 20, 10]
  emitHitPromoteTail ++           -- hit 10 -> [10, 40, 30, 20]
  emitMissInsert 50#16 ++         -- insert 50 -> [50, 10, 40, 30], X0 = evicted 20
  [ .ret X30 ]

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--lru hit` (returns `10`). -/
def lruHitMachO : ByteArray :=
  buildMachO64 (lruHitInstrs.map encode)

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--lru evict` (returns `20`). -/
def lruEvictMachO : ByteArray :=
  buildMachO64 (lruEvictInstrs.map encode)

/-! ### Machine-checked LRU reference, Darwin ABI, and Mach-O preservation theorems -/

theorem lruRef_capacity_bounded (cache : List UInt64) (k : UInt64)
    (hb : cache.length ≤ LRU_CAP) :
    (lruPut cache k).length ≤ LRU_CAP := by
  unfold lruPut
  by_cases hm : k ∈ cache
  · simp only [hm, ↓reduceIte, List.length_cons]
    have hlt : (cache.filter (· != k)).length < cache.length := by
      have hle : (cache.filter (· != k)).length ≤ cache.length := List.length_filter_le ..
      have hne : (cache.filter (· != k)).length ≠ cache.length := by
        intro heq
        have hall := (List.length_filter_eq_length_iff ..).mp heq k hm
        simp at hall
      omega
    omega
  · simp only [hm, ↓reduceIte, List.length_take]
    exact Nat.min_le_left ..

theorem lruRef_mru_head (cache : List UInt64) (k : UInt64) :
    (lruPut cache k).head? = some k := by
  unfold lruPut
  split <;> simp [LRU_CAP]

theorem lruRef_evicts_tail (cache : List UInt64) (k : UInt64)
    (hfull : cache.length = LRU_CAP) (hmiss : k ∉ cache) :
    lruEvicted cache k = cache.getLast? := by
  simp [lruEvicted, hfull, hmiss]

theorem lruHit_no_x18 : ∀ i ∈ lruHitInstrs, usesReg X18 i = false := by
  decide

theorem lruEvict_no_x18 : ∀ i ∈ lruEvictInstrs, usesReg X18 i = false := by
  decide

theorem lruHit_sp_aligned_16 : ∀ i ∈ lruHitInstrs, Imp.preservesSPAlign16 i = true := by
  decide

theorem lruEvict_sp_aligned_16 : ∀ i ∈ lruEvictInstrs, Imp.preservesSPAlign16 i = true := by
  decide

theorem lruHit_preserves_fp_lr :
    ∀ i ∈ lruHitInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem lruEvict_preserves_fp_lr :
    ∀ i ∈ lruEvictInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem lruHit_instr_preserved (k : Nat) (hk : k < lruHitInstrs.length) :
    ((buildMachO64Bytes (lruHitInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode lruHitInstrs[k]) :=
  buildMachO64_instr_preserved lruHitInstrs k hk

theorem lruEvict_instr_preserved (k : Nat) (hk : k < lruEvictInstrs.length) :
    ((buildMachO64Bytes (lruEvictInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode lruEvictInstrs[k]) :=
  buildMachO64_instr_preserved lruEvictInstrs k hk

#print axioms lruRef_capacity_bounded
#print axioms lruRef_mru_head
#print axioms lruRef_evicts_tail
#print axioms lruHit_no_x18
#print axioms lruEvict_no_x18
#print axioms lruHit_sp_aligned_16
#print axioms lruEvict_sp_aligned_16
#print axioms lruHit_preserves_fp_lr
#print axioms lruEvict_preserves_fp_lr
#print axioms lruHit_instr_preserved
#print axioms lruEvict_instr_preserved

end Arm64.LruCache
