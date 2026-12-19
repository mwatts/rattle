-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO
import Arm64.Imp

namespace Arm64.RateLimit

open Arm64
open Arm64.MachO

/-- Token-bucket rate limiter state (`tokens ≤ cap`). -/
structure Bucket where
  tokens : Nat
  cap : Nat
  deriving DecidableEq, Repr

/-- Refills the bucket by `add` tokens, clamping at `cap`. -/
def tbRefill (b : Bucket) (add : Nat) : Bucket :=
  { tokens := min (b.tokens + add) b.cap, cap := b.cap }

/-- Attempts to consume `cost` tokens. Rejects without mutation when `tokens < cost`. -/
def tbTake (b : Bucket) (cost : Nat) : Bucket × Bool :=
  if b.tokens < cost then
    (b, false)
  else
    ({ tokens := b.tokens - cost, cap := b.cap }, true)

/-! ### AArch64 token-bucket codegen (`X1 = tokens`, `X2 = cap`, `X3 = arg`, `X0 = result`) -/

/-- Compiles `--ratelimit allow`: bucket `(tokens=10, cap=10)`, `take(3)` -> deducts exact `3`, returns `7`. -/
def tbAllowProg : List Instr :=
  [ .movz X1 10#16 0#2,           -- tokens = 10
    .movz X2 10#16 0#2,           -- cap = 10
    .movz X3 3#16 0#2,            -- cost = 3
    .cmpReg X1 X3,                -- check tokens >= cost
    .bCond Cond.CC 2#19,          -- if tokens < cost, keep X1 unchanged
    .subReg X1 X1 X3,             -- tokens = tokens - cost (= 7)
    .orrReg X0 XZR X1,            -- return remaining tokens = 7
    .ret X30 ]

/-- Compiles `--ratelimit clamp`: bucket `(tokens=8, cap=10)`, `refill(5)` -> clamped to `cap = 10`, returns `10`. -/
def tbClampProg : List Instr :=
  [ .movz X1 8#16 0#2,            -- tokens = 8
    .movz X2 10#16 0#2,           -- cap = 10
    .movz X3 5#16 0#2,            -- add = 5
    .addReg X1 X1 X3,             -- tokens = 8 + 5 = 13
    .cmpReg X1 X2,                -- check tokens <= cap
    .bCond Cond.LS 2#19,          -- if tokens <= cap, keep X1
    .orrReg X1 XZR X2,            -- else clamp X1 = cap (= 10)
    .orrReg X0 XZR X1,            -- return tokens = 10
    .ret X30 ]

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--ratelimit allow` (returns `7`). -/
def tbAllowMachO : ByteArray :=
  buildMachO64 (tbAllowProg.map encode)

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--ratelimit clamp` (returns `10`). -/
def tbClampMachO : ByteArray :=
  buildMachO64 (tbClampProg.map encode)

/-! ### Machine-checked rate-limiter safety, Darwin ABI & Mach-O preservation theorems -/

theorem tbRef_le_cap (b : Bucket) (add cost : Nat) (h : b.tokens ≤ b.cap) :
    (tbRefill b add).tokens ≤ b.cap ∧ (tbTake b cost).1.tokens ≤ b.cap := by
  constructor
  · simp [tbRefill]
    omega
  · unfold tbTake
    by_cases hlt : b.tokens < cost
    · rw [ite_eq_left hlt]
      exact h
    · rw [ite_eq_right hlt]
      dsimp only
      omega

theorem tbRef_refill_monotone (b : Bucket) (add : Nat) (h : b.tokens ≤ b.cap) :
    b.tokens ≤ (tbRefill b add).tokens := by
  simp [tbRefill]
  omega

theorem tbRef_insufficient_rejects (b : Bucket) (cost : Nat) (hlt : b.tokens < cost) :
    tbTake b cost = (b, false) := by
  unfold tbTake
  rw [ite_eq_left hlt]

theorem tbAllow_no_x18 : ∀ i ∈ tbAllowProg, usesReg X18 i = false := by
  decide

theorem tbClamp_no_x18 : ∀ i ∈ tbClampProg, usesReg X18 i = false := by
  decide

theorem tbAllow_sp_aligned_16 : ∀ i ∈ tbAllowProg, Imp.preservesSPAlign16 i = true := by
  decide

theorem tbClamp_sp_aligned_16 : ∀ i ∈ tbClampProg, Imp.preservesSPAlign16 i = true := by
  decide

theorem tbAllow_preserves_fp_lr :
    ∀ i ∈ tbAllowProg, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem tbClamp_preserves_fp_lr :
    ∀ i ∈ tbClampProg, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem tbAllow_instr_preserved (k : Nat) (hk : k < tbAllowProg.length) :
    ((buildMachO64Bytes (tbAllowProg.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode tbAllowProg[k]) :=
  buildMachO64_instr_preserved tbAllowProg k hk

theorem tbClamp_instr_preserved (k : Nat) (hk : k < tbClampProg.length) :
    ((buildMachO64Bytes (tbClampProg.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode tbClampProg[k]) :=
  buildMachO64_instr_preserved tbClampProg k hk

#print axioms tbRef_le_cap
#print axioms tbRef_refill_monotone
#print axioms tbRef_insufficient_rejects
#print axioms tbAllow_no_x18
#print axioms tbClamp_no_x18
#print axioms tbAllow_sp_aligned_16
#print axioms tbClamp_sp_aligned_16
#print axioms tbAllow_preserves_fp_lr
#print axioms tbClamp_preserves_fp_lr
#print axioms tbAllow_instr_preserved
#print axioms tbClamp_instr_preserved

end Arm64.RateLimit
