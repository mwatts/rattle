-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO
import Arm64.Imp

namespace Arm64.RingBuf

open Arm64
open Arm64.MachO

/-- Fixed ring buffer capacity (power of two, indexed with `& 7`). -/
def CAP : Nat := 8

/-- Pure Lean reference model of a fixed-capacity FIFO ring buffer. -/
structure RBState where
  buf : List UInt64
  head : Nat
  count : Nat
  deriving DecidableEq, Repr

/-- Empty ring buffer state of capacity `CAP`. -/
def rbInit : RBState :=
  { buf := List.replicate CAP 0, head := 0, count := 0 }

/-- Pushes `v` if `count < CAP`; returns unchanged state if full. -/
def rbPush (s : RBState) (v : UInt64) : RBState × Bool :=
  if s.count < CAP then
    let tail := (s.head + s.count) % CAP
    ({ buf := s.buf.set tail v, head := s.head, count := s.count + 1 }, true)
  else
    (s, false)

/-- Pops the oldest element if `count > 0`; returns `none` if empty. -/
def rbPop (s : RBState) : RBState × Option UInt64 :=
  if s.count > 0 then
    let v := s.buf.getD s.head 0
    ({ buf := s.buf, head := (s.head + 1) % CAP, count := s.count - 1 }, some v)
  else
    (s, none)

/-- Runs the wrap-around reference sequence: push 1..8, pop 1..4, push 9..12 (wraps), pop 5..9 -> `9`. -/
def rbWrapRef : Option UInt64 := Id.run do
  let mut s := rbInit
  for v in [1, 2, 3, 4, 5, 6, 7, 8] do
    s := (rbPush s v).1
  for _ in [0, 1, 2, 3] do
    s := (rbPop s).1
  for v in [9, 10, 11, 12] do
    s := (rbPush s v).1
  for _ in [0, 1, 2, 3] do
    s := (rbPop s).1
  return (rbPop s).2

/-- Runs the FIFO reference sequence: push 10,20,30,40, pop 10,20, push 50, pop -> `30`. -/
def rbFifoRef : Option UInt64 := Id.run do
  let s := rbInit
  let s := (rbPush s 10).1
  let s := (rbPush s 20).1
  let s := (rbPush s 30).1
  let s := (rbPush s 40).1
  let s := (rbPop s).1
  let s := (rbPop s).1
  let s := (rbPush s 50).1
  return (rbPop s).2

/-! ### AArch64 ring buffer codegen (64-byte stack buffer, `head = X1`, `count = X2`, `mask = X7(7)`) -/

private def emitPush (val : BitVec 16) : List Instr :=
  [ .addReg X3 X1 X2,             -- head + count
    .andReg X3 X3 X7,             -- tail = (head + count) & 7
    .lslReg X4 X3 X6,             -- offset = tail <<< 3 (X6 = 3)
    .addImm X5 SP 0#12 0#1,
    .addReg X5 X5 X4,
    .movz X8 val 0#2,
    .str64 X8 X5 0#12,            -- buf[tail] = val
    .addImm X2 X2 1#12 0#1 ]      -- count += 1

private def emitPop : List Instr :=
  [ .lslReg X4 X1 X6,             -- offset = head <<< 3
    .addImm X5 SP 0#12 0#1,
    .addReg X5 X5 X4,
    .ldr64 X0 X5 0#12,            -- X0 = buf[head]
    .addImm X1 X1 1#12 0#1,
    .andReg X1 X1 X7,             -- head = (head + 1) & 7
    .subImm X2 X2 1#12 0#1 ]      -- count -= 1

private def rbPrologue : List Instr :=
  [ .subImm SP SP 64#12 0#1,      -- 8-slot u64 buffer (16-byte aligned)
    .movz X1 0#16 0#2,            -- head = 0
    .movz X2 0#16 0#2,            -- count = 0
    .movz X6 3#16 0#2,            -- shift = 3 (stride 8 bytes)
    .movz X7 7#16 0#2 ]           -- mask = 7 (CAP - 1)

private def rbEpilogue : List Instr :=
  [ .addImm SP SP 64#12 0#1,
    .ret X30 ]

/-- Compiles the FIFO ring buffer test: push 10,20,30,40, pop 10,20, push 50, pop -> returns `30`. -/
def rbFifoInstrs : List Instr :=
  rbPrologue ++
  emitPush 10#16 ++ emitPush 20#16 ++ emitPush 30#16 ++ emitPush 40#16 ++
  emitPop ++ emitPop ++
  emitPush 50#16 ++
  emitPop ++
  rbEpilogue

/-- Compiles the wrap-around ring buffer test: fill 1..8, pop 1..4, push 9..12 (wraps), pop 5..9 -> returns `9`. -/
def rbWrapInstrs : List Instr :=
  rbPrologue ++
  emitPush 1#16 ++ emitPush 2#16 ++ emitPush 3#16 ++ emitPush 4#16 ++
  emitPush 5#16 ++ emitPush 6#16 ++ emitPush 7#16 ++ emitPush 8#16 ++
  emitPop ++ emitPop ++ emitPop ++ emitPop ++
  emitPush 9#16 ++ emitPush 10#16 ++ emitPush 11#16 ++ emitPush 12#16 ++
  emitPop ++ emitPop ++ emitPop ++ emitPop ++ emitPop ++
  rbEpilogue

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--ringbuf fifo` (returns `30`). -/
def rbFifoMachO : ByteArray :=
  buildMachO64 (rbFifoInstrs.map encode)

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--ringbuf wrap` (returns `9`). -/
def rbWrapMachO : ByteArray :=
  buildMachO64 (rbWrapInstrs.map encode)

/-! ### Machine-checked reference correctness, ABI, and Mach-O preservation theorems -/

theorem rbRef_bounds (s : RBState) (v : UInt64)
    (hh : s.head < CAP) (hc : s.count ≤ CAP) :
    (rbPush s v).1.head < CAP ∧ (rbPush s v).1.count ≤ CAP ∧
    (rbPop s).1.head < CAP ∧ (rbPop s).1.count ≤ CAP := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rbPush; split <;> exact hh
  · unfold rbPush; split <;> dsimp only <;> omega
  · unfold rbPop; split
    · exact Nat.mod_lt _ (by decide)
    · exact hh
  · unfold rbPop; split <;> dsimp only <;> omega

theorem rbRef_wrap_exact : rbWrapRef = some 9 := by
  simp [rbWrapRef, rbInit, rbPush, rbPop, CAP]

theorem rbRef_fifo_exact : rbFifoRef = some 30 := by
  simp [rbFifoRef, rbInit, rbPush, rbPop, CAP]

private theorem emitPush_props (val : BitVec 16) :
    ∀ i ∈ emitPush val,
      usesReg X18 i = false ∧ Imp.preservesSPAlign16 i = true ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
  intro i hi
  simp only [emitPush, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [usesReg, Imp.preservesSPAlign16, writesReg, X18, X2, X3, X4, X5, X6, X7, X8, X1, X29, X30, SP]

private theorem emitPop_props :
    ∀ i ∈ emitPop,
      usesReg X18 i = false ∧ Imp.preservesSPAlign16 i = true ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
  intro i hi
  simp only [emitPop, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [usesReg, Imp.preservesSPAlign16, writesReg, X18, X0, X1, X2, X4, X5, X6, X7, X29, X30, SP]

private theorem rbFifo_all_props :
    ∀ i ∈ rbFifoInstrs,
      usesReg X18 i = false ∧ Imp.preservesSPAlign16 i = true ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
  intro i hi
  unfold rbFifoInstrs at hi
  simp only [List.mem_append] at hi
  rcases hi with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  all_goals first
    | exact emitPush_props _ i h
    | exact emitPop_props i h
    | (simp only [rbPrologue, rbEpilogue, List.mem_cons, List.not_mem_nil, or_false] at h;
       rcases h with rfl | rfl | rfl | rfl | rfl <;> decide)
    | (simp only [rbPrologue, rbEpilogue, List.mem_cons, List.not_mem_nil, or_false] at h;
       rcases h with rfl | rfl <;> decide)

private theorem rbWrap_all_props :
    ∀ i ∈ rbWrapInstrs,
      usesReg X18 i = false ∧ Imp.preservesSPAlign16 i = true ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
  have hpro : ∀ i ∈ rbPrologue,
      usesReg X18 i = false ∧ Imp.preservesSPAlign16 i = true ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
    intro i hi; simp only [rbPrologue, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
  have hepi : ∀ i ∈ rbEpilogue,
      usesReg X18 i = false ∧ Imp.preservesSPAlign16 i = true ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
    intro i hi; simp only [rbEpilogue, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> decide
  have hpush : ∀ (v : BitVec 16) i, i ∈ emitPush v →
      usesReg X18 i = false ∧ Imp.preservesSPAlign16 i = true ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := fun v i hi => emitPush_props v i hi
  have hpop : ∀ i ∈ emitPop,
      usesReg X18 i = false ∧ Imp.preservesSPAlign16 i = true ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := emitPop_props
  intro i hi
  unfold rbWrapInstrs at hi
  simp only [List.mem_append] at hi
  simp only [or_assoc] at hi
  rcases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hpro i h
    | exact hepi i h
    | exact hpush _ i h
    | exact hpop i h

theorem rbFifo_no_x18 : ∀ i ∈ rbFifoInstrs, usesReg X18 i = false :=
  fun i hi => (rbFifo_all_props i hi).1

theorem rbWrap_no_x18 : ∀ i ∈ rbWrapInstrs, usesReg X18 i = false :=
  fun i hi => (rbWrap_all_props i hi).1

theorem rbFifo_sp_aligned_16 : ∀ i ∈ rbFifoInstrs, Imp.preservesSPAlign16 i = true :=
  fun i hi => (rbFifo_all_props i hi).2.1

theorem rbWrap_sp_aligned_16 : ∀ i ∈ rbWrapInstrs, Imp.preservesSPAlign16 i = true :=
  fun i hi => (rbWrap_all_props i hi).2.1

theorem rbFifo_preserves_fp_lr :
    ∀ i ∈ rbFifoInstrs, writesReg X29 i = false ∧ writesReg X30 i = false :=
  fun i hi => (rbFifo_all_props i hi).2.2

theorem rbWrap_preserves_fp_lr :
    ∀ i ∈ rbWrapInstrs, writesReg X29 i = false ∧ writesReg X30 i = false :=
  fun i hi => (rbWrap_all_props i hi).2.2

theorem rbFifo_instr_preserved (k : Nat) (hk : k < rbFifoInstrs.length) :
    ((buildMachO64Bytes (rbFifoInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode rbFifoInstrs[k]) :=
  buildMachO64_instr_preserved rbFifoInstrs k hk

theorem rbWrap_instr_preserved (k : Nat) (hk : k < rbWrapInstrs.length) :
    ((buildMachO64Bytes (rbWrapInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode rbWrapInstrs[k]) :=
  buildMachO64_instr_preserved rbWrapInstrs k hk

#print axioms rbRef_bounds
#print axioms rbRef_wrap_exact
#print axioms rbRef_fifo_exact
#print axioms rbFifo_no_x18
#print axioms rbWrap_no_x18
#print axioms rbFifo_sp_aligned_16
#print axioms rbWrap_sp_aligned_16
#print axioms rbFifo_preserves_fp_lr
#print axioms rbWrap_preserves_fp_lr
#print axioms rbFifo_instr_preserved
#print axioms rbWrap_instr_preserved

end Arm64.RingBuf
