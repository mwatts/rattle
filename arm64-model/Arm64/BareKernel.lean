-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.BareMetal
import Arm64.BSearch
import Arm64.Bitwise

namespace Arm64.BareKernel

open Arm64
open Arm64.MachO
open Arm64.BareMetal
open Arm64.BSearch
open Arm64.Bitwise

/-- Signed 16-byte-aligned stack pointer delta for a single instruction. -/
def instrSpDelta : Instr → Int
  | .addImm rd rn imm12 sh =>
    if rd == SP then
      if rn == SP then Int.ofNat (imm12.toNat <<< (if sh == 1#1 then 12 else 0)) else 1
    else 0
  | .subImm rd rn imm12 sh =>
    if rd == SP then
      if rn == SP then -Int.ofNat (imm12.toNat <<< (if sh == 1#1 then 12 else 0)) else 1
    else 0
  | _ => 0

/-- Emits code to print the low 4-bit hex nibble in `src` (masked with `0xf`) as ASCII to UART `X0`. -/
def emitHexNibble (src : Reg) : List Instr :=
  [ .movz X3 0xf#16 0#2,
    .andReg X2 src X3,
    .movz X3 10#16 0#2,
    .cmpReg X2 X3,
    .bCond Cond.CC 3#19,         -- if < 10, jump to +'0'
    .addImm X2 X2 87#12 0#1,     -- 'a' - 10 = 87
    .b 2#26,                     -- jump to str32
    .addImm X2 X2 48#12 0#1,     -- '0' = 48
    .str32 X2 X0 0#12 ]

/-- Verified bare-metal QEMU `virt` mini-kernel:
1. Initializes `SP = 0x4100_0000` (16-byte aligned).
2. Runs in-kernel binary search for `27` over `[5, 12, 19, 27, 34, 48, 61, 75]` (`X19 = 3`).
3. Runs in-kernel CRC-32C over `"123456789"` (`X20 = 0x83`).
4. Prints `"Rattle ARM64 BareKernel\nbsearch=3 crc32c=0x83 OK\n"` over PL011 UART0 (`0x0900_0000`).
5. Shuts down cleanly via PSCI `SYSTEM_OFF` (`0x8400_0008`, `hvc #0`). -/
def kernelInstrs : List Instr :=
  let bsearchBody := (bsearchInstrs 27).dropLast
  let crcBody := crc32cCheckInstrs.dropLast
  let okUart := emitUartBytes " OK\n"       -- 8 instrs
  let failUart := emitUartBytes " FAIL\n"   -- 12 instrs
  let toFail : BitVec 19 := BitVec.ofNat 19 (okUart.length + 2)
  let skipFail : BitVec 26 := BitVec.ofNat 26 (failUart.length + 1)
  [ .movz X1 0x4100#16 1#2,
    .addImm SP X1 0#12 0#1 ] ++
  bsearchBody ++
  [ .orrReg 19#5 XZR X0 ] ++
  crcBody ++
  [ .orrReg 20#5 XZR X0,
    .movz X0 0x0000#16 0#2,
    .movk X0 0x0900#16 1#2 ] ++
  emitUartBytes "Rattle ARM64 BareKernel\n" ++
  emitUartBytes "bsearch=" ++
  [ .addImm X2 19#5 48#12 0#1,
    .str32 X2 X0 0#12 ] ++
  emitUartBytes " crc32c=0x" ++
  [ .movz X4 4#16 0#2,
    .lsrReg X5 20#5 X4 ] ++
  emitHexNibble X5 ++
  emitHexNibble 20#5 ++
  [ .movz X3 3#16 0#2,
    .cmpReg 19#5 X3,
    .bCond Cond.NE (BitVec.ofNat 19 (okUart.length + 5)),
    .movz X3 0x83#16 0#2,
    .cmpReg 20#5 X3,
    .bCond Cond.NE toFail ] ++
  okUart ++
  [ .b skipFail ] ++
  failUart ++
  [ .movz X0 0x0008#16 0#2,
    .movk X0 0x8400#16 1#2,
    .hvc 0#16 ]

/-- Flat little-endian binary image bootable on `qemu-system-aarch64 -M virt -cpu cortex-a57 -nographic -kernel`. -/
def kernelFlatBin : ByteArray :=
  (kernelInstrs.flatMap fun i => u32ToBytesLE (encode i)).foldl ByteArray.push ByteArray.empty

/-! ### Machine-checked invariants -/

private theorem emitUartBytes_props (msg : String) :
    ∀ i ∈ emitUartBytes msg,
      usesReg X18 i = false ∧ instrSpDelta i = 0 ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
  intro i hi
  simp only [emitUartBytes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with ⟨b, _, rfl | rfl⟩ <;> simp [usesReg, instrSpDelta, writesReg, X18, X0, X1, X29, X30]

private theorem emitHexNibble_props (src : Reg) (h18 : src ≠ X18) :
    ∀ i ∈ emitHexNibble src,
      usesReg X18 i = false ∧ instrSpDelta i = 0 ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
  have h18' : src ≠ 18#5 := h18
  intro i hi
  simp only [emitHexNibble, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [usesReg, instrSpDelta, writesReg, X18, X0, X2, X3, X29, X30, SP, h18']

private theorem bsearchBody_props :
    ∀ i ∈ (bsearchInstrs 27).dropLast,
      usesReg X18 i = false ∧ instrSpDelta i % 16 = 0 ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
  have hsp : ∀ i ∈ (bsearchInstrs 27).dropLast, instrSpDelta i % 16 = 0 := by decide
  intro i hi
  have hmem : i ∈ bsearchInstrs 27 := (List.dropLast_sublist _).subset hi
  exact ⟨bsearch_no_x18 27 i hmem, hsp i hi, bsearch_preserves_fp_lr 27 i hmem⟩

private theorem crcBody_props :
    ∀ i ∈ crc32cCheckInstrs.dropLast,
      usesReg X18 i = false ∧ instrSpDelta i = 0 ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
  intro i hi
  have hmem : i ∈ crc32cCheckInstrs := (List.dropLast_sublist _).subset hi
  refine ⟨crc32c_no_x18 i hmem, ?_, crc32c_preserves_fp_lr i hmem⟩
  have hsp := crc32c_sp_untouched i hmem
  cases i <;> simp_all [instrSpDelta, writesReg]

private theorem kernel_drop2_eq :
    kernelInstrs.drop 2 =
      (bsearchInstrs 27).dropLast ++
      [ .orrReg 19#5 XZR X0 ] ++
      crc32cCheckInstrs.dropLast ++
      [ .orrReg 20#5 XZR X0,
        .movz X0 0x0000#16 0#2,
        .movk X0 0x0900#16 1#2 ] ++
      emitUartBytes "Rattle ARM64 BareKernel\n" ++
      emitUartBytes "bsearch=" ++
      [ .addImm X2 19#5 48#12 0#1,
        .str32 X2 X0 0#12 ] ++
      emitUartBytes " crc32c=0x" ++
      [ .movz X4 4#16 0#2,
        .lsrReg X5 20#5 X4 ] ++
      emitHexNibble X5 ++
      emitHexNibble 20#5 ++
      [ .movz X3 3#16 0#2,
        .cmpReg 19#5 X3,
        .bCond Cond.NE (BitVec.ofNat 19 ((emitUartBytes " OK\n").length + 5)),
        .movz X3 0x83#16 0#2,
        .cmpReg 20#5 X3,
        .bCond Cond.NE (BitVec.ofNat 19 ((emitUartBytes " OK\n").length + 2)) ] ++
      emitUartBytes " OK\n" ++
      [ .b (BitVec.ofNat 26 ((emitUartBytes " FAIL\n").length + 1)) ] ++
      emitUartBytes " FAIL\n" ++
      [ .movz X0 0x0008#16 0#2,
        .movk X0 0x8400#16 1#2,
        .hvc 0#16 ] := rfl

private theorem foldl_add_zero (l : List Instr) (h : ∀ i ∈ l, instrSpDelta i = 0) :
    (l.map instrSpDelta).foldl (· + ·) 0 = 0 := by
  have : ∀ (acc : Int) (xs : List Instr), (∀ i ∈ xs, instrSpDelta i = 0) →
      (xs.map instrSpDelta).foldl (· + ·) acc = acc := by
    intro acc xs hxs
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.foldl_cons, hxs x (List.mem_cons_self ..), Int.add_zero]
      exact ih acc (fun i hi => hxs i (List.mem_cons_of_mem x hi))
  exact this 0 l h

private theorem foldl_add_append (a b : List Instr) :
    ((a ++ b).map instrSpDelta).foldl (· + ·) 0 =
      (a.map instrSpDelta).foldl (· + ·) 0 + (b.map instrSpDelta).foldl (· + ·) 0 := by
  have hshift : ∀ (acc : Int) (xs : List Int), xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (acc + x), ih x, Int.add_assoc]
  rw [List.map_append, List.foldl_append, hshift]

private theorem kernel_drop2_props :
    ∀ i ∈ kernelInstrs.drop 2,
      usesReg X18 i = false ∧ instrSpDelta i % 16 = 0 ∧
      writesReg X29 i = false ∧ writesReg X30 i = false := by
  intro i hi
  rw [kernel_drop2_eq] at hi
  have h1 : ∀ x ∈ (bsearchInstrs 27).dropLast,
      usesReg X18 x = false ∧ instrSpDelta x % 16 = 0 ∧
      writesReg X29 x = false ∧ writesReg X30 x = false := bsearchBody_props
  have h2 : ∀ x ∈ crc32cCheckInstrs.dropLast,
      usesReg X18 x = false ∧ instrSpDelta x % 16 = 0 ∧
      writesReg X29 x = false ∧ writesReg X30 x = false := fun x hx =>
    ⟨(crcBody_props x hx).1, by rw [(crcBody_props x hx).2.1]; decide, (crcBody_props x hx).2.2⟩
  have h3 : ∀ (msg : String) x, x ∈ emitUartBytes msg →
      usesReg X18 x = false ∧ instrSpDelta x % 16 = 0 ∧
      writesReg X29 x = false ∧ writesReg X30 x = false := fun msg x hx =>
    ⟨(emitUartBytes_props msg x hx).1, by rw [(emitUartBytes_props msg x hx).2.1]; decide, (emitUartBytes_props msg x hx).2.2⟩
  have h4 : ∀ (r : Reg), r ≠ X18 → ∀ x ∈ emitHexNibble r,
      usesReg X18 x = false ∧ instrSpDelta x % 16 = 0 ∧
      writesReg X29 x = false ∧ writesReg X30 x = false := fun r hr x hx =>
    ⟨(emitHexNibble_props r hr x hx).1, by rw [(emitHexNibble_props r hr x hx).2.1]; decide, (emitHexNibble_props r hr x hx).2.2⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [or_assoc] at hi
  rcases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 i h
  · subst h; decide
  · exact h2 i h
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · exact h3 _ i h
  · exact h3 _ i h
  · subst h; decide
  · subst h; decide
  · exact h3 _ i h
  · subst h; decide
  · subst h; decide
  · exact h4 X5 (by decide) i h
  · exact h4 20#5 (by decide) i h
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · subst h; decide
  · exact h3 _ i h
  · subst h; decide
  · exact h3 _ i h
  · subst h; decide
  · subst h; decide
  · subst h; decide

theorem kernel_decode_encode : ∀ i ∈ kernelInstrs, decode (encode i) = some i :=
  fun i _ => decode_encode i

theorem kernel_no_x18 : ∀ i ∈ kernelInstrs, usesReg X18 i = false := by
  intro i hi
  have h : i ∈ [ .movz X1 0x4100#16 1#2, .addImm SP X1 0#12 0#1 ] ∨ i ∈ kernelInstrs.drop 2 := by
    rw [show kernelInstrs = [ .movz X1 0x4100#16 1#2, .addImm SP X1 0#12 0#1 ] ++ kernelInstrs.drop 2 from rfl] at hi
    exact List.mem_append.mp hi
  rcases h with hinit | hrest
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hinit
    rcases hinit with rfl | rfl <;> decide
  · exact (kernel_drop2_props i hrest).1

theorem kernel_sp_aligned_16 :
    ∀ i ∈ kernelInstrs.drop 2, instrSpDelta i % 16 = 0 :=
  fun i hi => (kernel_drop2_props i hi).2.1

theorem kernel_preserves_fp_lr :
    ∀ i ∈ kernelInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by
  intro i hi
  have h : i ∈ [ .movz X1 0x4100#16 1#2, .addImm SP X1 0#12 0#1 ] ∨ i ∈ kernelInstrs.drop 2 := by
    rw [show kernelInstrs = [ .movz X1 0x4100#16 1#2, .addImm SP X1 0#12 0#1 ] ++ kernelInstrs.drop 2 from rfl] at hi
    exact List.mem_append.mp hi
  rcases h with hinit | hrest
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hinit
    rcases hinit with rfl | rfl <;> decide
  · exact (kernel_drop2_props i hrest).2.2

theorem kernel_sp_balanced_after_init :
    ((kernelInstrs.drop 2).map instrSpDelta).foldl (· + ·) 0 = 0 := by
  rw [kernel_drop2_eq]
  simp only [foldl_add_append]
  have hb : (((bsearchInstrs 27).dropLast).map instrSpDelta).foldl (· + ·) 0 = 0 := by
    decide
  rw [hb,
      foldl_add_zero crc32cCheckInstrs.dropLast (fun i hi => (crcBody_props i hi).2.1),
      foldl_add_zero (emitUartBytes "Rattle ARM64 BareKernel\n") (fun i hi => (emitUartBytes_props _ i hi).2.1),
      foldl_add_zero (emitUartBytes "bsearch=") (fun i hi => (emitUartBytes_props _ i hi).2.1),
      foldl_add_zero (emitUartBytes " crc32c=0x") (fun i hi => (emitUartBytes_props _ i hi).2.1),
      foldl_add_zero (emitHexNibble X5) (fun i hi => (emitHexNibble_props X5 (by decide) i hi).2.1),
      foldl_add_zero (emitHexNibble 20#5) (fun i hi => (emitHexNibble_props 20#5 (by decide) i hi).2.1),
      foldl_add_zero (emitUartBytes " OK\n") (fun i hi => (emitUartBytes_props _ i hi).2.1),
      foldl_add_zero (emitUartBytes " FAIL\n") (fun i hi => (emitUartBytes_props _ i hi).2.1)]
  decide

#print axioms kernel_decode_encode
#print axioms kernel_no_x18
#print axioms kernel_sp_aligned_16
#print axioms kernel_preserves_fp_lr
#print axioms kernel_sp_balanced_after_init

end Arm64.BareKernel
