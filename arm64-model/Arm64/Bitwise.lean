-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO

namespace Arm64.Bitwise

open Arm64
open Arm64.MachO

/-- Castagnoli CRC-32C reversed polynomial (`0x82f63b78`). -/
def CRC32C_POLY : UInt64 := 0x82f63b78

/-- One bit step of Castagnoli CRC-32C. -/
def crc32cStepBit (c : UInt64) : UInt64 :=
  if (c &&& 1) == 1 then (c >>> 1) ^^^ CRC32C_POLY else c >>> 1

/-- Reference 1-byte CRC-32C step using only bitwise ops. -/
def crc32cStepByte (crc : UInt64) (b : UInt8) : UInt64 :=
  let c := crc ^^^ b.toUInt64
  crc32cStepBit (crc32cStepBit (crc32cStepBit (crc32cStepBit
    (crc32cStepBit (crc32cStepBit (crc32cStepBit (crc32cStepBit c)))))))

/-- Reference CRC-32C over a byte list. -/
def crc32cRef (bs : List UInt8) : UInt64 :=
  let init : UInt64 := 0xffffffff
  let final := bs.foldl crc32cStepByte init
  (final ^^^ 0xffffffff) &&& 0xffffffff

/-- Reference `bitMix` exercising `^^^`, `>>>`, `|||`, `&&&`, `<<<`, and unsigned `/`. -/
def bitMixRef (x : UInt64) : UInt64 :=
  let a := (x ^^^ (x >>> 3)) ||| 0x0f
  let b := (a &&& 0xff) <<< 2
  b / 7

/-- Compiles a `bitMix(x)` Darwin `_main` exercising `andReg`, `orrReg`, `eorReg`, `lslReg`, `lsrReg`, and `udiv`. -/
def bitMixInstrs (x : BitVec 16 := 42#16) : List Instr :=
  [ .movz X0 x 0#2,
    .movz X1 3#16 0#2,
    .lsrReg X2 X0 X1,      -- X2 = x >>> 3
    .eorReg X0 X0 X2,      -- X0 = x ^^^ (x >>> 3)
    .movz X1 0x0f#16 0#2,
    .orrReg X0 X0 X1,      -- X0 = a ||| 0x0f
    .movz X1 0xff#16 0#2,
    .andReg X0 X0 X1,      -- X0 = a &&& 0xff
    .movz X1 2#16 0#2,
    .lslReg X0 X0 X1,      -- X0 = b <<< 2
    .movz X1 7#16 0#2,
    .udiv X0 X0 X1,        -- X0 = b / 7
    .ret X30 ]

/-- Tests ARM64 `UDIV X0, X0, XZR` (division by zero must return `0` without trapping). -/
def udivZeroInstrs : List Instr :=
  [ .movz X0 42#16 0#2,
    .movz X1 0#16 0#2,
    .udiv X0 X0 X1,
    .ret X30 ]

/-- Emits one unrolled CRC-32C byte update (`X0` = crc, `X1` = byte, clobbers `X2..X5`). -/
def emitCrc32cByte (b : BitVec 16) : List Instr :=
  [ .movz X1 b 0#2,
    .eorReg X0 X0 X1,      -- crc ^= byte
    .movz X2 0#16 0#2,     -- bit = 0
    -- loop [3]: if bit >= 8, jump to [12] (exit byte loop)
    .cmpReg X2 X6,         -- [3] X6 = 8
    .bCond Cond.CS 8#19,   -- [4] 4 + 8 = 12
    .andReg X3 X0 X7,      -- X3 = crc & 1 (X7 = 1)
    .lsrReg X0 X0 X7,      -- crc >>= 1
    .cmpReg X3 XZR,
    .bCond Cond.EQ 2#19,   -- skip xor if bit was 0
    .eorReg X0 X0 X5,      -- X5 = CRC32C_POLY
    .addImm X2 X2 1#12 0#1,
    .b (BitVec.ofInt 26 (-8)) ]

/-- Computes full CRC-32C (`0xe3069283`) over `"123456789"` and returns its low byte (`0x83 = 131`). -/
def crc32cCheckInstrs : List Instr :=
  [ .movz X0 0xffff#16 0#2,
    .movk X0 0xffff#16 1#2, -- crc = 0xffffffff
    .movz X5 0x3b78#16 0#2,
    .movk X5 0x82f6#16 1#2, -- X5 = 0x82f63b78
    .movz X6 8#16 0#2,      -- X6 = 8
    .movz X7 1#16 0#2 ] ++  -- X7 = 1
  ([0x31#16, 0x32#16, 0x33#16, 0x34#16, 0x35#16, 0x36#16, 0x37#16, 0x38#16, 0x39#16].flatMap emitCrc32cByte) ++
  [ .movz X1 0xffff#16 0#2,
    .movk X1 0xffff#16 1#2,
    .eorReg X0 X0 X1,       -- final ^= 0xffffffff
    .movz X2 0xff#16 0#2,
    .andReg X0 X0 X2,       -- return low byte (0x83 = 131)
    .ret X30 ]

/-- Mach-O `MH_OBJECT` for `bitMix(42)`. -/
def bitMixMachO : ByteArray :=
  buildMachO64 ((bitMixInstrs 42#16).map encode)

/-- Mach-O `MH_OBJECT` for `udivZero`. -/
def udivZeroMachO : ByteArray :=
  buildMachO64 (udivZeroInstrs.map encode)

/-- Mach-O `MH_OBJECT` for `crc32c("123456789") & 0xff`. -/
def crc32cCheckMachO : ByteArray :=
  buildMachO64 (crc32cCheckInstrs.map encode)

/-! ### Machine-checked invariants & reference values -/

theorem bitMix_decode_encode : ∀ i ∈ bitMixInstrs 42#16, decode (encode i) = some i :=
  fun i _ => decode_encode i

theorem udivZero_decode_encode : ∀ i ∈ udivZeroInstrs, decode (encode i) = some i :=
  fun i _ => decode_encode i

theorem crc32c_decode_encode : ∀ i ∈ crc32cCheckInstrs, decode (encode i) = some i :=
  fun i _ => decode_encode i

theorem bitMix_no_x18 : ∀ i ∈ bitMixInstrs 42#16, usesReg X18 i = false := by decide
theorem udivZero_no_x18 : ∀ i ∈ udivZeroInstrs, usesReg X18 i = false := by decide
theorem crc32c_no_x18 : ∀ i ∈ crc32cCheckInstrs, usesReg X18 i = false := by decide

theorem bitMix_preserves_fp_lr :
    ∀ i ∈ bitMixInstrs 42#16, writesReg X29 i = false ∧ writesReg X30 i = false := by decide
theorem udivZero_preserves_fp_lr :
    ∀ i ∈ udivZeroInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by decide
theorem crc32c_preserves_fp_lr :
    ∀ i ∈ crc32cCheckInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by decide

theorem bitMix_sp_untouched : ∀ i ∈ bitMixInstrs 42#16, writesReg SP i = false := by decide
theorem udivZero_sp_untouched : ∀ i ∈ udivZeroInstrs, writesReg SP i = false := by decide
theorem crc32c_sp_untouched : ∀ i ∈ crc32cCheckInstrs, writesReg SP i = false := by decide

theorem bitMix_instr_preserved (k : Nat) (hk : k < (bitMixInstrs 42#16).length) :
    ((buildMachO64Bytes ((bitMixInstrs 42#16).map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode (bitMixInstrs 42#16)[k]) :=
  buildMachO64_instr_preserved (bitMixInstrs 42#16) k hk

theorem udivZero_instr_preserved (k : Nat) (hk : k < udivZeroInstrs.length) :
    ((buildMachO64Bytes (udivZeroInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode udivZeroInstrs[k]) :=
  buildMachO64_instr_preserved udivZeroInstrs k hk

theorem crc32c_instr_preserved (k : Nat) (hk : k < crc32cCheckInstrs.length) :
    ((buildMachO64Bytes (crc32cCheckInstrs.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode crc32cCheckInstrs[k]) :=
  buildMachO64_instr_preserved crc32cCheckInstrs k hk

theorem bitMixRef_42 : bitMixRef 42 = 26 := by
  simp [bitMixRef]

theorem crc32cRef_123456789 :
    crc32cRef [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39] = 0xe3069283 := by
  simp [crc32cRef, crc32cStepByte, crc32cStepBit, CRC32C_POLY]

/-! ### Operational-semantics execution correctness (`Arm64.run`) -/

/-- Executes `prog` from `base` on a register-only initial state (memory holds encoded `prog`). -/
def execState (prog : List Instr) (base : UInt64 := 0x1000) : State :=
  { regs := fun _ => 0
    sp := 0x10000
    pc := base
    mem := loadBytes (fun _ => 0) base (encodeInstrs prog) }

private theorem codeLoaded_execState (prog : List Instr) (base : UInt64)
    (hbound : base.toNat + 4 * prog.length ≤ 2 ^ 64) :
    ∀ (k : Nat) (hk : k < prog.length),
      readU32 (execState prog base).mem (base + UInt64.ofNat (4 * k)) = encode prog[k] :=
  fun k hk => readU32_loadBytes_encodeInstrs (fun _ => 0) base prog k hk hbound

private theorem step_instr (s : State) (prog : List Instr) (base : UInt64) (idx : Nat)
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * idx))
    (hidx : idx < prog.length)
    (hcode : ∀ (k : Nat) (hk : k < prog.length),
      readU32 s.mem (base + UInt64.ofNat (4 * k)) = encode prog[k]) :
    step s = exec prog[idx] s := by
  simp only [step, hhalted, Bool.false_eq_true, ↓reduceIte, hpc, hcode idx hidx, decode_encode]

private def isPureLinear : Instr → Bool
  | .movz _ _ _ | .movk _ _ _ | .addImm _ _ _ _ | .subImm _ _ _ _
  | .addReg _ _ _ | .subReg _ _ _ | .mul _ _ _ | .andReg _ _ _
  | .orrReg _ _ _ | .eorReg _ _ _ | .lslReg _ _ _ | .lsrReg _ _ _
  | .udiv _ _ _ | .cmpReg _ _ => true
  | _ => false

private theorem pureLinear_props (i : Instr) (s : State) (hi : isPureLinear i = true) :
    (exec i s).halted = s.halted ∧ (exec i s).mem = s.mem ∧ (exec i s).pc = s.pc + 4 := by
  cases i <;> simp only [isPureLinear] at hi
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · refine ⟨?_, ?_, rfl⟩ <;> (dsimp only [exec, State.setRegSP]; split <;> simp)
  · refine ⟨?_, ?_, rfl⟩ <;> (dsimp only [exec, State.setRegSP]; split <;> simp)
  · exact False.elim (Bool.false_ne_true hi)
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · exact ⟨halted_setReg .., mem_setReg .., rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  all_goals exact False.elim (Bool.false_ne_true hi)

private theorem run_pureLinear_at (prog : List Instr) (base : UInt64) (idx : Nat)
    (xs : List Instr) (s : State)
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * idx))
    (hbound : base.toNat + 4 * (idx + xs.length) < 2 ^ 64)
    (hlen : idx + xs.length ≤ prog.length)
    (hcode : ∀ (k : Nat) (hk : k < prog.length),
      readU32 s.mem (base + UInt64.ofNat (4 * k)) = encode prog[k])
    (hsub : ∀ (j : Nat) (hj : j < xs.length), prog[idx + j]'(by omega) = xs[j])
    (hpure : ∀ i ∈ xs, isPureLinear i = true) :
    run xs.length s = xs.foldl (fun st i => exec i st) s ∧
    (run xs.length s).halted = false ∧
    (run xs.length s).mem = s.mem ∧
    (run xs.length s).pc = base + UInt64.ofNat (4 * (idx + xs.length)) := by
  induction xs generalizing idx s with
  | nil => simp [run, hhalted, hpc]
  | cons x rest ih =>
    have hx_pure : isPureLinear x = true := hpure x (by simp)
    have hstep0 : step s = exec x s := by
      have h := step_instr s prog base idx hhalted hpc (by simp at hlen; omega) hcode
      have hs := hsub 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at hs
      rw [hs] at h; exact h
    obtain ⟨hh', hm', hp'⟩ := pureLinear_props x s hx_pure
    have hpc1 : (exec x s).pc = base + UInt64.ofNat (4 * (idx + 1)) := by
      rw [hp', hpc]; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (4 : UInt64).toNat = 4 from rfl]
      simp only [List.length_cons] at hbound; omega
    have hrun_eq : run (x :: rest).length s = run rest.length (exec x s) := by
      change run (rest.length + 1) s = _
      rw [run, hstep0]
    have hsub' : ∀ (j : Nat) (hj : j < rest.length), prog[idx + 1 + j]'(by simp at hlen; omega) = rest[j] := by
      intro j hj
      have hs := hsub (j + 1) (by simp; omega)
      simp only [show idx + (j + 1) = idx + 1 + j by omega, List.getElem_cons_succ] at hs
      exact hs
    obtain ⟨hres, hrh, hrm, hrp⟩ := ih (idx + 1) (exec x s)
      (by rw [hh', hhalted]) hpc1
      (by simp at hbound; omega) (by simp at hlen; omega)
      (by rw [hm']; exact hcode) hsub'
      (fun i hi => hpure i (by simp [hi]))
    rw [hrun_eq]
    refine ⟨by simpa [List.foldl_cons] using hres, hrh, by rw [hrm, hm'], ?_⟩
    rw [hrp]
    congr 2
    simp only [List.length_cons]; omega

private theorem getReg_setPc (s : State) (p : UInt64) (r : Reg) :
    ({ s with pc := p } : State).getReg r = s.getReg r := rfl

private theorem ex_setReg_getReg_same (s : State) (r : Reg) (v : UInt64) (hr : r.toNat < 31) :
    ({ s.setReg r v with pc := s.pc + 4 } : State).getReg r = v :=
  getReg_setReg_same s r v hr

private theorem ex_setReg_getReg_ne (s : State) (r r' : Reg) (v : UInt64) (hne : r ≠ r') :
    ({ s.setReg r v with pc := s.pc + 4 } : State).getReg r' = s.getReg r' :=
  getReg_setReg_ne s r r' v hne

theorem udivZero_exec_correct :
    (run 3 (execState udivZeroInstrs 0x1000)).getReg X0 = 0 := by
  let xs : List Instr := [.movz X0 42#16 0#2, .movz X1 0#16 0#2, .udiv X0 X0 X1]
  have ⟨heq, _, _, _⟩ := run_pureLinear_at udivZeroInstrs 0x1000 0 xs
    (execState udivZeroInstrs 0x1000) rfl (by decide) (by decide) (by decide)
    (codeLoaded_execState udivZeroInstrs 0x1000 (by decide))
    (by decide) (by decide)
  change (run xs.length (execState udivZeroInstrs 0x1000)).getReg X0 = 0
  rw [heq]
  simp only [xs, List.foldl_cons, List.foldl_nil, exec, getReg_setPc,
             getReg_setReg_same _ _ _ (by decide : X0.toNat < 31),
             getReg_setReg_same _ _ _ (by decide : X1.toNat < 31)]
  decide

theorem bitMix_exec_correct :
    (run 12 (execState (bitMixInstrs 42#16) 0x1000)).getReg X0 = bitMixRef 42 := by
  let xs : List Instr :=
    [ .movz X0 42#16 0#2,
      .movz X1 3#16 0#2,
      .lsrReg X2 X0 X1,
      .eorReg X0 X0 X2,
      .movz X1 0x0f#16 0#2,
      .orrReg X0 X0 X1,
      .movz X1 0xff#16 0#2,
      .andReg X0 X0 X1,
      .movz X1 2#16 0#2,
      .lslReg X0 X0 X1,
      .movz X1 7#16 0#2,
      .udiv X0 X0 X1 ]
  have ⟨heq, _, _, _⟩ := run_pureLinear_at (bitMixInstrs 42#16) 0x1000 0 xs
    (execState (bitMixInstrs 42#16) 0x1000) rfl (by decide) (by decide) (by decide)
    (codeLoaded_execState (bitMixInstrs 42#16) 0x1000 (by decide))
    (by decide) (by decide)
  change (run xs.length (execState (bitMixInstrs 42#16) 0x1000)).getReg X0 = _
  rw [heq, bitMixRef_42]
  simp only [xs, List.foldl_cons, List.foldl_nil, exec,
             getReg_setPc,
             getReg_setReg_same _ _ _ (by decide : X0.toNat < 31),
             getReg_setReg_same _ _ _ (by decide : X1.toNat < 31),
             getReg_setReg_same _ _ _ (by decide : X2.toNat < 31),
             getReg_setReg_ne _ _ _ _ (by decide : X1 ≠ X0),
             getReg_setReg_ne _ _ _ _ (by decide : X2 ≠ X0)]
  decide


#print axioms bitMix_no_x18
#print axioms udivZero_no_x18
#print axioms crc32c_no_x18
#print axioms bitMix_preserves_fp_lr
#print axioms crc32c_preserves_fp_lr
#print axioms crc32c_sp_untouched
#print axioms crc32c_instr_preserved
#print axioms bitMixRef_42
#print axioms crc32cRef_123456789
#print axioms udivZero_exec_correct
#print axioms bitMix_exec_correct

/-- Builds a Mach-O `MH_OBJECT` executing a single bitwise/`udiv` test case `(op, a, b)` for differential fuzzing. -/
def emitBitwiseCaseMachO (op : String) (a b : UInt64) : Option (ByteArray × UInt64) :=
  let loadImm (rd : Reg) (n : UInt64) : List Instr :=
    [ .movz rd (BitVec.ofNat 16 n.toNat) 0#2,
      .movk rd (BitVec.ofNat 16 (n >>> 16).toNat) 1#2,
      .movk rd (BitVec.ofNat 16 (n >>> 32).toNat) 2#2,
      .movk rd (BitVec.ofNat 16 (n >>> 48).toNat) 3#2 ]
  match op with
  | "and" =>
    let instrs := loadImm X0 a ++ loadImm X1 b ++ [.andReg X0 X0 X1, .ret X30]
    some (buildMachO64 (instrs.map encode), a &&& b)
  | "orr" =>
    let instrs := loadImm X0 a ++ loadImm X1 b ++ [.orrReg X0 X0 X1, .ret X30]
    some (buildMachO64 (instrs.map encode), a ||| b)
  | "eor" =>
    let instrs := loadImm X0 a ++ loadImm X1 b ++ [.eorReg X0 X0 X1, .ret X30]
    some (buildMachO64 (instrs.map encode), a ^^^ b)
  | "lsl" =>
    let sh := b &&& 63
    let instrs := loadImm X0 a ++ loadImm X1 sh ++ [.lslReg X0 X0 X1, .ret X30]
    some (buildMachO64 (instrs.map encode), a <<< sh)
  | "lsr" =>
    let sh := b &&& 63
    let instrs := loadImm X0 a ++ loadImm X1 sh ++ [.lsrReg X0 X0 X1, .ret X30]
    some (buildMachO64 (instrs.map encode), a >>> sh)
  | "udiv" =>
    let instrs := loadImm X0 a ++ loadImm X1 b ++ [.udiv X0 X0 X1, .ret X30]
    some (buildMachO64 (instrs.map encode), if b == 0 then 0 else a / b)
  | _ => none

end Arm64.Bitwise
