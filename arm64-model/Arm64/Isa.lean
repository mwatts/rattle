-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

namespace Arm64

/-- AArch64 5-bit register index (`0..30` = `X0..X30`, `31` = `SP` or `XZR` by context). -/
abbrev Reg := BitVec 5

def X0 : Reg := 0#5
def X1 : Reg := 1#5
def X2 : Reg := 2#5
def X3 : Reg := 3#5
def X4 : Reg := 4#5
def X5 : Reg := 5#5
def X6 : Reg := 6#5
def X7 : Reg := 7#5
def X8 : Reg := 8#5
def X9 : Reg := 9#5
def X10 : Reg := 10#5
def X11 : Reg := 11#5
def X29 : Reg := 29#5
def X30 : Reg := 30#5
def SP : Reg := 31#5
def XZR : Reg := 31#5

/-- AArch64 4-bit condition code (`EQ=0..AL=14`). -/
abbrev Cond := BitVec 4

def Cond.EQ : Cond := 0#4
def Cond.NE : Cond := 1#4
def Cond.CS : Cond := 2#4
def Cond.CC : Cond := 3#4
def Cond.MI : Cond := 4#4
def Cond.PL : Cond := 5#4
def Cond.VS : Cond := 6#4
def Cond.VC : Cond := 7#4
def Cond.HI : Cond := 8#4
def Cond.LS : Cond := 9#4
def Cond.GE : Cond := 10#4
def Cond.LT : Cond := 11#4
def Cond.GT : Cond := 12#4
def Cond.LE : Cond := 13#4
def Cond.AL : Cond := 14#4

/-- Minimal 32-bit AArch64 instruction subset with exact field widths. -/
inductive Instr where
  | movz (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2)
  | movk (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2)
  | addImm (rd rn : Reg) (imm12 : BitVec 12) (sh : BitVec 1)
  | subImm (rd rn : Reg) (imm12 : BitVec 12) (sh : BitVec 1)
  | subsImm (rd rn : Reg) (imm12 : BitVec 12) (sh : BitVec 1)
  | addReg (rd rn rm : Reg)
  | subReg (rd rn rm : Reg)
  | mul (rd rn rm : Reg)
  | andReg (rd rn rm : Reg)
  | orrReg (rd rn rm : Reg)
  | eorReg (rd rn rm : Reg)
  | lslReg (rd rn rm : Reg)
  | lsrReg (rd rn rm : Reg)
  | udiv (rd rn rm : Reg)
  | cmpReg (rn rm : Reg)
  | ldr64 (rt rn : Reg) (imm12 : BitVec 12)
  | str64 (rt rn : Reg) (imm12 : BitVec 12)
  | str32 (rt rn : Reg) (imm12 : BitVec 12)
  | b (imm26 : BitVec 26)
  | bl (imm26 : BitVec 26)
  | bCond (cond : Cond) (imm19 : BitVec 19)
  | svc (imm16 : BitVec 16)
  | hvc (imm16 : BitVec 16)
  | ret (rn : Reg)
  deriving DecidableEq, Repr

/-- Encodes an `Instr` into its 32-bit little-endian AArch64 machine word. -/
def encodeBV : Instr → BitVec 32
  | .movz rd imm16 hw => 0x1a5#9 ++ hw ++ imm16 ++ rd
  | .movk rd imm16 hw => 0x1e5#9 ++ hw ++ imm16 ++ rd
  | .addImm rd rn imm12 sh => 0x122#9 ++ sh ++ imm12 ++ rn ++ rd
  | .subImm rd rn imm12 sh => 0x1a2#9 ++ sh ++ imm12 ++ rn ++ rd
  | .subsImm rd rn imm12 sh => 0x1e2#9 ++ sh ++ imm12 ++ rn ++ rd
  | .addReg rd rn rm => 0x458#11 ++ rm ++ 0#6 ++ rn ++ rd
  | .subReg rd rn rm => 0x658#11 ++ rm ++ 0#6 ++ rn ++ rd
  | .mul rd rn rm => 0x4d8#11 ++ rm ++ 0x1f#6 ++ rn ++ rd
  | .andReg rd rn rm => 0x450#11 ++ rm ++ 0#6 ++ rn ++ rd
  | .orrReg rd rn rm => 0x550#11 ++ rm ++ 0#6 ++ rn ++ rd
  | .eorReg rd rn rm => 0x650#11 ++ rm ++ 0#6 ++ rn ++ rd
  | .lslReg rd rn rm => 0x4d6#11 ++ rm ++ 0x08#6 ++ rn ++ rd
  | .lsrReg rd rn rm => 0x4d6#11 ++ rm ++ 0x09#6 ++ rn ++ rd
  | .udiv rd rn rm => 0x4d6#11 ++ rm ++ 0x02#6 ++ rn ++ rd
  | .cmpReg rn rm => 0x758#11 ++ rm ++ 0#6 ++ rn ++ 0x1f#5
  | .ldr64 rt rn imm12 => 0x3e5#10 ++ imm12 ++ rn ++ rt
  | .str64 rt rn imm12 => 0x3e4#10 ++ imm12 ++ rn ++ rt
  | .str32 rt rn imm12 => 0x2e4#10 ++ imm12 ++ rn ++ rt
  | .b imm26 => 0x05#6 ++ imm26
  | .bl imm26 => 0x25#6 ++ imm26
  | .bCond cond imm19 => 0x54#8 ++ imm19 ++ 0#1 ++ cond
  | .svc imm16 => 0x6a0#11 ++ imm16 ++ 0x01#5
  | .hvc imm16 => 0x6a0#11 ++ imm16 ++ 0x02#5
  | .ret rn => 0x3597c0#22 ++ rn ++ 0#5

def encode (i : Instr) : UInt32 :=
  UInt32.ofBitVec (encodeBV i)

/-- Decodes a 32-bit AArch64 machine word back into `Instr`. -/
def decodeBV (w : BitVec 32) : Option Instr :=
  let op6 := w.extractLsb' 26 6
  let op8 := w.extractLsb' 24 8
  let op9 := w.extractLsb' 23 9
  let op10 := w.extractLsb' 22 10
  let op11 := w.extractLsb' 21 11
  let op22 := w.extractLsb' 10 22
  let mid6 := w.extractLsb' 10 6
  let rd := w.extractLsb' 0 5
  let rn := w.extractLsb' 5 5
  let rm := w.extractLsb' 16 5
  if op6 = 0x05#6 then
    some (.b (w.extractLsb' 0 26))
  else if op6 = 0x25#6 then
    some (.bl (w.extractLsb' 0 26))
  else if op8 = 0x54#8 ∧ w.extractLsb' 4 1 = 0#1 then
    some (.bCond (w.extractLsb' 0 4) (w.extractLsb' 5 19))
  else if op9 = 0x1a5#9 then
    some (.movz rd (w.extractLsb' 5 16) (w.extractLsb' 21 2))
  else if op9 = 0x1e5#9 then
    some (.movk rd (w.extractLsb' 5 16) (w.extractLsb' 21 2))
  else if op9 = 0x122#9 then
    some (.addImm rd rn (w.extractLsb' 10 12) (w.extractLsb' 22 1))
  else if op9 = 0x1a2#9 then
    some (.subImm rd rn (w.extractLsb' 10 12) (w.extractLsb' 22 1))
  else if op9 = 0x1e2#9 then
    some (.subsImm rd rn (w.extractLsb' 10 12) (w.extractLsb' 22 1))
  else if op10 = 0x3e5#10 then
    some (.ldr64 rd rn (w.extractLsb' 10 12))
  else if op10 = 0x3e4#10 then
    some (.str64 rd rn (w.extractLsb' 10 12))
  else if op10 = 0x2e4#10 then
    some (.str32 rd rn (w.extractLsb' 10 12))
  else if op11 = 0x458#11 ∧ mid6 = 0#6 then
    some (.addReg rd rn rm)
  else if op11 = 0x658#11 ∧ mid6 = 0#6 then
    some (.subReg rd rn rm)
  else if op11 = 0x4d8#11 ∧ mid6 = 0x1f#6 then
    some (.mul rd rn rm)
  else if op11 = 0x450#11 ∧ mid6 = 0#6 then
    some (.andReg rd rn rm)
  else if op11 = 0x550#11 ∧ mid6 = 0#6 then
    some (.orrReg rd rn rm)
  else if op11 = 0x650#11 ∧ mid6 = 0#6 then
    some (.eorReg rd rn rm)
  else if op11 = 0x4d6#11 ∧ mid6 = 0x08#6 then
    some (.lslReg rd rn rm)
  else if op11 = 0x4d6#11 ∧ mid6 = 0x09#6 then
    some (.lsrReg rd rn rm)
  else if op11 = 0x4d6#11 ∧ mid6 = 0x02#6 then
    some (.udiv rd rn rm)
  else if op11 = 0x758#11 ∧ mid6 = 0#6 ∧ rd = 0x1f#5 then
    some (.cmpReg rn rm)
  else if op11 = 0x6a0#11 ∧ rd = 0x01#5 then
    some (.svc (w.extractLsb' 5 16))
  else if op11 = 0x6a0#11 ∧ rd = 0x02#5 then
    some (.hvc (w.extractLsb' 5 16))
  else if op22 = 0x3597c0#22 ∧ rd = 0#5 then
    some (.ret rn)
  else
    none

def decode (w : UInt32) : Option Instr :=
  decodeBV w.toBitVec

local macro "peel_extract_conv" : conv =>
  `(conv| repeat (first
    | rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    | rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
    | rw [BitVec.extractLsb'_eq_self]))

local macro "peel_extract" : tactic =>
  `(tactic| repeat' (first
    | rw [BitVec.extractLsb'_append_eq_of_le (by omega)]
    | rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
    | rw [BitVec.extractLsb'_eq_self]))

theorem decode_encodeBV (i : Instr) : decodeBV (encodeBV i) = some i := by
  cases i <;> (
    dsimp [decodeBV, encodeBV]
    repeat' (
      conv =>
        lhs
        arg 1
        peel_extract_conv
      first
        | (rw [ite_eq_right]; case hnc => first | simp | decide | (simp; decide))
        | (rw [ite_eq_left]; case hc => first | simp | decide | (simp; decide))
    )
    peel_extract)

theorem decode_encode (i : Instr) : decode (encode i) = some i := by
  simpa [decode, encode] using decode_encodeBV i

#print axioms decode_encode

end Arm64
