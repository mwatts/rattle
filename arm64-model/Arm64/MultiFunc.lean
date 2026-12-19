-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.DarwinAbi

namespace Arm64.MultiFunc

open Arm64
open Arm64.MachO
open Arm64.DarwinAbi

/-- `_main`: saves `x29`/`x30`, passes `12` in `x0`, calls `_helper` via `BRANCH26` reloc, restores and returns. -/
def mainInstrs : List DarwinWord :=
  [ .stpFpLrPre,                          -- [0] offset 0:  sp -= 16, save x29, x30
    .verified (.addImm X29 SP 0#12 0#1),  -- [1] offset 4:  mov x29, sp
    .verified (.movz X0 12#16 0#2),       -- [2] offset 8:  arg0 = 12
    .verified (.bl 0#26),                 -- [3] offset 12: bl _helper (BRANCH26 -> sym 1)
    .ldpFpLrPost,                         -- [4] offset 16: restore x29, x30, sp += 16
    .verified (.ret X30) ]                -- [5] offset 20: return x0

/-- `_helper(x) = x * 3 + 7` (`helper(12) = 43`). -/
def helperInstrs : List Instr :=
  [ .movz X1 3#16 0#2,
    .mul X0 X0 X1,
    .addImm X0 X0 7#12 0#1,
    .ret X30 ]

/-- All instructions in `__TEXT,__text` (`_main` followed immediately by `_helper`). -/
def allInstrs : List DarwinWord :=
  mainInstrs ++ helperInstrs.map DarwinWord.verified

/-- Encoded 32-bit machine words for `__TEXT,__text`. -/
def allWords : List UInt32 :=
  allInstrs.map encodeDarwinWord

/-- Byte offset of `_helper` inside `__TEXT,__text` (`24 = 0x18`). -/
def helperOffsetBytes : Nat := 4 * mainInstrs.length

/-- Single `ARM64_RELOC_BRANCH26` relocation patching `_main`'s `bl` at offset `12` to `_helper` (sym `1`). -/
def relocs : List RelocInfo :=
  [ { address := 12, symbolNum := 1, pcRel := true, length := 2, extern := true, relocType := ARM64_RELOC_BRANCH26 } ]

/-- Symbol table entries exporting both `_main` (`0x00`) and `_helper` (`0x18`) in `__TEXT,__text`. -/
def syms : List SymEntry :=
  [ { name := "_main",   nType := 0x0f, nSect := 1, nValue := 0 },
    { name := "_helper", nType := 0x0f, nSect := 1, nValue := UInt64.ofNat helperOffsetBytes } ]

private def u16LE (v : UInt16) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8]

private def u64LE (v : UInt64) : List UInt8 :=
  u32LE v.toUInt32 ++ u32LE (v >>> 32).toUInt32

private def fixedName16 (s : String) : List UInt8 :=
  let bs := s.toUTF8.toList
  (bs.take 16) ++ List.replicate (16 - min bs.length 16) 0

private def encodeReloc (r : RelocInfo) : List UInt8 :=
  let flags : UInt32 :=
    (r.symbolNum &&& (0x00ffffff : UInt32)) |||
    (((if r.pcRel then (1 : UInt32) else 0) : UInt32) <<< 24) |||
    ((r.length &&& (0x3 : UInt32)) <<< 25) |||
    (((if r.extern then (1 : UInt32) else 0) : UInt32) <<< 27) |||
    ((r.relocType &&& (0xf : UInt32)) <<< 28)
  u32LE r.address ++ u32LE flags

private def encodeSymTable (entries : List SymEntry) : List UInt8 × List UInt8 := Id.run do
  let mut symBytes : List UInt8 := []
  let mut strBytes : List UInt8 := [0]
  for s in entries do
    let strx := UInt32.ofNat strBytes.length
    strBytes := strBytes ++ s.name.toUTF8.toList ++ [0]
    symBytes := symBytes ++ u32LE strx ++ [s.nType, s.nSect] ++ u16LE s.nDesc ++ u64LE s.nValue
  return (symBytes, strBytes)

/-- Encodes the 232-byte single-section Mach-O header and load commands (`LC_SEGMENT_64`, `LC_BUILD_VERSION`, `LC_SYMTAB`). -/
def multiFuncHeaderBytes (codeSize numRelocs numSyms symBytesLen strBytesLen : Nat) : List UInt8 :=
  let rawEnd := MACHO_CODE_OFFSET + codeSize
  let padSize := (8 - (rawEnd % 8)) % 8
  let relOff := if numRelocs == 0 then 0 else rawEnd + padSize
  let symOff := rawEnd + padSize + 8 * numRelocs
  let strOff := symOff + symBytesLen
  u32LE MH_MAGIC_64 ++
  u32LE CPU_TYPE_ARM64 ++
  u32LE 0 ++
  u32LE MH_OBJECT ++
  u32LE 3 ++
  u32LE (UInt32.ofNat SIZEOF_CMDS) ++
  u32LE MH_SUBSECTIONS_VIA_SYMBOLS ++
  u32LE 0 ++
  u32LE LC_SEGMENT_64 ++
  u32LE (UInt32.ofNat LC_SEGMENT_64_SIZE) ++
  List.replicate 16 0 ++
  u64LE 0 ++
  u64LE (UInt64.ofNat codeSize) ++
  u64LE (UInt64.ofNat MACHO_CODE_OFFSET) ++
  u64LE (UInt64.ofNat codeSize) ++
  u32LE VM_PROT_RWX ++
  u32LE VM_PROT_RWX ++
  u32LE 1 ++
  u32LE 0 ++
  fixedName16 "__text" ++
  fixedName16 "__TEXT" ++
  u64LE 0 ++
  u64LE (UInt64.ofNat codeSize) ++
  u32LE (UInt32.ofNat MACHO_CODE_OFFSET) ++
  u32LE 2 ++
  u32LE (UInt32.ofNat relOff) ++
  u32LE (UInt32.ofNat numRelocs) ++
  u32LE TEXT_SECT_FLAGS ++
  u32LE 0 ++ u32LE 0 ++ u32LE 0 ++
  u32LE LC_BUILD_VERSION ++
  u32LE (UInt32.ofNat LC_BUILD_VERSION_SIZE) ++
  u32LE PLATFORM_MACOS ++
  u32LE MACOS_15_0_0 ++
  u32LE MACOS_15_0_0 ++
  u32LE 0 ++
  u32LE LC_SYMTAB ++
  u32LE (UInt32.ofNat LC_SYMTAB_SIZE) ++
  u32LE (UInt32.ofNat symOff) ++
  u32LE (UInt32.ofNat numSyms) ++
  u32LE (UInt32.ofNat strOff) ++
  u32LE (UInt32.ofNat strBytesLen)

private theorem multiFuncHeaderBytes_length (codeSize numRelocs numSyms symBytesLen strBytesLen : Nat) :
    (multiFuncHeaderBytes codeSize numRelocs numSyms symBytesLen strBytesLen).length = MACHO_CODE_OFFSET := by
  unfold multiFuncHeaderBytes
  have hf : ∀ s : String, (fixedName16 s).length = 16 := by intro s; simp [fixedName16]; omega
  have hu64 : ∀ v : UInt64, (u64LE v).length = 8 := by intro v; simp [u64LE, u32LE_length]
  simp only [List.length_append, List.length_replicate, u32LE_length, hu64, hf,
             MACHO_CODE_OFFSET, MACH_HEADER_64_SIZE, SIZEOF_CMDS,
             LC_SEGMENT_64_SIZE, LC_BUILD_VERSION_SIZE, LC_SYMTAB_SIZE]

/-- Builds the multi-function Mach-O `MH_OBJECT` byte list. -/
def multiFuncMachOBytes : List UInt8 :=
  let codeSize := 4 * allWords.length
  let rawEnd := MACHO_CODE_OFFSET + codeSize
  let padSize := (8 - (rawEnd % 8)) % 8
  let (symBytes, strBytes) := encodeSymTable syms
  multiFuncHeaderBytes codeSize relocs.length syms.length symBytes.length strBytes.length ++
    wordsToBytesLE allWords ++ List.replicate padSize 0 ++
    relocs.flatMap encodeReloc ++ symBytes ++ strBytes

/-- Builds the multi-function Mach-O `MH_OBJECT` as a `ByteArray`. -/
def multiFuncMachO : ByteArray :=
  multiFuncMachOBytes.toByteArray

/-! ### Machine-checked invariants & execution correctness -/

theorem multiFunc_no_x18 : ∀ w ∈ allInstrs, wordNoX18 w = true := by decide
theorem multiFunc_sp_aligned_16 : ∀ w ∈ allInstrs, wordSpDelta w % 16 = 0 := by decide
theorem multiFunc_sp_balanced : (allInstrs.map wordSpDelta).foldl (· + ·) 0 = 0 := by decide

theorem multiFunc_preserves_fp_lr_paired :
    mainInstrs.head? = some .stpFpLrPre ∧
    (mainInstrs.drop 4).head? = some .ldpFpLrPost ∧
    mainInstrs.getLast? = some (.verified (.ret X30)) := by
  decide

theorem multiFunc_helper_preserves_fp_lr :
    ∀ i ∈ helperInstrs, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem multiFunc_relocs_valid :
    relocs.length = 1 ∧
    ∀ r ∈ relocs,
      r.address.toNat % 4 = 0 ∧
      r.address.toNat < helperOffsetBytes ∧
      r.symbolNum.toNat < syms.length ∧
      r.relocType = ARM64_RELOC_BRANCH26 := by
  decide

theorem multiFunc_macho_magic :
    multiFuncMachOBytes.take 4 = [0xcf, 0xfa, 0xed, 0xfe] := by
  decide

theorem multiFunc_instr_preserved (k : Nat) (hk : k < allWords.length) :
    (multiFuncMachOBytes.drop (MACHO_CODE_OFFSET + 4 * k)).take 4 = u32LE allWords[k] := by
  unfold multiFuncMachOBytes
  dsimp only
  simp only [List.append_assoc]
  rw [List.drop_append]
  rw [List.drop_eq_nil_of_le (by rw [multiFuncHeaderBytes_length]; omega), List.nil_append, multiFuncHeaderBytes_length]
  rw [show MACHO_CODE_OFFSET + 4 * k - MACHO_CODE_OFFSET = 4 * k by omega]
  have hcode : 4 * k + 4 ≤ (wordsToBytesLE allWords).length := by
    rw [wordsToBytesLE_length]; omega
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
    rw [List.length_drop]; omega)]
  exact wordsToBytesLE_word_at allWords k hk

/-- Initial state positioned at `_helper` with `x0 = arg`. -/
def helperInitState (arg : UInt64) (base : UInt64 := 0x2000) : State :=
  { regs := fun i => if i.val = 0 then arg else 0
    sp := 0x10000
    pc := base
    mem := loadBytes (fun _ => 0) base (encodeInstrs helperInstrs) }

private theorem getReg_setPc (s : State) (p : UInt64) (r : Reg) :
    ({ s with pc := p } : State).getReg r = s.getReg r := rfl

private theorem getReg_setRegSP_X0 (s : State) (v : UInt64) :
    (s.setRegSP X0 v).getReg X0 = v := by
  simp [State.setRegSP, X0, getReg_setReg_same]

theorem helper_exec_correct (arg : UInt64) :
    (run 3 (helperInitState arg 0x2000)).getReg X0 = arg * 3 + 7 := by
  let s0 := helperInitState arg 0x2000
  have hcode : ∀ (k : Nat) (hk : k < helperInstrs.length),
      readU32 s0.mem (0x2000 + UInt64.ofNat (4 * k)) = encode helperInstrs[k] :=
    fun k hk => readU32_loadBytes_encodeInstrs (fun _ => 0) 0x2000 helperInstrs k hk (by decide)
  have hstep : ∀ (st : State) (idx : Nat) (hidx : idx < helperInstrs.length),
      st.halted = false → st.mem = s0.mem → st.pc = 0x2000 + UInt64.ofNat (4 * idx) →
      step st = exec helperInstrs[idx] st := by
    intro st idx hidx hh hm hp
    unfold step
    rw [hh]; simp only [Bool.false_eq_true, ↓reduceIte, hm, hp, hcode idx hidx, decode_encode]
  have st0 : step s0 = exec (.movz X1 3#16 0#2) s0 :=
    hstep s0 0 (by decide) rfl rfl (by change (0x2000 : UInt64) = _; decide)
  let s1 := exec (.movz X1 3#16 0#2) s0
  have st1 : step s1 = exec (.mul X0 X0 X1) s1 :=
    hstep s1 1 (by decide) (halted_setReg ..) (mem_setReg ..) (by change (0x2000 : UInt64) + 4 = _; decide)
  let s2 := exec (.mul X0 X0 X1) s1
  have st2 : step s2 = exec (.addImm X0 X0 7#12 0#1) s2 :=
    hstep s2 2 (by decide)
      (by rw [show s2.halted = s1.halted from halted_setReg ..]; exact halted_setReg ..)
      (by rw [show s2.mem = s1.mem from mem_setReg ..]; exact mem_setReg ..)
      (by change (0x2000 : UInt64) + 4 + 4 = _; decide)
  change (step (step (step s0))).getReg X0 = _
  rw [st0, st1, st2]
  change (exec (.addImm X0 X0 7#12 0#1) s2).getReg X0 = _
  dsimp only [exec]
  rw [getReg_setPc, getReg_setRegSP_X0]
  have hs2_x0 : s2.getRegSP X0 = s2.getReg X0 := rfl
  rw [hs2_x0]
  change (s1.setReg X0 (s1.getReg X0 * s1.getReg X1)).getReg X0 + 7 = _
  rw [getReg_setReg_same _ X0 _ (by decide)]
  change (s0.setReg X1 3).getReg X0 * (s0.setReg X1 3).getReg X1 + 7 = _
  rw [getReg_setReg_ne _ X1 X0 _ (by decide), getReg_setReg_same _ X1 _ (by decide)]
  have hs0_x0 : s0.getReg X0 = arg := by simp [s0, helperInitState, State.getReg, X0]
  rw [hs0_x0]

theorem helper_12_eq_43 :
    (run 3 (helperInitState 12 0x2000)).getReg X0 = 43 := by
  rw [helper_exec_correct 12]; decide

#print axioms multiFunc_no_x18
#print axioms multiFunc_sp_aligned_16
#print axioms multiFunc_sp_balanced
#print axioms multiFunc_preserves_fp_lr_paired
#print axioms multiFunc_helper_preserves_fp_lr
#print axioms multiFunc_relocs_valid
#print axioms multiFunc_macho_magic
#print axioms multiFunc_instr_preserved
#print axioms helper_exec_correct
#print axioms helper_12_eq_43

end Arm64.MultiFunc
