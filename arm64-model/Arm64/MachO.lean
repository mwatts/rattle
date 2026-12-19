-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Demo

namespace Arm64.MachO

open Arm64
open Arm64.Demo

/-- 64-bit Mach-O magic (`MH_MAGIC_64`, little-endian). -/
def MH_MAGIC_64 : UInt32 := 0xfeedfacf
/-- ARM64 CPU type (`CPU_TYPE_ARM64 = 12 | CPU_ARCH_ABI64`). -/
def CPU_TYPE_ARM64 : UInt32 := 0x0100000c
/-- Relocatable object file type (`MH_OBJECT`). -/
def MH_OBJECT : UInt32 := 1
/-- `MH_SUBSECTIONS_VIA_SYMBOLS`. -/
def MH_SUBSECTIONS_VIA_SYMBOLS : UInt32 := 0x00002000

def LC_SYMTAB : UInt32 := 0x02
def LC_SEGMENT_64 : UInt32 := 0x19
def LC_BUILD_VERSION : UInt32 := 0x32
def PLATFORM_MACOS : UInt32 := 1
/-- macOS 15.0.0 encoded as `major << 16 | minor << 8 | patch`. -/
def MACOS_15_0_0 : UInt32 := 0x000f0000

/-- `VM_PROT_READ | VM_PROT_WRITE | VM_PROT_EXECUTE`. -/
def VM_PROT_RWX : UInt32 := 7
/-- `S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS`. -/
def TEXT_SECT_FLAGS : UInt32 := 0x80000400

/-- Mach-O header size (`32` bytes). -/
def MACH_HEADER_64_SIZE : Nat := 32
/-- `LC_SEGMENT_64` (72) + one `section_64` (80). -/
def LC_SEGMENT_64_SIZE : Nat := 152
/-- `LC_BUILD_VERSION` (24 bytes, `ntools = 0`). -/
def LC_BUILD_VERSION_SIZE : Nat := 24
/-- `LC_SYMTAB` (24 bytes). -/
def LC_SYMTAB_SIZE : Nat := 24
/-- Total size of all load commands (`200` bytes). -/
def SIZEOF_CMDS : Nat := LC_SEGMENT_64_SIZE + LC_BUILD_VERSION_SIZE + LC_SYMTAB_SIZE
/-- Byte offset of `__TEXT,__text` in the emitted Mach-O object (`232` bytes, 8-byte aligned). -/
def MACHO_CODE_OFFSET : Nat := MACH_HEADER_64_SIZE + SIZEOF_CMDS

/-- Reserved Apple AAPCS64 platform register (`x18`). -/
def X18 : Reg := 18#5

private def u16LE (v : UInt16) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8]

private def u32LE (v : UInt32) : List UInt8 :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]

private def u64LE (v : UInt64) : List UInt8 :=
  u32LE v.toUInt32 ++ u32LE (v >>> 32).toUInt32

private def fixedName16 (s : String) : List UInt8 :=
  let bs := s.toUTF8.toList
  (bs.take 16) ++ List.replicate (16 - min bs.length 16) 0

private def wordsToBytesLE : List UInt32 → List UInt8
  | [] => []
  | w :: ws => u32LE w ++ wordsToBytesLE ws

private theorem wordsToBytesLE_length (ws : List UInt32) :
    (wordsToBytesLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => simp [wordsToBytesLE]
  | cons w ws ih =>
    simp [wordsToBytesLE, u32LE, ih]
    omega

private theorem u16LE_length (v : UInt16) : (u16LE v).length = 2 := rfl
private theorem u32LE_length (v : UInt32) : (u32LE v).length = 4 := rfl
private theorem u64LE_length (v : UInt64) : (u64LE v).length = 8 := rfl

private theorem fixedName16_length (s : String) : (fixedName16 s).length = 16 := by
  simp [fixedName16]
  omega

/-- Encodes the Mach-O 64-bit header and load commands (`LC_SEGMENT_64`, `LC_BUILD_VERSION`, `LC_SYMTAB`). -/
def machoHeaderBytes (codeSize : Nat) : List UInt8 :=
  let padSize : Nat := if codeSize % 8 == 0 then 0 else 4
  let symOff : Nat := MACHO_CODE_OFFSET + codeSize + padSize
  let strOff : Nat := symOff + 16
  let strSize : Nat := 8 -- "\x00_main\x00\x00"
  -- mach_header_64 (32 bytes)
  u32LE MH_MAGIC_64 ++
  u32LE CPU_TYPE_ARM64 ++
  u32LE 0 ++                          -- cpusubtype = CPU_SUBTYPE_ARM64_ALL
  u32LE MH_OBJECT ++
  u32LE 3 ++                          -- ncmds
  u32LE (UInt32.ofNat SIZEOF_CMDS) ++
  u32LE MH_SUBSECTIONS_VIA_SYMBOLS ++
  u32LE 0 ++                          -- reserved
  -- LC_SEGMENT_64 (72 bytes)
  u32LE LC_SEGMENT_64 ++
  u32LE (UInt32.ofNat LC_SEGMENT_64_SIZE) ++
  List.replicate 16 0 ++              -- segname = "" (unnamed for MH_OBJECT)
  u64LE 0 ++                          -- vmaddr
  u64LE (UInt64.ofNat codeSize) ++    -- vmsize
  u64LE (UInt64.ofNat MACHO_CODE_OFFSET) ++ -- fileoff
  u64LE (UInt64.ofNat codeSize) ++    -- filesize
  u32LE VM_PROT_RWX ++                -- maxprot
  u32LE VM_PROT_RWX ++                -- initprot
  u32LE 1 ++                          -- nsects
  u32LE 0 ++                          -- flags
  -- section_64 for __TEXT,__text (80 bytes)
  fixedName16 "__text" ++
  fixedName16 "__TEXT" ++
  u64LE 0 ++                          -- addr
  u64LE (UInt64.ofNat codeSize) ++    -- size
  u32LE (UInt32.ofNat MACHO_CODE_OFFSET) ++ -- offset
  u32LE 2 ++                          -- align = 2^2 (4 bytes)
  u32LE 0 ++                          -- reloff
  u32LE 0 ++                          -- nreloc
  u32LE TEXT_SECT_FLAGS ++            -- flags
  u32LE 0 ++                          -- reserved1
  u32LE 0 ++                          -- reserved2
  u32LE 0 ++                          -- reserved3
  -- LC_BUILD_VERSION (24 bytes)
  u32LE LC_BUILD_VERSION ++
  u32LE (UInt32.ofNat LC_BUILD_VERSION_SIZE) ++
  u32LE PLATFORM_MACOS ++
  u32LE MACOS_15_0_0 ++               -- minos
  u32LE MACOS_15_0_0 ++               -- sdk
  u32LE 0 ++                          -- ntools
  -- LC_SYMTAB (24 bytes)
  u32LE LC_SYMTAB ++
  u32LE (UInt32.ofNat LC_SYMTAB_SIZE) ++
  u32LE (UInt32.ofNat symOff) ++      -- symoff
  u32LE 1 ++                          -- nsyms
  u32LE (UInt32.ofNat strOff) ++      -- stroff
  u32LE (UInt32.ofNat strSize)        -- strsize

/-- Encodes optional alignment padding, one `nlist_64` entry for `_main`, and the string table. -/
def machoTrailerBytes (codeSize : Nat) : List UInt8 :=
  let pad : List UInt8 := if codeSize % 8 == 0 then [] else [0, 0, 0, 0]
  -- nlist_64 (16 bytes): exported `_main` at offset 0 of section 1 (`__TEXT,__text`)
  let nlist : List UInt8 :=
    u32LE 1 ++        -- n_strx = 1 ("_main")
    [0x0f] ++         -- n_type = N_SECT (0x0e) | N_EXT (0x01)
    [0x01] ++         -- n_sect = 1
    u16LE 0 ++        -- n_desc = 0
    u64LE 0           -- n_value = 0
  -- string table (8 bytes): "\x00_main\x00\x00"
  let strtab : List UInt8 := [0x00, 0x5f, 0x6d, 0x61, 0x69, 0x6e, 0x00, 0x00]
  pad ++ nlist ++ strtab

theorem machoHeaderBytes_length (codeSize : Nat) :
    (machoHeaderBytes codeSize).length = MACHO_CODE_OFFSET := by
  unfold machoHeaderBytes
  simp only [List.length_append, List.length_replicate,
             u32LE_length, u64LE_length, fixedName16_length,
             MACHO_CODE_OFFSET, MACH_HEADER_64_SIZE, SIZEOF_CMDS,
             LC_SEGMENT_64_SIZE, LC_BUILD_VERSION_SIZE, LC_SYMTAB_SIZE]

theorem machoTrailerBytes_length (codeSize : Nat) :
    (machoTrailerBytes codeSize).length = (if codeSize % 8 == 0 then 0 else 4) + 24 := by
  unfold machoTrailerBytes
  by_cases h : codeSize % 8 == 0 <;> simp [h, u16LE_length, u32LE_length, u64LE_length]

/-- Builds a 64-bit ARM64 Mach-O relocatable object (`MH_OBJECT`) exporting `_main`. -/
def buildMachO64Bytes (codeWords : List UInt32) : List UInt8 :=
  let codeSize := 4 * codeWords.length
  machoHeaderBytes codeSize ++ wordsToBytesLE codeWords ++ machoTrailerBytes codeSize

/-- Builds a 64-bit ARM64 Mach-O relocatable object as a `ByteArray`. -/
def buildMachO64 (codeWords : List UInt32) : ByteArray :=
  (buildMachO64Bytes codeWords).toByteArray

/-- Darwin AAPCS64 epilogue: load result into `X0`, pop 16-byte slot, return via `X30`. -/
def darwinEpilogue : List Instr :=
  [ .ldr64 X0 SP 0#12,
    .addImm SP SP 16#12 0#1,
    .ret X30 ]

/-- Compiles `e` to a Darwin AAPCS64 `int _main(void)` instruction sequence.
Reuses `Arm64.Demo.compileExpr`, returning `e.eval` in `x0`/`w0` while preserving
`x29`, `x30`, 16-byte `sp` alignment, and leaving reserved `x18` untouched. -/
def compileDarwin (e : Expr) : List Instr :=
  compileExpr e ++ darwinEpilogue

/-- Builds a linkable ARM64 macOS Mach-O `MH_OBJECT` exporting `_main` for expression `e`. -/
def machoObject (e : Expr) : ByteArray :=
  buildMachO64 ((compileDarwin e).map encode)

/-! ### Machine-checked sanity theorems -/

theorem buildMachO64_size (codeWords : List UInt32) :
    (buildMachO64 codeWords).size =
      MACHO_CODE_OFFSET + 4 * codeWords.length +
      (if (4 * codeWords.length) % 8 == 0 then 0 else 4) + 24 := by
  simp only [buildMachO64, List.size_toByteArray, buildMachO64Bytes, List.length_append,
             machoHeaderBytes_length, wordsToBytesLE_length, machoTrailerBytes_length]
  omega

theorem buildMachO64_magic (codeWords : List UInt32) :
    (buildMachO64Bytes codeWords).take 4 = [0xcf, 0xfa, 0xed, 0xfe] := by
  unfold buildMachO64Bytes machoHeaderBytes
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length (by simp [u32LE_length])]
  simp [u32LE, MH_MAGIC_64]

theorem buildMachO64_cputype (codeWords : List UInt32) :
    ((buildMachO64Bytes codeWords).drop 4).take 4 = [0x0c, 0x00, 0x00, 0x01] := by
  unfold buildMachO64Bytes machoHeaderBytes
  simp only [List.append_assoc]
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp [u32LE_length]), List.nil_append]
  simp only [u32LE_length, Nat.sub_self, List.drop_zero]
  rw [List.take_append_of_le_length (by simp [u32LE_length])]
  simp [u32LE, CPU_TYPE_ARM64]

theorem buildMachO64_filetype (codeWords : List UInt32) :
    ((buildMachO64Bytes codeWords).drop 12).take 4 = [0x01, 0x00, 0x00, 0x00] := by
  unfold buildMachO64Bytes machoHeaderBytes
  simp only [List.append_assoc]
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp [u32LE_length]), List.nil_append, u32LE_length]
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp [u32LE_length]), List.nil_append, u32LE_length]
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp [u32LE_length]), List.nil_append, u32LE_length]
  simp only [show 12 - 4 - 4 - 4 = 0 from rfl, List.drop_zero]
  rw [List.take_append_of_le_length (by simp [u32LE_length])]
  simp [u32LE, MH_OBJECT]

private theorem wordsToBytesLE_word_at (ws : List UInt32) (k : Nat) (hk : k < ws.length) :
    ((wordsToBytesLE ws).drop (4 * k)).take 4 = u32LE ws[k] := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero =>
      simp [wordsToBytesLE, u32LE]
    | succ k =>
      have hk' : k < ws.length := by simp at hk; omega
      have hdrop : (wordsToBytesLE (w :: ws)).drop (4 * (k + 1)) =
          (wordsToBytesLE ws).drop (4 * k) := by
        simp only [wordsToBytesLE, show 4 * (k + 1) = 4 + 4 * k by omega, List.drop_append]
        simp [u32LE]
      rw [hdrop]
      simpa using ih k hk'

theorem buildMachO64_code_word (codeWords : List UInt32) (k : Nat) (hk : k < codeWords.length) :
    ((buildMachO64Bytes codeWords).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE codeWords[k] := by
  unfold buildMachO64Bytes
  rw [List.append_assoc]
  have hdrop : (machoHeaderBytes (4 * codeWords.length) ++
      (wordsToBytesLE codeWords ++ machoTrailerBytes (4 * codeWords.length))).drop
      (MACHO_CODE_OFFSET + 4 * k) =
      (wordsToBytesLE codeWords ++ machoTrailerBytes (4 * codeWords.length)).drop (4 * k) := by
    rw [List.drop_append]
    simp [machoHeaderBytes_length]
  rw [hdrop]
  have hlen : 4 * k + 4 ≤ (wordsToBytesLE codeWords).length := by
    rw [wordsToBytesLE_length]; omega
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by
    rw [List.length_drop]; omega)]
  exact wordsToBytesLE_word_at codeWords k hk

theorem buildMachO64_instr_preserved (code : List Instr) (k : Nat) (hk : k < code.length) :
    ((buildMachO64Bytes (code.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode code[k]) := by
  have hk' : k < (code.map encode).length := by simpa using hk
  have h := buildMachO64_code_word (code.map encode) k hk'
  simpa using h

theorem compileDarwin_decode_encode (e : Expr) :
    ∀ i ∈ compileDarwin e, decode (encode i) = some i :=
  fun i _ => decode_encode i

/-- True iff instruction `i` writes register `r`. -/
def writesReg (r : Reg) : Instr → Bool
  | .movz rd _ _ | .movk rd _ _ | .addImm rd _ _ _ | .subImm rd _ _ _
  | .addReg rd _ _ | .subReg rd _ _ | .mul rd _ _ | .andReg rd _ _
  | .orrReg rd _ _ | .eorReg rd _ _ | .ldr64 rd _ _ => rd == r
  | .cmpReg _ _ | .str64 _ _ _ | .str32 _ _ _ | .b _ | .bCond _ _
  | .svc _ | .hvc _ | .ret _ => false

/-- True iff instruction `i` reads or writes register `r`. -/
def usesReg (r : Reg) : Instr → Bool
  | .movz rd _ _ | .movk rd _ _ => rd == r
  | .addImm rd rn _ _ | .subImm rd rn _ _ | .ldr64 rd rn _ | .str64 rd rn _ | .str32 rd rn _ =>
    rd == r || rn == r
  | .addReg rd rn rm | .subReg rd rn rm | .mul rd rn rm
  | .andReg rd rn rm | .orrReg rd rn rm | .eorReg rd rn rm =>
    rd == r || rn == r || rm == r
  | .cmpReg rn rm => rn == r || rm == r
  | .ret rn => rn == r
  | .b _ | .bCond _ _ | .svc _ | .hvc _ => false

theorem compileExpr_no_uses (e : Expr) (r : Reg) (hr0 : r ≠ X0) (hr1 : r ≠ X1) (hrsp : r ≠ SP) :
    ∀ i ∈ compileExpr e, usesReg r i = false := by
  induction e with
  | const n =>
    intro i hi
    simp only [compileExpr, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [usesReg, Ne.symm hr0, Ne.symm hrsp]
  | neg a ih =>
    intro i hi
    simp only [compileExpr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ha | rfl | rfl | rfl | rfl
    · exact ih i ha
    all_goals simp [usesReg, Ne.symm hr0, Ne.symm hr1, Ne.symm hrsp]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro i hi
    simp only [compileExpr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (ha | hb) | rfl | rfl | rfl | rfl | rfl
    · exact iha i ha
    · exact ihb i hb
    all_goals simp [usesReg, Ne.symm hr0, Ne.symm hr1, Ne.symm hrsp]

theorem compileDarwin_no_x18 (e : Expr) :
    ∀ i ∈ compileDarwin e, usesReg X18 i = false := by
  intro i hi
  simp only [compileDarwin, List.mem_append, darwinEpilogue, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hc | rfl | rfl | rfl
  · exact compileExpr_no_uses e X18 (by decide) (by decide) (by decide) i hc
  all_goals decide

theorem compileDarwin_preserves_fp_lr (e : Expr) :
    ∀ i ∈ compileDarwin e, writesReg X29 i = false ∧ writesReg X30 i = false := by
  intro i hi
  simp only [compileDarwin, List.mem_append, darwinEpilogue, List.mem_cons, List.not_mem_nil, or_false] at hi
  have hwrites_of_uses : ∀ r, usesReg r i = false → writesReg r i = false := by
    intro r hu; cases i <;> simp_all [usesReg, writesReg]
  rcases hi with hc | rfl | rfl | rfl
  · exact ⟨hwrites_of_uses X29 (compileExpr_no_uses e X29 (by decide) (by decide) (by decide) i hc),
           hwrites_of_uses X30 (compileExpr_no_uses e X30 (by decide) (by decide) (by decide) i hc)⟩
  all_goals decide

#print axioms buildMachO64_size
#print axioms buildMachO64_magic
#print axioms buildMachO64_instr_preserved
#print axioms compileDarwin_no_x18
#print axioms compileDarwin_preserves_fp_lr

end Arm64.MachO
