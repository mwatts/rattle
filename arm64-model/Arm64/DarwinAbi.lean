-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO

namespace Arm64.DarwinAbi

open Arm64
open Arm64.MachO

/-- Apple AAPCS64 callee-saved GPRs (`x19`–`x28`, plus frame pointer `x29` and link register `x30`). -/
def calleeSavedRegs : List Reg :=
  [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5]

/-- True iff `r` is the Apple AAPCS64 reserved platform register (`x18`). -/
def isPlatformReg (r : Reg) : Bool := r == X18

/-- Postcondition required of any foreign `libSystem.B.dylib` call under Apple AAPCS64.
Modeled as a `Prop` contract rather than a Lean postulate, keeping all theorems axiom-clean. -/
structure CallContract (pre post : State) : Prop where
  sp_preserved : post.sp = pre.sp
  sp_aligned_16 : post.sp.toNat % 16 = 0
  callee_saved_preserved : ∀ r ∈ calleeSavedRegs, post.getReg r = pre.getReg r
  x18_preserved : post.getReg X18 = pre.getReg X18

/-- Foreign-call specification for `ssize_t _write(int fd, const void *buf, size_t nbytes)`. -/
def WriteContract (pre post : State) : Prop :=
  pre.sp.toNat % 16 = 0 ∧
  CallContract pre post ∧
  (if pre.getReg X0 == 1 then
    post.stdout = pre.stdout ++ readBytes pre.mem (pre.getReg X1) (pre.getReg X2).toNat ∧
    post.getReg X0 = pre.getReg X2
   else True)

/-- Foreign-call specification for `void _exit(int status) __attribute__((noreturn))`. -/
def ExitContract (pre post : State) : Prop :=
  pre.sp.toNat % 16 = 0 ∧
  post.halted = true ∧
  post.exitCode = (pre.getReg X0).toUInt8

/-- Greeting printed by the Lean-verified Darwin Mach-O caller program. -/
def helloMsg : String := "Hello from Lean-verified Mach-O!\n"

/-- Null-terminated C string bytes for `__TEXT,__cstring`. -/
def helloCString : List UInt8 := helloMsg.toUTF8.toList ++ [0]

/-- Structured representation of an emitted machine instruction for ABI auditing. -/
inductive DarwinWord where
  | stpFpLrPre     -- stp x29, x30, [sp, #-16]!
  | ldpFpLrPost    -- ldp x29, x30, [sp], #16
  | adrp (rd : Reg) -- adrp rd, #0 (patched by ARM64_RELOC_PAGE21)
  | verified (i : Instr)
  deriving DecidableEq, Repr

/-- Encodes a `DarwinWord` to its 32-bit little-endian AArch64 machine word. -/
def encodeDarwinWord : DarwinWord → UInt32
  | .stpFpLrPre => 0xa9bf7bfd
  | .ldpFpLrPost => 0xa8c17bfd
  | .adrp rd => 0x90000000 ||| UInt32.ofNat rd.toNat
  | .verified i => encode i

/-- True iff `w` never reads or writes reserved platform register `x18`. -/
def wordNoX18 : DarwinWord → Bool
  | .stpFpLrPre => true
  | .ldpFpLrPost => true
  | .adrp rd => rd != X18
  | .verified i => !(usesReg X18 i)

/-- Signed stack-pointer delta in bytes for `w` (must be a multiple of 16). -/
def wordSpDelta : DarwinWord → Int
  | .stpFpLrPre => -16
  | .ldpFpLrPost => 16
  | .adrp _ => 0
  | .verified (.addImm rd rn imm12 sh) =>
    if rd == SP then
      if rn == SP then Int.ofNat (imm12.toNat <<< (if sh == 1#1 then 12 else 0)) else 1
    else 0
  | .verified (.subImm rd rn imm12 sh) =>
    if rd == SP then
      if rn == SP then -Int.ofNat (imm12.toNat <<< (if sh == 1#1 then 12 else 0)) else 1
    else 0
  | .verified _ => 0

/-- Verified Darwin AAPCS64 caller emitting `helloMsg` to stdout via `_write` and returning `0`. -/
def helloCallerInstrs : List DarwinWord :=
  let len16 : BitVec 16 := BitVec.ofNat 16 helloMsg.toUTF8.size
  [ .stpFpLrPre,                              -- [0]  offset 0:  save x29, x30; sp -= 16
    .verified (.addImm X29 SP 0#12 0#1),      -- [1]  offset 4:  mov x29, sp
    .verified (.movz X0 1#16 0#2),            -- [2]  offset 8:  fd = 1 (stdout)
    .adrp X1,                                 -- [3]  offset 12: buf page (PAGE21 -> L_.str.0)
    .verified (.addImm X1 X1 0#12 0#1),       -- [4]  offset 16: buf pageoff (PAGEOFF12 -> L_.str.0)
    .verified (.movz X2 len16 0#2),           -- [5]  offset 20: count = helloMsg byte length
    .verified (.bl 0#26),                     -- [6]  offset 24: call _write (BRANCH26 -> _write)
    .verified (.movz X0 0#16 0#2),            -- [7]  offset 28: return 0
    .ldpFpLrPost,                             -- [8]  offset 32: restore x29, x30; sp += 16
    .verified (.ret X30) ]                    -- [9]  offset 36: return to dyld/libSystem

/-- Encoded 32-bit machine words for `helloCallerInstrs`. -/
def helloCallerWords : List UInt32 :=
  helloCallerInstrs.map encodeDarwinWord

/-- Mach-O relocations for `__TEXT,__text` in `helloCallerMachO`. -/
def helloCallerRelocs : List RelocInfo :=
  [ { address := 12, symbolNum := 0, pcRel := true,  length := 2, extern := true, relocType := ARM64_RELOC_PAGE21 },
    { address := 16, symbolNum := 0, pcRel := false, length := 2, extern := true, relocType := ARM64_RELOC_PAGEOFF12 },
    { address := 24, symbolNum := 2, pcRel := true,  length := 2, extern := true, relocType := ARM64_RELOC_BRANCH26 } ]

/-- Mach-O symbol table entries for `helloCallerMachO`. -/
def helloCallerSyms : List SymEntry :=
  let codeSize := UInt64.ofNat (4 * helloCallerWords.length)
  [ { name := "L_.str.0", nType := 0x0e, nSect := 2, nValue := codeSize }, -- local in __TEXT,__cstring
    { name := "_main",    nType := 0x0f, nSect := 1, nValue := 0 },        -- global in __TEXT,__text
    { name := "_write",   nType := 0x01, nSect := 0, nValue := 0 } ]       -- undefined external

/-- Builds the complete linkable ARM64 macOS Mach-O `MH_OBJECT` calling `_write`. -/
def helloCallerMachO : ByteArray :=
  buildMachO64WithCString helloCallerWords helloCString helloCallerRelocs helloCallerSyms

/-! ### Machine-checked Darwin ABI & relocation invariants -/

theorem helloCaller_no_x18 :
    ∀ w ∈ helloCallerInstrs, wordNoX18 w = true := by
  decide

theorem helloCaller_sp_aligned_16 :
    ∀ w ∈ helloCallerInstrs, wordSpDelta w % 16 = 0 := by
  decide

theorem helloCaller_sp_balanced :
    (helloCallerInstrs.map wordSpDelta).foldl (· + ·) 0 = 0 := by
  decide

theorem helloCaller_verified_roundtrip :
    ∀ i, DarwinWord.verified i ∈ helloCallerInstrs → decode (encode i) = some i :=
  fun i _ => decode_encode i

theorem helloCaller_relocs_valid :
    helloCallerRelocs.length = 3 ∧
    (∀ r ∈ helloCallerRelocs,
      r.address.toNat % 4 = 0 ∧
      r.address.toNat < 4 * helloCallerWords.length ∧
      r.symbolNum.toNat < helloCallerSyms.length) := by
  decide

theorem helloCaller_preserves_fp_lr_paired :
    helloCallerInstrs.head? = some .stpFpLrPre ∧
    (helloCallerInstrs.drop 8).head? = some .ldpFpLrPost ∧
    helloCallerInstrs.getLast? = some (.verified (.ret X30)) := by
  decide

theorem helloCaller_macho_magic :
    (buildMachO64WithCStringBytes helloCallerWords helloCString helloCallerRelocs helloCallerSyms).take 4 =
      [0xcf, 0xfa, 0xed, 0xfe] := by
  decide

theorem helloCaller_instr_preserved (k : Nat) (hk : k < helloCallerWords.length) :
    ((buildMachO64WithCStringBytes helloCallerWords helloCString helloCallerRelocs helloCallerSyms).drop
      (MACHO_CODE_OFFSET_2SECT + 4 * k)).take 4 = u32LE helloCallerWords[k] :=
  buildMachO64WithCStringBytes_instr_preserved helloCallerWords helloCString helloCallerRelocs helloCallerSyms k hk

theorem helloCaller_cstr_null_terminated :
    helloCString.getLast? = some 0 := by
  simp [helloCString]

#print axioms helloCaller_no_x18
#print axioms helloCaller_sp_aligned_16
#print axioms helloCaller_sp_balanced
#print axioms helloCaller_verified_roundtrip
#print axioms helloCaller_relocs_valid
#print axioms helloCaller_preserves_fp_lr_paired
#print axioms helloCaller_macho_magic
#print axioms helloCaller_instr_preserved
#print axioms helloCaller_cstr_null_terminated

end Arm64.DarwinAbi
