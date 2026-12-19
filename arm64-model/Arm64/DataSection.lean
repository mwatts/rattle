-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.DarwinAbi

namespace Arm64.DataSection

open Arm64
open Arm64.MachO
open Arm64.DarwinAbi

/-- Encodes a 64-bit unsigned integer as 8 little-endian bytes for `__DATA,__data`. -/
def u64ToBytesLE (v : UInt64) : List UInt8 :=
  u32LE v.toUInt32 ++ u32LE (v >>> 32).toUInt32

/-- Initial 8-byte payload for `_g_counter` in writable `__DATA,__data` (`40`). -/
def initCounterBytes : List UInt8 := u64ToBytesLE 40

/-- Basic `__DATA,__data` demo: loads `_g_counter` (`40`), adds `2`, stores back to `__DATA,__data`,
reloads from memory, and returns `42`. -/
def dataDemoInstrs : List DarwinWord :=
  [ .stpFpLrPre,                              -- [0] offset 0:  save x29, x30; sp -= 16
    .verified (.addImm X29 SP 0#12 0#1),      -- [1] offset 4:  mov x29, sp
    .adrp X1,                                 -- [2] offset 8:  PAGE21 -> _g_counter
    .verified (.addImm X1 X1 0#12 0#1),       -- [3] offset 12: PAGEOFF12 -> _g_counter
    .verified (.ldr64 X0 X1 0#12),            -- [4] offset 16: x0 = *_g_counter (40)
    .verified (.addImm X0 X0 2#12 0#1),       -- [5] offset 20: x0 += 2 (42)
    .verified (.str64 X0 X1 0#12),            -- [6] offset 24: *_g_counter = x0
    .verified (.movz X0 0#16 0#2),            -- [7] offset 28: clear x0 before reload
    .verified (.ldr64 X0 X1 0#12),            -- [8] offset 32: x0 = *_g_counter (42)
    .ldpFpLrPost,                             -- [9] offset 36: restore x29, x30; sp += 16
    .verified (.ret X30) ]                    -- [10] offset 40: return 42

/-- Loop `__DATA,__data` demo: loads/increments/stores `_g_counter` (`40`) 5 times in a loop,
reloads from memory, and returns `45`. -/
def dataLoopInstrs : List DarwinWord :=
  [ .stpFpLrPre,                              -- [0]  offset 0:  save x29, x30; sp -= 16
    .verified (.addImm X29 SP 0#12 0#1),      -- [1]  offset 4:  mov x29, sp
    .adrp X1,                                 -- [2]  offset 8:  PAGE21 -> _g_counter
    .verified (.addImm X1 X1 0#12 0#1),       -- [3]  offset 12: PAGEOFF12 -> _g_counter
    .verified (.movz X2 5#16 0#2),            -- [4]  offset 16: loop count = 5
    .verified (.ldr64 X0 X1 0#12),            -- [5]  offset 20: x0 = *_g_counter
    .verified (.addImm X0 X0 1#12 0#1),       -- [6]  offset 24: x0 += 1
    .verified (.str64 X0 X1 0#12),            -- [7]  offset 28: *_g_counter = x0
    .verified (.subsImm X2 X2 1#12 0#1),      -- [8]  offset 32: count -= 1; set flags
    .verified (.bCond Cond.NE (BitVec.ofInt 19 (-4))), -- [9] offset 36: branch back to [5]
    .verified (.movz X0 0#16 0#2),            -- [10] offset 40: clear x0 before reload
    .verified (.ldr64 X0 X1 0#12),            -- [11] offset 44: x0 = *_g_counter (45)
    .ldpFpLrPost,                             -- [12] offset 48: restore x29, x30; sp += 16
    .verified (.ret X30) ]                    -- [13] offset 52: return 45

def dataDemoWords : List UInt32 := dataDemoInstrs.map encodeDarwinWord
def dataLoopWords : List UInt32 := dataLoopInstrs.map encodeDarwinWord

/-- Relocations referencing `_g_counter` (symbol index `0`) via `PAGE21`/`PAGEOFF12`. -/
def dataRelocs : List RelocInfo :=
  [ { address := 8,  symbolNum := 0, pcRel := true,  length := 2, extern := true, relocType := ARM64_RELOC_PAGE21 },
    { address := 12, symbolNum := 0, pcRel := false, length := 2, extern := true, relocType := ARM64_RELOC_PAGEOFF12 } ]

private def dataSymsFor (wordCount : Nat) : List SymEntry :=
  let codeSize := 4 * wordCount
  let dataPad := if codeSize % 8 == 0 then 0 else 4
  let dataAddr := UInt64.ofNat (codeSize + dataPad)
  [ { name := "_g_counter", nType := 0x0f, nSect := 2, nValue := dataAddr }, -- global in __DATA,__data
    { name := "_main",      nType := 0x0f, nSect := 1, nValue := 0 } ]       -- global in __TEXT,__text

def dataDemoSyms : List SymEntry := dataSymsFor dataDemoWords.length
def dataLoopSyms : List SymEntry := dataSymsFor dataLoopWords.length

/-- Builds the Mach-O `MH_OBJECT` for the basic `__DATA,__data` counter demo (`40 + 2 = 42`). -/
def dataDemoMachO : ByteArray :=
  buildMachO64WithData dataDemoWords initCounterBytes dataRelocs dataDemoSyms

/-- Builds the Mach-O `MH_OBJECT` for the loop `__DATA,__data` counter demo (`40 + 5 = 45`). -/
def dataLoopMachO : ByteArray :=
  buildMachO64WithData dataLoopWords initCounterBytes dataRelocs dataLoopSyms

/-! ### Machine-checked Darwin ABI, section, and encoding invariants -/

theorem dataDemo_no_x18 : ∀ w ∈ dataDemoInstrs, wordNoX18 w = true := by
  decide

theorem dataLoop_no_x18 : ∀ w ∈ dataLoopInstrs, wordNoX18 w = true := by
  decide

theorem dataDemo_sp_aligned_16 : ∀ w ∈ dataDemoInstrs, wordSpDelta w % 16 = 0 := by
  decide

theorem dataLoop_sp_aligned_16 : ∀ w ∈ dataLoopInstrs, wordSpDelta w % 16 = 0 := by
  decide

theorem dataDemo_sp_balanced :
    (dataDemoInstrs.map wordSpDelta).foldl (· + ·) 0 = 0 := by
  decide

theorem dataLoop_sp_balanced :
    (dataLoopInstrs.map wordSpDelta).foldl (· + ·) 0 = 0 := by
  decide

theorem dataDemo_preserves_fp_lr :
    dataDemoInstrs.head? = some .stpFpLrPre ∧
    (dataDemoInstrs.drop 9).head? = some .ldpFpLrPost ∧
    dataDemoInstrs.getLast? = some (.verified (.ret X30)) := by
  decide

theorem dataLoop_preserves_fp_lr :
    dataLoopInstrs.head? = some .stpFpLrPre ∧
    (dataLoopInstrs.drop 12).head? = some .ldpFpLrPost ∧
    dataLoopInstrs.getLast? = some (.verified (.ret X30)) := by
  decide

theorem dataDemo_relocs_valid :
    dataRelocs.length = 2 ∧
    (∀ r ∈ dataRelocs,
      r.address.toNat % 4 = 0 ∧
      r.address.toNat < 4 * dataDemoWords.length ∧
      r.symbolNum.toNat < dataDemoSyms.length) := by
  decide

theorem dataDemo_macho_magic :
    (buildMachO64WithDataBytes dataDemoWords initCounterBytes dataRelocs dataDemoSyms).take 4 =
      [0xcf, 0xfa, 0xed, 0xfe] := by
  decide

theorem dataLoop_macho_magic :
    (buildMachO64WithDataBytes dataLoopWords initCounterBytes dataRelocs dataLoopSyms).take 4 =
      [0xcf, 0xfa, 0xed, 0xfe] := by
  decide

theorem dataDemo_instr_preserved (k : Nat) (hk : k < dataDemoWords.length) :
    ((buildMachO64WithDataBytes dataDemoWords initCounterBytes dataRelocs dataDemoSyms).drop
      (MACHO_CODE_OFFSET_2SECT + 4 * k)).take 4 = u32LE dataDemoWords[k] :=
  buildMachO64WithDataBytes_instr_preserved dataDemoWords initCounterBytes dataRelocs dataDemoSyms k hk

theorem dataLoop_instr_preserved (k : Nat) (hk : k < dataLoopWords.length) :
    ((buildMachO64WithDataBytes dataLoopWords initCounterBytes dataRelocs dataLoopSyms).drop
      (MACHO_CODE_OFFSET_2SECT + 4 * k)).take 4 = u32LE dataLoopWords[k] :=
  buildMachO64WithDataBytes_instr_preserved dataLoopWords initCounterBytes dataRelocs dataLoopSyms k hk

theorem initCounterBytes_length : initCounterBytes.length = 8 := rfl

#print axioms dataDemo_no_x18
#print axioms dataLoop_no_x18
#print axioms dataDemo_sp_aligned_16
#print axioms dataLoop_sp_aligned_16
#print axioms dataDemo_sp_balanced
#print axioms dataLoop_sp_balanced
#print axioms dataDemo_preserves_fp_lr
#print axioms dataLoop_preserves_fp_lr
#print axioms dataDemo_relocs_valid
#print axioms dataDemo_macho_magic
#print axioms dataLoop_macho_magic
#print axioms dataDemo_instr_preserved
#print axioms dataLoop_instr_preserved
#print axioms initCounterBytes_length

end Arm64.DataSection
