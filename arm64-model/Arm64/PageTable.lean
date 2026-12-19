-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO
import Arm64.Imp

namespace Arm64.PageTable

open Arm64
open Arm64.MachO

/-- Page-table entry mapping a virtual page number (VPN) to a physical page number (PPN)
with explicit `write` and `exec` permission bits (enforcing W^X). -/
structure Pte where
  vpn : Nat
  ppn : Nat
  write : Bool
  exec : Bool
  deriving DecidableEq, Repr

/-- Virtual-to-physical page table state as a list of mapped entries. -/
abbrev PageTable := List Pte

/-- Write-XOR-Execute security invariant: no mapped entry is both writable and executable. -/
def wxValid (pt : PageTable) : Prop :=
  ∀ e ∈ pt, ¬(e.write = true ∧ e.exec = true)

/-- Translates `vpn` to its mapped `ppn`, or `none` if unmapped. -/
def ptTranslate (pt : PageTable) (vpn : Nat) : Option Nat :=
  match pt with
  | [] => none
  | e :: rest => if e.vpn == vpn then some e.ppn else ptTranslate rest vpn

/-- Removes any mapping for `vpn`. -/
def ptUnmap (pt : PageTable) (vpn : Nat) : PageTable :=
  pt.filter (fun e => e.vpn != vpn)

/-- Attempts to map `(vpn -> ppn, write, exec)`. Rejects W^X violations (`write && exec`)
without mutating the page table. Returns `(newTable, accepted)`. -/
def ptMap (pt : PageTable) (vpn ppn : Nat) (write exec : Bool) : PageTable × Bool :=
  if write && exec then
    (pt, false)
  else
    ({ vpn := vpn, ppn := ppn, write := write, exec := exec } :: ptUnmap pt vpn, true)

/-! ### AArch64 W^X page-table codegen (`X1 = vpn`, `X2 = ppn`, `X3 = write`, `X4 = exec`, `X0 = result`) -/

/-- Compiles `--pagetable map`: maps valid RW page `(vpn=3, ppn=12, write=1, exec=0)`,
passes W^X check, and returns translated `ppn = 12` in `X0`. -/
def ptMapProg : List Instr :=
  [ .movz X1 3#16 0#2,            -- vpn = 3
    .movz X2 12#16 0#2,           -- ppn = 12
    .movz X3 1#16 0#2,            -- write = 1
    .movz X4 0#16 0#2,            -- exec = 0 (W^X valid: RW only)
    .movz X0 0#16 0#2,            -- default result = 0 (rejected)
    .andReg X5 X3 X4,             -- both = write & exec
    .cmpReg X5 XZR,               -- check both == 0
    .bCond Cond.NE 2#19,          -- reject if write && exec
    .orrReg X0 XZR X2,            -- translate hit -> return ppn = 12
    .ret X30 ]

/-- Compiles `--pagetable wx`: attempts RWX mapping `(vpn=3, ppn=12, write=1, exec=1)`,
rejects W^X violation, and returns `0` in `X0`. -/
def ptWxProg : List Instr :=
  [ .movz X1 3#16 0#2,            -- vpn = 3
    .movz X2 12#16 0#2,           -- ppn = 12
    .movz X3 1#16 0#2,            -- write = 1
    .movz X4 1#16 0#2,            -- exec = 1 (W^X violation: RWX!)
    .movz X0 0#16 0#2,            -- default result = 0 (rejected)
    .andReg X5 X3 X4,             -- both = write & exec (= 1)
    .cmpReg X5 XZR,               -- check both == 0
    .bCond Cond.NE 2#19,          -- reject -> skip delivering ppn
    .orrReg X0 XZR X2,            -- unreachable for RWX
    .ret X30 ]

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--pagetable map` (returns `12`). -/
def ptMapMachO : ByteArray :=
  buildMachO64 (ptMapProg.map encode)

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--pagetable wx` (returns `0`). -/
def ptWxMachO : ByteArray :=
  buildMachO64 (ptWxProg.map encode)

/-! ### Machine-checked W^X security, translation, Darwin ABI & Mach-O theorems -/

theorem ptRef_wx_xor (pt : PageTable) (vpn ppn : Nat) (write exec : Bool)
    (hvalid : wxValid pt) :
    wxValid (ptMap pt vpn ppn write exec).1 := by
  unfold ptMap
  by_cases hwx : (write && exec) = true
  · rw [ite_eq_left hwx]
    exact hvalid
  · rw [ite_eq_right hwx]
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | hrest
    · intro ⟨hw, hx⟩
      dsimp only at hw hx
      apply hwx
      simp [hw, hx]
    · simp only [ptUnmap, List.mem_filter] at hrest
      exact hvalid e hrest.1

theorem ptRef_translate_after_map (pt : PageTable) (vpn ppn : Nat) (write exec : Bool)
    (hwx : (write && exec) = false) :
    ptTranslate (ptMap pt vpn ppn write exec).1 vpn = some ppn := by
  simp [ptMap, hwx, ptTranslate]

theorem ptRef_unmap_clears (pt : PageTable) (vpn : Nat) :
    ptTranslate (ptUnmap pt vpn) vpn = none := by
  induction pt with
  | nil => rfl
  | cons e rest ih =>
    unfold ptUnmap
    simp only [List.filter_cons]
    by_cases he : (e.vpn != vpn) = true
    · rw [ite_eq_left he]
      have hne : (e.vpn == vpn) = false := by
        simp only [bne_iff_ne, ne_eq] at he
        simp [he]
      simp [ptTranslate, hne]
      exact ih
    · rw [ite_eq_right he]
      exact ih

theorem ptMap_no_x18 : ∀ i ∈ ptMapProg, usesReg X18 i = false := by
  decide

theorem ptWx_no_x18 : ∀ i ∈ ptWxProg, usesReg X18 i = false := by
  decide

theorem ptMap_sp_aligned_16 : ∀ i ∈ ptMapProg, Imp.preservesSPAlign16 i = true := by
  decide

theorem ptWx_sp_aligned_16 : ∀ i ∈ ptWxProg, Imp.preservesSPAlign16 i = true := by
  decide

theorem ptMap_preserves_fp_lr :
    ∀ i ∈ ptMapProg, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem ptWx_preserves_fp_lr :
    ∀ i ∈ ptWxProg, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem ptMap_instr_preserved (k : Nat) (hk : k < ptMapProg.length) :
    ((buildMachO64Bytes (ptMapProg.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode ptMapProg[k]) :=
  buildMachO64_instr_preserved ptMapProg k hk

theorem ptWx_instr_preserved (k : Nat) (hk : k < ptWxProg.length) :
    ((buildMachO64Bytes (ptWxProg.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode ptWxProg[k]) :=
  buildMachO64_instr_preserved ptWxProg k hk

#print axioms ptRef_wx_xor
#print axioms ptRef_translate_after_map
#print axioms ptRef_unmap_clears
#print axioms ptMap_no_x18
#print axioms ptWx_no_x18
#print axioms ptMap_sp_aligned_16
#print axioms ptWx_sp_aligned_16
#print axioms ptMap_preserves_fp_lr
#print axioms ptWx_preserves_fp_lr
#print axioms ptMap_instr_preserved
#print axioms ptWx_instr_preserved

end Arm64.PageTable
