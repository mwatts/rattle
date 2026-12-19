-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO
import Arm64.Imp

namespace Arm64.Quorum

open Arm64
open Arm64.MachO

/-- Cluster parameters for a 5-replica strict quorum (`R = 3, W = 3, R + W = 6 > 5`). -/
def QUORUM_N : Nat := 5
def QUORUM_R : Nat := 3
def QUORUM_W : Nat := 3

/-- Computes the maximum version number across a list of replica versions. -/
def maxVer (vs : List Nat) : Nat :=
  vs.foldl max 0

/-- Appends a new write version `ver` monotonically (never decreasing below `maxVer`). -/
def quorumNextVer (vs : List Nat) (ver : Nat) : Nat :=
  max (maxVer vs) ver

/-! ### AArch64 quorum codegen (`X1..X3 = read quorum versions`, `X0 = result`) -/

/-- Compiles `--quorum latest`: read quorum versions `[2, 7, 4]` -> selects highest version `7`. -/
def quorumLatestProg : List Instr :=
  [ .movz X1 2#16 0#2,            -- replica A version = 2 (stale)
    .movz X2 7#16 0#2,            -- replica B version = 7 (latest)
    .movz X3 4#16 0#2,            -- replica C version = 4 (stale)
    .orrReg X0 XZR X1,            -- max = vA (2)
    .cmpReg X2 X0,
    .bCond Cond.LS 2#19,          -- if vB <= max, skip
    .orrReg X0 XZR X2,            -- max = vB (7)
    .cmpReg X3 X0,
    .bCond Cond.LS 2#19,          -- if vC <= max, skip
    .orrReg X0 XZR X3,            -- max = vC
    .ret X30 ]

/-- Compiles `--quorum overlap`: checks `R + W - N = 3 + 3 - 5 = 1` overlap across `N = 5` replicas. -/
def quorumOverlapProg : List Instr :=
  [ .movz X1 3#16 0#2,            -- R = 3
    .movz X2 3#16 0#2,            -- W = 3
    .movz X3 5#16 0#2,            -- N = 5
    .addReg X4 X1 X2,             -- X4 = R + W = 6
    .movz X0 0#16 0#2,            -- default overlap = 0
    .cmpReg X4 X3,                -- check R + W > N
    .bCond Cond.LS 2#19,          -- if R + W <= N, keep 0
    .subReg X0 X4 X3,             -- overlap = R + W - N = 1
    .ret X30 ]

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--quorum latest` (returns `7`). -/
def quorumLatestMachO : ByteArray :=
  buildMachO64 (quorumLatestProg.map encode)

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--quorum overlap` (returns `1`). -/
def quorumOverlapMachO : ByteArray :=
  buildMachO64 (quorumOverlapProg.map encode)

/-! ### Machine-checked quorum intersection, latest-version, monotonicity, Darwin ABI & Mach-O theorems -/

/-- Pigeonhole intersection guarantee: whenever `r + w > n`, the overlap `r + w - n` is positive. -/
theorem quorumRef_intersect (n r w : Nat) (h : n < r + w) :
    0 < (r + w) - n := by
  omega

/-- Latest-version helper: `foldl max acc vs` is always `≥ acc`. -/
private theorem foldl_max_ge_init (acc : Nat) (vs : List Nat) :
    acc ≤ vs.foldl max acc := by
  induction vs generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons v rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left acc v) (ih (max acc v))

/-- Latest-version wins: every replica version in the read quorum is `≤ maxVer vs`. -/
theorem quorumRef_latest_wins (vs : List Nat) (v : Nat) (hin : v ∈ vs) :
    v ≤ maxVer vs := by
  unfold maxVer
  have hgen : ∀ (acc : Nat) (xs : List Nat), v ∈ xs → v ≤ xs.foldl max acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro h; cases h
    | cons x rest ih =>
      intro h
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at h
      rcases h with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right acc v) (foldl_max_ge_init (max acc v) rest)
      · exact ih (max acc x) hrest
  exact hgen 0 vs hin

/-- Monotonicity: any newly proposed quorum write version is `≥ maxVer vs`. -/
theorem quorumRef_mono (vs : List Nat) (ver : Nat) :
    maxVer vs ≤ quorumNextVer vs ver :=
  Nat.le_max_left ..

theorem quorumLatest_no_x18 : ∀ i ∈ quorumLatestProg, usesReg X18 i = false := by
  decide

theorem quorumOverlap_no_x18 : ∀ i ∈ quorumOverlapProg, usesReg X18 i = false := by
  decide

theorem quorumLatest_sp_aligned_16 : ∀ i ∈ quorumLatestProg, Imp.preservesSPAlign16 i = true := by
  decide

theorem quorumOverlap_sp_aligned_16 : ∀ i ∈ quorumOverlapProg, Imp.preservesSPAlign16 i = true := by
  decide

theorem quorumLatest_preserves_fp_lr :
    ∀ i ∈ quorumLatestProg, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem quorumOverlap_preserves_fp_lr :
    ∀ i ∈ quorumOverlapProg, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem quorumLatest_instr_preserved (k : Nat) (hk : k < quorumLatestProg.length) :
    ((buildMachO64Bytes (quorumLatestProg.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode quorumLatestProg[k]) :=
  buildMachO64_instr_preserved quorumLatestProg k hk

theorem quorumOverlap_instr_preserved (k : Nat) (hk : k < quorumOverlapProg.length) :
    ((buildMachO64Bytes (quorumOverlapProg.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode quorumOverlapProg[k]) :=
  buildMachO64_instr_preserved quorumOverlapProg k hk

#print axioms quorumRef_intersect
#print axioms quorumRef_latest_wins
#print axioms quorumRef_mono
#print axioms quorumLatest_no_x18
#print axioms quorumOverlap_no_x18
#print axioms quorumLatest_sp_aligned_16
#print axioms quorumOverlap_sp_aligned_16
#print axioms quorumLatest_preserves_fp_lr
#print axioms quorumOverlap_preserves_fp_lr
#print axioms quorumLatest_instr_preserved
#print axioms quorumOverlap_instr_preserved

end Arm64.Quorum
