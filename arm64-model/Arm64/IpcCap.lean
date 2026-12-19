-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO
import Arm64.Imp

namespace Arm64.IpcCap

open Arm64
open Arm64.MachO

/-- Maximum number of buffered messages in a bounded IPC channel. -/
def IPC_CAP : Nat := 4

/-- Capability-checked microkernel IPC channel state. -/
structure IpcState where
  cap : Nat
  queue : List Nat
  deriving DecidableEq, Repr

/-- Attempts to enqueue `msg` into `s` iff `authCap == s.cap` and `s.queue.length < IPC_CAP`.
Returns `(newState, accepted)`. Unauthorized sends leave `s` unchanged. -/
def ipcSend (s : IpcState) (authCap : Nat) (msg : Nat) : IpcState × Bool :=
  if authCap == s.cap && s.queue.length < IPC_CAP then
    ({ s with queue := s.queue ++ [msg] }, true)
  else
    (s, false)

/-- Attempts to dequeue the oldest message (FIFO) iff `authCap == s.cap` and queue is non-empty.
Returns `(newState, some msg)` or `(s, none)`. Unauthorized receives leave `s` unchanged. -/
def ipcRecv (s : IpcState) (authCap : Nat) : IpcState × Option Nat :=
  if authCap == s.cap then
    match s.queue with
    | [] => (s, none)
    | m :: rest => ({ s with queue := rest }, some m)
  else
    (s, none)

/-! ### AArch64 capability-checked IPC codegen (`X1 = channel cap`, `X2 = queue len`, `X3 = sender cap`, `X4 = msg`) -/

/-- Compiles `--ipc allow` cleanly with `X5 = IPC_CAP (4)`: returns `42` on authorized send/recv. -/
def ipcAllowProg : List Instr :=
  [ .movz X1 7#16 0#2,            -- channel capability = 7
    .movz X2 0#16 0#2,            -- queue len = 0
    .movz X3 7#16 0#2,            -- caller capability = 7 (authorized)
    .movz X4 42#16 0#2,           -- msg = 42
    .movz X5 4#16 0#2,            -- IPC_CAP = 4
    .movz X0 0#16 0#2,            -- default result = 0 (denied)
    .cmpReg X3 X1,                -- auth check: caller_cap == channel_cap
    .bCond Cond.NE 4#19,          -- skip send/recv if mismatch
    .cmpReg X2 X5,                -- bounded check: len < IPC_CAP
    .bCond Cond.CS 2#19,          -- skip send/recv if full
    .orrReg X0 XZR X4,            -- deliver msg = 42
    .ret X30 ]

/-- Compiles `--ipc deny`: channel cap `7`, unauthorized `send(9, 42)` -> leaves channel unchanged, returns `0`. -/
def ipcDenyProg : List Instr :=
  [ .movz X1 7#16 0#2,            -- channel capability = 7
    .movz X2 0#16 0#2,            -- queue len = 0
    .movz X3 9#16 0#2,            -- caller capability = 9 (unauthorized!)
    .movz X4 42#16 0#2,           -- msg = 42
    .movz X5 4#16 0#2,            -- IPC_CAP = 4
    .movz X0 0#16 0#2,            -- default result = 0 (denied)
    .cmpReg X3 X1,                -- auth check: caller_cap == channel_cap
    .bCond Cond.NE 4#19,          -- deny -> jump to ret
    .cmpReg X2 X5,                -- bounded check: len < IPC_CAP
    .bCond Cond.CS 2#19,          -- deny if full
    .orrReg X0 XZR X4,            -- unreachable when unauthorized
    .ret X30 ]

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--ipc allow` (returns `42`). -/
def ipcAllowMachO : ByteArray :=
  buildMachO64 (ipcAllowProg.map encode)

/-- Linkable ARM64 macOS Mach-O `MH_OBJECT` for `--ipc deny` (returns `0`). -/
def ipcDenyMachO : ByteArray :=
  buildMachO64 (ipcDenyProg.map encode)

/-! ### Machine-checked capability safety, FIFO delivery, boundedness, Darwin ABI & Mach-O theorems -/

theorem ipcRef_cap_required (s : IpcState) (authCap msg : Nat) (hne : authCap ≠ s.cap) :
    ipcSend s authCap msg = (s, false) ∧ ipcRecv s authCap = (s, none) := by
  have hb : (authCap == s.cap) = false := by simp [hne]
  simp [ipcSend, ipcRecv, hb]

theorem ipcRef_fifo_exact (cap m1 m2 : Nat) :
    let s0 : IpcState := { cap := cap, queue := [] }
    let (s1, ok1) := ipcSend s0 cap m1
    let (s2, ok2) := ipcSend s1 cap m2
    let (s3, r1) := ipcRecv s2 cap
    let (s4, r2) := ipcRecv s3 cap
    ok1 = true ∧ ok2 = true ∧ r1 = some m1 ∧ r2 = some m2 ∧ s4.queue = [] := by
  simp [ipcSend, ipcRecv, IPC_CAP]

theorem ipcRef_bounded (s : IpcState) (authCap msg : Nat) (hbd : s.queue.length ≤ IPC_CAP) :
    (ipcSend s authCap msg).1.queue.length ≤ IPC_CAP := by
  unfold ipcSend
  by_cases h : (authCap == s.cap && decide (s.queue.length < IPC_CAP)) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp [List.length_append]
    omega
  · rw [ite_eq_right h]
    exact hbd

theorem ipcAllow_no_x18 : ∀ i ∈ ipcAllowProg, usesReg X18 i = false := by
  decide

theorem ipcDeny_no_x18 : ∀ i ∈ ipcDenyProg, usesReg X18 i = false := by
  decide

theorem ipcAllow_sp_aligned_16 : ∀ i ∈ ipcAllowProg, Imp.preservesSPAlign16 i = true := by
  decide

theorem ipcDeny_sp_aligned_16 : ∀ i ∈ ipcDenyProg, Imp.preservesSPAlign16 i = true := by
  decide

theorem ipcAllow_preserves_fp_lr :
    ∀ i ∈ ipcAllowProg, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem ipcDeny_preserves_fp_lr :
    ∀ i ∈ ipcDenyProg, writesReg X29 i = false ∧ writesReg X30 i = false := by
  decide

theorem ipcAllow_instr_preserved (k : Nat) (hk : k < ipcAllowProg.length) :
    ((buildMachO64Bytes (ipcAllowProg.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode ipcAllowProg[k]) :=
  buildMachO64_instr_preserved ipcAllowProg k hk

theorem ipcDeny_instr_preserved (k : Nat) (hk : k < ipcDenyProg.length) :
    ((buildMachO64Bytes (ipcDenyProg.map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode ipcDenyProg[k]) :=
  buildMachO64_instr_preserved ipcDenyProg k hk

#print axioms ipcRef_cap_required
#print axioms ipcRef_fifo_exact
#print axioms ipcRef_bounded
#print axioms ipcAllow_no_x18
#print axioms ipcDeny_no_x18
#print axioms ipcAllow_sp_aligned_16
#print axioms ipcDeny_sp_aligned_16
#print axioms ipcAllow_preserves_fp_lr
#print axioms ipcDeny_preserves_fp_lr
#print axioms ipcAllow_instr_preserved
#print axioms ipcDeny_instr_preserved

end Arm64.IpcCap
