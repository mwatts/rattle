-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Imp

namespace Arm64.ImpCorrect

open Arm64
open Arm64.Demo
open Arm64.Imp

/-- Registers `X2..X9` match the logical `Imp` environment `env`. -/
def EnvMatches (env : Env) (s : State) : Prop :=
  ∀ v : Var, s.getReg (varReg v) = env v

/-- True iff `stmt` is straight-line + `if`/`else` (no `loop`). -/
def isStructured : Stmt → Bool
  | .skip => true
  | .assign _ _ => true
  | .seq s1 s2 => isStructured s1 && isStructured s2
  | .ite _ t e => isStructured t && isStructured e
  | .loop _ _ => false

/-- Maximum 16-byte stack slots required to evaluate an `AExpr`. -/
def aexprSlots : AExpr → Nat
  | .const _ => 1
  | .var _ => 1
  | .add a b => max (aexprSlots a) (1 + aexprSlots b)
  | .sub a b => max (aexprSlots a) (1 + aexprSlots b)
  | .mul a b => max (aexprSlots a) (1 + aexprSlots b)

theorem aexprSlots_pos (e : AExpr) : 1 ≤ aexprSlots e := by
  induction e with
  | const _ | var _ => simp [aexprSlots]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [aexprSlots]; omega

def bexprSlots : BExpr → Nat
  | .lt a b | .eq a b | .ne a b => max (aexprSlots a) (1 + aexprSlots b)

def stmtSlots : Stmt → Nat
  | .skip => 0
  | .assign _ e => aexprSlots e
  | .seq s1 s2 => max (stmtSlots s1) (stmtSlots s2)
  | .ite c t e => max (bexprSlots c) (max (stmtSlots t) (stmtSlots e))
  | .loop c body => max (bexprSlots c) (stmtSlots body)

private theorem varReg_lt_31 (v : Var) : (varReg v).toNat < 31 := by
  simp [varReg]; omega

private theorem varReg_ne_X0 (v : Var) : varReg v ≠ X0 := by
  intro h; have := congrArg BitVec.toNat h; simp [varReg, X0] at this; omega

private theorem varReg_ne_X1 (v : Var) : varReg v ≠ X1 := by
  intro h; have := congrArg BitVec.toNat h; simp [varReg, X1] at this; omega

private theorem varReg_inj (v w : Var) (h : varReg v = varReg w) : v = w := by
  have := congrArg BitVec.toNat h
  simp only [varReg, BitVec.toNat_ofNat] at this
  exact Fin.ext (by omega)

private theorem u64_add_toNat (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem u64_sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

private theorem pc_step (base : UInt64) (k : Nat) (h : base.toNat + 4 * (k + 1) < 2 ^ 64) :
    (base + UInt64.ofNat (4 * k)) + 4 = base + UInt64.ofNat (4 * (k + 1)) := by
  have hk : (base + UInt64.ofNat (4 * k)).toNat = base.toNat + 4 * k := by
    rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']; omega
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat (h := by rw [hk]; change base.toNat + 4 * k + 4 < 2 ^ 64; omega),
      hk, u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']
  change base.toNat + 4 * k + 4 = base.toNat + 4 * (k + 1) % 2 ^ 64; omega

private theorem sp_sub16_toNat {sp : UInt64} (h : 16 ≤ sp.toNat) :
    (sp - 16).toNat = sp.toNat - 16 :=
  u64_sub_toNat (by simpa [show (16 : UInt64).toNat = 16 from rfl] using h)

private theorem sp_sub32_toNat {sp : UInt64} (h : 32 ≤ sp.toNat) :
    (sp - 32).toNat = sp.toNat - 32 :=
  u64_sub_toNat (by simpa [show (32 : UInt64).toNat = 32 from rfl] using h)

private theorem sp_sub32_eq (sp : UInt64) (h : 32 ≤ sp.toNat) :
    (sp - 16) - 16 = sp - 32 := by
  apply UInt64.toNat_inj.mp
  have h1 := sp_sub16_toNat (sp := sp) (by omega)
  have h2 := sp_sub16_toNat (sp := sp - 16) (by omega)
  have h3 := sp_sub32_toNat (sp := sp) h
  rw [h2, h1, h3]; omega

private theorem sp_sub32_add16 (sp : UInt64) (h : 32 ≤ sp.toNat) :
    (sp - 32) + 16 = sp - 16 := by
  apply UInt64.toNat_inj.mp
  have h1 := sp_sub16_toNat (sp := sp) (by omega)
  have h3 := sp_sub32_toNat (sp := sp) h
  rw [u64_add_toNat (h := by rw [h3]; change sp.toNat - 32 + 16 < 2 ^ 64; have := UInt64.toNat_lt sp; omega), h3, h1]
  change sp.toNat - 32 + 16 = sp.toNat - 16; omega

private theorem sp_sub32_add32 (sp : UInt64) (h : 32 ≤ sp.toNat) :
    (sp - 32) + 32 = sp := by
  apply UInt64.toNat_inj.mp
  have h3 := sp_sub32_toNat (sp := sp) h
  rw [u64_add_toNat (h := by rw [h3]; change sp.toNat - 32 + 32 < 2 ^ 64; have := UInt64.toNat_lt sp; omega), h3]
  change sp.toNat - 32 + 32 = sp.toNat; omega

private theorem sp_sub16_add16 (sp : UInt64) (h : 16 ≤ sp.toNat) :
    (sp - 16) + 16 = sp := by
  apply UInt64.toNat_inj.mp
  have h1 := sp_sub16_toNat (sp := sp) h
  rw [u64_add_toNat (h := by rw [h1]; change sp.toNat - 16 + 16 < 2 ^ 64; have := UInt64.toNat_lt sp; omega), h1]
  change sp.toNat - 16 + 16 = sp.toNat; omega

private theorem getReg_setPc (s : State) (p : UInt64) (r : Reg) :
    ({ s with pc := p } : State).getReg r = s.getReg r := rfl

private theorem movk_reassemble (n : UInt64) :
    (let v0 := UInt64.ofNat (BitVec.ofNat 16 n.toNat).toNat <<< UInt64.ofNat ((0#2).toNat * 16)
     let v1 := (v0 &&& ~~~((0xffff : UInt64) <<< UInt64.ofNat ((1#2).toNat * 16))) |||
               (UInt64.ofNat (BitVec.ofNat 16 (n >>> 16).toNat).toNat <<< UInt64.ofNat ((1#2).toNat * 16))
     let v2 := (v1 &&& ~~~((0xffff : UInt64) <<< UInt64.ofNat ((2#2).toNat * 16))) |||
               (UInt64.ofNat (BitVec.ofNat 16 (n >>> 32).toNat).toNat <<< UInt64.ofNat ((2#2).toNat * 16))
     (v2 &&& ~~~((0xffff : UInt64) <<< UInt64.ofNat ((3#2).toNat * 16))) |||
     (UInt64.ofNat (BitVec.ofNat 16 (n >>> 48).toNat).toNat <<< UInt64.ofNat ((3#2).toNat * 16))) = n := by
  have of16 : ∀ x : UInt64, (UInt64.ofNat (BitVec.ofNat 16 x.toNat).toNat).toBitVec = (x.toBitVec.setWidth 16).setWidth 64 := by
    intro x; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show x.toNat % 65536 < 2 ^ 64 by omega)]
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
             UInt64.toBitVec_shiftLeft, of16]
  simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat, BitVec.toNat_ofNat]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals first | omega | simp

private theorem sp_sub16_eq_add_imm (s : State) :
    (exec (.subImm SP SP 16#12 0#1) s) = { s with sp := s.sp - 16, pc := s.pc + 4 } := rfl

private theorem sp_add16_eq_add_imm (s : State) :
    (exec (.addImm SP SP 16#12 0#1) s) = { s with sp := s.sp + 16, pc := s.pc + 4 } := rfl

private theorem str64_sp_eq (s : State) :
    (exec (.str64 X0 SP 0#12) s) = { s with mem := writeU64 s.mem s.sp (s.getReg X0), pc := s.pc + 4 } := by
  simp [exec, State.getRegSP, SP]

private theorem ldr64_sp_eq (rt : Reg) (imm : BitVec 12) (s : State) :
    (exec (.ldr64 rt SP imm) s) = { s.setReg rt (readU64 s.mem (s.sp + UInt64.ofNat (imm.toNat * 8))) with pc := s.pc + 4 } := by
  simp [exec, State.getRegSP, SP]

private theorem step_get (s : State) (prog : List Instr) (base : UInt64) (idx : Nat) (instr : Instr)
    (hh : s.halted = false)
    (hp : s.pc = base + UInt64.ofNat (4 * idx))
    (hi : idx < prog.length)
    (hg : prog[idx]'hi = instr)
    (hcode : CodeLoaded s.mem base prog) :
    step s = exec instr s := by
  have h := step_at s prog base idx hh hp hi hcode
  rw [hg] at h; exact h

/-- Stepping a single `movz`/`movk`/`orrReg`/`addReg`/`subReg`/`mul`/`ldr64`/`str64`/`addImm SP`/`subImm SP`
list preserves `EnvMatches` as long as `rd ∈ {X0, X1, SP}`. -/
private theorem exec_loadConst_X0
    (prog : List Instr) (base : UInt64) (idx : Nat) (n : UInt64) (s : State)
    (hh : s.halted = false)
    (hp : s.pc = base + UInt64.ofNat (4 * idx))
    (hbound : base.toNat + 4 * (idx + 4) < 2 ^ 64)
    (hlen : idx + 4 ≤ prog.length)
    (hcode : CodeLoaded s.mem base prog)
    (hsub : ∀ (j : Nat) (hj : j < 4), prog[idx + j]'(by omega) = (loadConst X0 n)[j]'(by simp [loadConst]; omega)) :
    let s' := run 4 s
    s'.halted = false ∧ s'.mem = s.mem ∧ s'.sp = s.sp ∧
    s'.pc = base + UInt64.ofNat (4 * (idx + 4)) ∧
    s'.getReg X0 = n ∧
    (∀ r : Reg, r ≠ X0 → s'.getReg r = s.getReg r) := by
  have hlen4 : (loadConst X0 n).length = 4 := rfl
  have s0 : step s = exec (loadConst X0 n)[0] s :=
    step_get s prog base idx _ hh hp (by omega) (by simpa using hsub 0 (by omega)) hcode
  let st1 := exec (loadConst X0 n)[0] s
  have h1p : st1.pc = base + UInt64.ofNat (4 * (idx + 1)) := by
    change s.pc + 4 = _; rw [hp]; exact pc_step base idx (by omega)
  have h1h : st1.halted = false := by rw [show st1.halted = s.halted from halted_setReg ..]; exact hh
  have h1m : st1.mem = s.mem := mem_setReg ..
  have s1 : step st1 = exec (loadConst X0 n)[1] st1 :=
    step_get st1 prog base (idx + 1) _ h1h h1p (by omega) (hsub 1 (by omega)) (by rw [h1m]; exact hcode)
  let st2 := exec (loadConst X0 n)[1] st1
  have h2p : st2.pc = base + UInt64.ofNat (4 * (idx + 2)) := by
    change st1.pc + 4 = _; rw [h1p]; exact pc_step base (idx + 1) (by omega)
  have h2h : st2.halted = false := by rw [show st2.halted = st1.halted from halted_setReg ..]; exact h1h
  have h2m : st2.mem = s.mem := by rw [show st2.mem = st1.mem from mem_setReg ..]; exact h1m
  have s2 : step st2 = exec (loadConst X0 n)[2] st2 :=
    step_get st2 prog base (idx + 2) _ h2h h2p (by omega) (hsub 2 (by omega)) (by rw [h2m]; exact hcode)
  let st3 := exec (loadConst X0 n)[2] st2
  have h3p : st3.pc = base + UInt64.ofNat (4 * (idx + 3)) := by
    change st2.pc + 4 = _; rw [h2p]; exact pc_step base (idx + 2) (by omega)
  have h3h : st3.halted = false := by rw [show st3.halted = st2.halted from halted_setReg ..]; exact h2h
  have h3m : st3.mem = s.mem := by rw [show st3.mem = st2.mem from mem_setReg ..]; exact h2m
  have s3 : step st3 = exec (loadConst X0 n)[3] st3 :=
    step_get st3 prog base (idx + 3) _ h3h h3p (by omega) (hsub 3 (by omega)) (by rw [h3m]; exact hcode)
  have hrun4 : run 4 s = exec (loadConst X0 n)[3] st3 := by
    change step (step (step (step s))) = _
    rw [s0, s1, s2, s3]
  have ex_mz_sp : ∀ (st : State) (imm : BitVec 16) (hw : BitVec 2), (exec (.movz X0 imm hw) st).sp = st.sp := fun _ _ _ => sp_setReg ..
  have ex_mk_sp : ∀ (st : State) (imm : BitVec 16) (hw : BitVec 2), (exec (.movk X0 imm hw) st).sp = st.sp := fun _ _ _ => sp_setReg ..
  have ex_mk_x0 : ∀ (st : State) (imm : BitVec 16) (hw : BitVec 2),
      (exec (.movk X0 imm hw) st).getReg X0 =
        (st.getReg X0 &&& ~~~((0xffff : UInt64) <<< UInt64.ofNat (hw.toNat * 16))) |||
          (UInt64.ofNat imm.toNat <<< UInt64.ofNat (hw.toNat * 16)) := fun st imm hw => by
    dsimp only [exec]; rw [getReg_setPc]; exact getReg_setReg_same st X0 _ (by decide)
  have ex_mz_x0 : ∀ (st : State) (imm : BitVec 16) (hw : BitVec 2),
      (exec (.movz X0 imm hw) st).getReg X0 = UInt64.ofNat imm.toNat <<< UInt64.ofNat (hw.toNat * 16) := fun st imm hw => by
    dsimp only [exec]; rw [getReg_setPc]; exact getReg_setReg_same st X0 _ (by decide)
  have ex_mk_ne : ∀ (st : State) (imm : BitVec 16) (hw : BitVec 2) (r : Reg), r ≠ X0 →
      (exec (.movk X0 imm hw) st).getReg r = st.getReg r := fun st imm hw r hr => by
    dsimp only [exec]; rw [getReg_setPc]; exact getReg_setReg_ne st X0 r _ (Ne.symm hr)
  have ex_mz_ne : ∀ (st : State) (imm : BitVec 16) (hw : BitVec 2) (r : Reg), r ≠ X0 →
      (exec (.movz X0 imm hw) st).getReg r = st.getReg r := fun st imm hw r hr => by
    dsimp only [exec]; rw [getReg_setPc]; exact getReg_setReg_ne st X0 r _ (Ne.symm hr)
  refine ⟨by rw [hrun4]; exact halted_setReg .. |>.trans h3h,
          by rw [hrun4]; exact mem_setReg .. |>.trans h3m,
          by rw [hrun4]
             simp only [loadConst, List.getElem_cons_zero, List.getElem_cons_succ, st3, st2, st1, ex_mk_sp, ex_mz_sp],
          by rw [hrun4]; change st3.pc + 4 = _; rw [h3p]; exact pc_step base (idx + 3) (by omega),
          by rw [hrun4]
             simp only [loadConst, List.getElem_cons_zero, List.getElem_cons_succ, st3, st2, st1, ex_mk_x0, ex_mz_x0]
             exact movk_reassemble n,
          by intro r hr
             rw [hrun4]
             simp only [loadConst, List.getElem_cons_zero, List.getElem_cons_succ, st3, st2, st1, ex_mk_ne _ _ _ r hr, ex_mz_ne _ _ _ r hr]⟩

private theorem exec_push_X0
    (prog : List Instr) (base : UInt64) (idx : Nat) (s : State) (val : UInt64)
    (hh : s.halted = false)
    (hp : s.pc = base + UInt64.ofNat (4 * idx))
    (hx0 : s.getReg X0 = val)
    (hsp_lo : 16 ≤ s.sp.toNat)
    (hsp_hi : s.sp.toNat + 16 ≤ 2 ^ 64)
    (hbound : base.toNat + 4 * (idx + 2) < 2 ^ 64)
    (hlen : idx + 2 ≤ prog.length)
    (hcode : CodeLoaded s.mem base prog)
    (hg0 : prog[idx]'(by omega) = .subImm SP SP 16#12 0#1)
    (hg1 : prog[idx + 1]'(by omega) = .str64 X0 SP 0#12) :
    let s' := run 2 s
    s'.halted = false ∧ s'.sp = s.sp - 16 ∧
    s'.pc = base + UInt64.ofNat (4 * (idx + 2)) ∧
    readU64 s'.mem (s.sp - 16) = val ∧
    (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x) ∧
    (∀ r : Reg, r.toNat < 31 → s'.getReg r = s.getReg r) := by
  have s0 : step s = exec (.subImm SP SP 16#12 0#1) s :=
    step_get s prog base idx _ hh hp (by omega) hg0 hcode
  let st1 := exec (.subImm SP SP 16#12 0#1) s
  have h1p : st1.pc = base + UInt64.ofNat (4 * (idx + 1)) := by
    change s.pc + 4 = _; rw [hp]; exact pc_step base idx (by omega)
  have h1h : st1.halted = false := by rw [show st1 = { s with sp := s.sp - 16, pc := s.pc + 4 } from sp_sub16_eq_add_imm s]; exact hh
  have h1m : st1.mem = s.mem := by rw [show st1 = { s with sp := s.sp - 16, pc := s.pc + 4 } from sp_sub16_eq_add_imm s]
  have h1sp : st1.sp = s.sp - 16 := by rw [show st1 = { s with sp := s.sp - 16, pc := s.pc + 4 } from sp_sub16_eq_add_imm s]
  have s1 : step st1 = exec (.str64 X0 SP 0#12) st1 :=
    step_get st1 prog base (idx + 1) _ h1h h1p (by omega) hg1 (by rw [h1m]; exact hcode)
  have hrun2 : run 2 s = exec (.str64 X0 SP 0#12) st1 := by change step (step s) = _; rw [s0, s1]
  have hsp16 : (s.sp - 16).toNat = s.sp.toNat - 16 := sp_sub16_toNat hsp_lo
  have hst1_x0 : st1.getReg X0 = val := by
    rw [show st1 = { s with sp := s.sp - 16, pc := s.pc + 4 } from sp_sub16_eq_add_imm s]; exact hx0
  rw [hrun2, str64_sp_eq]
  refine ⟨h1h, h1sp,
          by change st1.pc + 4 = _; rw [h1p]; exact pc_step base (idx + 1) (by omega),
          by change readU64 (writeU64 st1.mem st1.sp (st1.getReg X0)) (s.sp - 16) = val
             rw [h1m, h1sp, hst1_x0]
             exact readU64_writeU64_self s.mem (s.sp - 16) val (by omega),
          by intro x hx
             change writeU64 st1.mem st1.sp (st1.getReg X0) x = s.mem x
             rw [h1m, h1sp]
             exact writeU64_outside s.mem (s.sp - 16) _ x (by omega) (by omega),
          by intro r _
             change st1.getReg r = s.getReg r
             rw [show st1 = { s with sp := s.sp - 16, pc := s.pc + 4 } from sp_sub16_eq_add_imm s]; rfl⟩

private theorem exec_bin_tail
    (prog : List Instr) (base : UInt64) (idx : Nat) (s : State) (sp0 va vb : UInt64)
    (op : Instr) (fn : UInt64 → UInt64 → UInt64)
    (hop : ∀ st : State, exec op st = { (st.setReg X0 (fn (st.getReg X0) (st.getReg X1))) with pc := st.pc + 4 })
    (hh : s.halted = false)
    (hp : s.pc = base + UInt64.ofNat (4 * idx))
    (hsp : s.sp = sp0 - 32)
    (hsp_lo : 32 ≤ sp0.toNat)
    (hsp_hi : sp0.toNat + 16 ≤ 2 ^ 64)
    (hva : readU64 s.mem (sp0 - 16) = va)
    (hvb : readU64 s.mem (sp0 - 32) = vb)
    (hbound : base.toNat + 4 * (idx + 5) < 2 ^ 64)
    (hlen : idx + 5 ≤ prog.length)
    (hcode : CodeLoaded s.mem base prog)
    (hget : ∀ (j : Nat) (hj : j < 5),
      prog[idx + j]'(by omega) =
        ([.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, op, .addImm SP SP 16#12 0#1, .str64 X0 SP 0#12] : List Instr)[j]'(by simp; omega)) :
    let s' := run 5 s
    s'.halted = false ∧
    s'.pc = base + UInt64.ofNat (4 * (idx + 5)) ∧
    s'.sp = sp0 - 16 ∧
    readU64 s'.mem (sp0 - 16) = fn va vb ∧
    (∀ r : Reg, r ≠ X0 → r ≠ X1 → r.toNat < 31 → s'.getReg r = s.getReg r) ∧
    (∀ x : UInt64, (x.toNat < sp0.toNat - 16 ∨ sp0.toNat ≤ x.toNat) → s'.mem x = s.mem x) := by
  have st0 : step s = exec (.ldr64 X1 SP 0#12) s :=
    step_get s prog base idx _ hh hp (by omega) (by simpa using hget 0 (by omega)) hcode
  let s1 := exec (.ldr64 X1 SP 0#12) s
  have h1p : s1.pc = base + UInt64.ofNat (4 * (idx + 1)) := by change s.pc + 4 = _; rw [hp]; exact pc_step base idx (by omega)
  have h1h : s1.halted = false := by rw [show s1.halted = s.halted from halted_setReg ..]; exact hh
  have h1m : s1.mem = s.mem := mem_setReg ..
  have h1sp : s1.sp = sp0 - 32 := by rw [show s1.sp = s.sp from sp_setReg .., hsp]
  have st1 : step s1 = exec (.ldr64 X0 SP 2#12) s1 :=
    step_get s1 prog base (idx + 1) _ h1h h1p (by omega) (hget 1 (by omega)) (by rw [h1m]; exact hcode)
  let s2 := exec (.ldr64 X0 SP 2#12) s1
  have h2p : s2.pc = base + UInt64.ofNat (4 * (idx + 2)) := by change s1.pc + 4 = _; rw [h1p]; exact pc_step base (idx + 1) (by omega)
  have h2h : s2.halted = false := by rw [show s2.halted = s1.halted from halted_setReg ..]; exact h1h
  have h2m : s2.mem = s.mem := by rw [show s2.mem = s1.mem from mem_setReg .., h1m]
  have h2sp : s2.sp = sp0 - 32 := by rw [show s2.sp = s1.sp from sp_setReg .., h1sp]
  have st2 : step s2 = exec op s2 :=
    step_get s2 prog base (idx + 2) _ h2h h2p (by omega) (hget 2 (by omega)) (by rw [h2m]; exact hcode)
  let s3 := exec op s2
  have h3eq : s3 = { s2.setReg X0 (fn (s2.getReg X0) (s2.getReg X1)) with pc := s2.pc + 4 } := hop s2
  have h3p : s3.pc = base + UInt64.ofNat (4 * (idx + 3)) := by rw [h3eq]; change s2.pc + 4 = _; rw [h2p]; exact pc_step base (idx + 2) (by omega)
  have h3h : s3.halted = false := by rw [h3eq]; rw [show (s2.setReg X0 _).halted = s2.halted from halted_setReg ..]; exact h2h
  have h3m : s3.mem = s.mem := by rw [h3eq]; rw [show (s2.setReg X0 _).mem = s2.mem from mem_setReg .., h2m]
  have h3sp : s3.sp = sp0 - 32 := by rw [h3eq]; rw [show (s2.setReg X0 _).sp = s2.sp from sp_setReg .., h2sp]
  have st3 : step s3 = exec (.addImm SP SP 16#12 0#1) s3 :=
    step_get s3 prog base (idx + 3) _ h3h h3p (by omega) (hget 3 (by omega)) (by rw [h3m]; exact hcode)
  let s4 := exec (.addImm SP SP 16#12 0#1) s3
  have h4p : s4.pc = base + UInt64.ofNat (4 * (idx + 4)) := by change s3.pc + 4 = _; rw [h3p]; exact pc_step base (idx + 3) (by omega)
  have h4eq : s4 = { s3 with sp := s3.sp + 16, pc := s3.pc + 4 } := sp_add16_eq_add_imm s3
  have h4h : s4.halted = false := by rw [h4eq]; exact h3h
  have h4m : s4.mem = s.mem := by rw [h4eq]; exact h3m
  have h4sp : s4.sp = sp0 - 16 := by rw [h4eq]; change s3.sp + 16 = _; rw [h3sp]; exact sp_sub32_add16 sp0 hsp_lo
  have st4 : step s4 = exec (.str64 X0 SP 0#12) s4 :=
    step_get s4 prog base (idx + 4) _ h4h h4p (by omega) (hget 4 (by omega)) (by rw [h4m]; exact hcode)
  have h2x1 : s2.getReg X1 = vb := by
    rw [show s2 = _ from ldr64_sp_eq X0 2#12 s1]; dsimp only
    rw [getReg_setPc, getReg_setReg_ne _ X0 X1 _ (by decide)]
    rw [show s1 = _ from ldr64_sp_eq X1 0#12 s]; dsimp only
    rw [getReg_setPc, getReg_setReg_same _ X1 _ (by decide)]
    simp only [show UInt64.ofNat ((0#12).toNat * 8) = 0 from rfl, UInt64.add_zero, hsp, hvb]
  have h2x0 : s2.getReg X0 = va := by
    rw [show s2 = _ from ldr64_sp_eq X0 2#12 s1]; dsimp only
    rw [getReg_setPc, getReg_setReg_same _ X0 _ (by decide)]
    rw [h1m, h1sp, show UInt64.ofNat ((2#12).toNat * 8) = 16 from rfl, sp_sub32_add16 sp0 hsp_lo, hva]
  have h4x0 : s4.getReg X0 = fn va vb := by
    rw [h4eq]; change s3.getReg X0 = _
    rw [h3eq]; dsimp only; rw [getReg_setPc, getReg_setReg_same _ X0 _ (by decide), h2x0, h2x1]
  have hsp16 : (sp0 - 16).toNat = sp0.toNat - 16 := sp_sub16_toNat (by omega)
  have hrun5 : run 5 s = exec (.str64 X0 SP 0#12) s4 := by
    change step (step (step (step (step s)))) = _; rw [st0, st1, st2, st3, st4]
  rw [hrun5, str64_sp_eq]
  refine ⟨h4h,
          by change s4.pc + 4 = _; rw [h4p]; exact pc_step base (idx + 4) (by omega),
          h4sp,
          by change readU64 (writeU64 s4.mem s4.sp (s4.getReg X0)) (sp0 - 16) = fn va vb
             rw [h4m, h4sp, h4x0]
             exact readU64_writeU64_self s.mem (sp0 - 16) (fn va vb) (by omega),
          by intro r hr0 hr1 _
             change s4.getReg r = s.getReg r
             rw [h4eq]; change s3.getReg r = _
             rw [h3eq, getReg_setPc, getReg_setReg_ne _ X0 r _ (Ne.symm hr0)]
             rw [show s2 = _ from ldr64_sp_eq X0 2#12 s1]; dsimp only
             rw [getReg_setPc, getReg_setReg_ne _ X0 r _ (Ne.symm hr0)]
             rw [show s1 = _ from ldr64_sp_eq X1 0#12 s]; dsimp only
             rw [getReg_setPc, getReg_setReg_ne _ X1 r _ (Ne.symm hr1)],
          by intro x hx
             change writeU64 s4.mem s4.sp (s4.getReg X0) x = s.mem x
             rw [h4m, h4sp]
             exact writeU64_outside s.mem (sp0 - 16) _ x (by omega) (by omega)⟩

private theorem compileBin_correct
    (a b : AExpr) (env : Env) (base : UInt64) (pre post : List Instr) (s : State)
    (op : Instr) (fn : UInt64 → UInt64 → UInt64)
    (hop : ∀ st : State, exec op st = { (st.setReg X0 (fn (st.getReg X0) (st.getReg X1))) with pc := st.pc + 4 })
    (iha : ∀ (pre post : List Instr) (s : State),
      s.halted = false → s.pc = base + UInt64.ofNat (4 * pre.length) → EnvMatches env s →
      16 * aexprSlots a ≤ s.sp.toNat → s.sp.toNat + 16 ≤ 2 ^ 64 →
      base.toNat + 4 * (pre ++ compileAExpr a ++ post).length ≤ s.sp.toNat - 16 * aexprSlots a →
      CodeLoaded s.mem base (pre ++ compileAExpr a ++ post) →
      let s' := run (compileAExpr a).length s
      s'.halted = false ∧ s'.pc = base + UInt64.ofNat (4 * (pre.length + (compileAExpr a).length)) ∧
      s'.sp = s.sp - 16 ∧ readU64 s'.mem (s.sp - 16) = a.eval env ∧ EnvMatches env s' ∧
      (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * aexprSlots a ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x))
    (ihb : ∀ (pre post : List Instr) (s : State),
      s.halted = false → s.pc = base + UInt64.ofNat (4 * pre.length) → EnvMatches env s →
      16 * aexprSlots b ≤ s.sp.toNat → s.sp.toNat + 16 ≤ 2 ^ 64 →
      base.toNat + 4 * (pre ++ compileAExpr b ++ post).length ≤ s.sp.toNat - 16 * aexprSlots b →
      CodeLoaded s.mem base (pre ++ compileAExpr b ++ post) →
      let s' := run (compileAExpr b).length s
      s'.halted = false ∧ s'.pc = base + UInt64.ofNat (4 * (pre.length + (compileAExpr b).length)) ∧
      s'.sp = s.sp - 16 ∧ readU64 s'.mem (s.sp - 16) = b.eval env ∧ EnvMatches env s' ∧
      (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * aexprSlots b ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x))
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * pre.length))
    (henv : EnvMatches env s)
    (hslots : 16 * max (aexprSlots a) (1 + aexprSlots b) ≤ s.sp.toNat)
    (hsp_hi : s.sp.toNat + 16 ≤ 2 ^ 64)
    (hdisj : base.toNat + 4 * (pre ++ (compileAExpr a ++ compileAExpr b ++
      [.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, op, .addImm SP SP 16#12 0#1, .str64 X0 SP 0#12]) ++ post).length ≤
      s.sp.toNat - 16 * max (aexprSlots a) (1 + aexprSlots b))
    (hcode : CodeLoaded s.mem base (pre ++ (compileAExpr a ++ compileAExpr b ++
      [.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, op, .addImm SP SP 16#12 0#1, .str64 X0 SP 0#12]) ++ post)) :
    let s' := run ((compileAExpr a).length + (compileAExpr b).length + 5) s
    s'.halted = false ∧
    s'.pc = base + UInt64.ofNat (4 * (pre.length + ((compileAExpr a).length + (compileAExpr b).length + 5))) ∧
    s'.sp = s.sp - 16 ∧
    readU64 s'.mem (s.sp - 16) = fn (a.eval env) (b.eval env) ∧
    EnvMatches env s' ∧
    (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * max (aexprSlots a) (1 + aexprSlots b) ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x) := by
  let tail : List Instr := [.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, op, .addImm SP SP 16#12 0#1, .str64 X0 SP 0#12]
  have hassoc_a : pre ++ (compileAExpr a ++ compileAExpr b ++ tail) ++ post =
      pre ++ compileAExpr a ++ (compileAExpr b ++ tail ++ post) := by simp [tail, List.append_assoc]
  rw [hassoc_a] at hdisj hcode
  obtain ⟨ha_h, ha_p, ha_sp, ha_v, ha_env, ha_m⟩ := iha pre (compileAExpr b ++ tail ++ post) s
    hhalted hpc henv (by omega) hsp_hi (by omega) hcode
  let s1 := run (compileAExpr a).length s
  have hsp1_nat : s1.sp.toNat = s.sp.toNat - 16 := by
    rw [ha_sp]; exact sp_sub16_toNat (by have := aexprSlots_pos a; omega)
  have hprog_bound : base.toNat + 4 * (pre ++ compileAExpr a ++ (compileAExpr b ++ tail ++ post)).length < 2 ^ 64 := by omega
  have hassoc_b : pre ++ compileAExpr a ++ (compileAExpr b ++ tail ++ post) =
      (pre ++ compileAExpr a) ++ compileAExpr b ++ (tail ++ post) := by simp [List.append_assoc]
  have hcode1 : CodeLoaded s1.mem base ((pre ++ compileAExpr a) ++ compileAExpr b ++ (tail ++ post)) := by
    rw [← hassoc_b]
    exact CodeLoaded_of_mem_eq hcode (by omega) (fun x hx => ha_m x (Or.inl (by omega)))
  obtain ⟨hb_h, hb_p, hb_sp, hb_v, hb_env, hb_m⟩ := ihb (pre ++ compileAExpr a) (tail ++ post) s1
    ha_h (by simpa [List.length_append] using ha_p) ha_env (by rw [hsp1_nat]; omega) (by omega)
    (by rw [← hassoc_b, hsp1_nat]; omega) hcode1
  let s2 := run (compileAExpr b).length s1
  have hb_pos := aexprSlots_pos b
  have hsp2_eq : s2.sp = s.sp - 32 := by rw [hb_sp, ha_sp]; exact sp_sub32_eq s.sp (by omega)
  have hsp16_nat := sp_sub16_toNat (sp := s.sp) (by omega)
  have hval_b : readU64 s2.mem (s.sp - 32) = b.eval env := by
    have h16 : s1.sp - 16 = s.sp - 32 := by rw [ha_sp]; exact sp_sub32_eq s.sp (by omega)
    rw [← h16]; exact hb_v
  have hval_a : readU64 s2.mem (s.sp - 16) = a.eval env := by
    rw [← ha_v]
    exact readU64_of_mem_eq (by omega) (fun x hx1 hx2 => hb_m x (Or.inr (by omega)))
  have hcode2 : CodeLoaded s2.mem base ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post)) := by
    have hc1' : CodeLoaded s1.mem base ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post)) := by
      simpa [List.append_assoc] using hcode1
    have hbd : base.toNat + 4 * ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post)).length ≤ 2 ^ 64 := by
      simp only [List.length_append] at hprog_bound ⊢; omega
    exact CodeLoaded_of_mem_eq hc1' hbd (fun x hx => hb_m x (Or.inl (by simp only [List.length_append] at hx hdisj hassoc_b ⊢; omega)))
  rw [run_add, run_add]
  have hlen5 : pre.length + (compileAExpr a).length + (compileAExpr b).length + 5 ≤
      ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post)).length := by
    simp [tail, List.length_append]; omega
  have hget : ∀ (j : Nat) (hj : j < 5),
      ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post))[pre.length + (compileAExpr a).length + (compileAExpr b).length + j]'(by
        simp [tail, List.length_append]; omega) = tail[j]'(by simp [tail]; omega) := by
    intro j hj
    rw [List.getElem_append_right (by simp [List.length_append]; omega)]
    simp only [show pre.length + (compileAExpr a).length + (compileAExpr b).length + j -
        (pre ++ compileAExpr a ++ compileAExpr b).length = j by simp [List.length_append]; omega]
    exact List.getElem_append_left (by simp [tail]; omega)
  obtain ⟨h5h, h5p, h5sp, h5v, h5r, h5m⟩ := exec_bin_tail
    ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post)) base
    (pre.length + (compileAExpr a).length + (compileAExpr b).length) s2 s.sp (a.eval env) (b.eval env)
    op fn hop hb_h (by simpa [List.length_append, Nat.add_assoc] using hb_p) hsp2_eq
    (by omega) hsp_hi hval_a hval_b
    (by simp [tail, List.length_append] at hprog_bound; omega) hlen5 hcode2 hget
  refine ⟨h5h, by simpa [Nat.add_assoc] using h5p, h5sp, h5v,
          fun v => by rw [h5r _ (varReg_ne_X0 v) (varReg_ne_X1 v) (varReg_lt_31 v), hb_env v],
          fun x hx => by rw [h5m x (by omega), hb_m x (by rw [hsp1_nat]; omega), ha_m x (by omega)]⟩

/-- Semantic correctness of `compileAExpr`: pushes `e.eval env` onto `[s.sp - 16]`,
preserving `EnvMatches env` and all memory outside `[s.sp - 16 * aexprSlots e, s.sp)`. -/
theorem compileAExpr_correct (e : AExpr) (env : Env) (base : UInt64) (pre post : List Instr) (s : State)
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * pre.length))
    (henv : EnvMatches env s)
    (hslots : 16 * aexprSlots e ≤ s.sp.toNat)
    (hsp_hi : s.sp.toNat + 16 ≤ 2 ^ 64)
    (hdisj : base.toNat + 4 * (pre ++ compileAExpr e ++ post).length ≤ s.sp.toNat - 16 * aexprSlots e)
    (hcode : CodeLoaded s.mem base (pre ++ compileAExpr e ++ post)) :
    let s' := run (compileAExpr e).length s
    s'.halted = false ∧
    s'.pc = base + UInt64.ofNat (4 * (pre.length + (compileAExpr e).length)) ∧
    s'.sp = s.sp - 16 ∧
    readU64 s'.mem (s.sp - 16) = e.eval env ∧
    EnvMatches env s' ∧
    (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * aexprSlots e ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x) := by
  induction e generalizing pre post s with
  | const n =>
    have hlen : (compileAExpr (.const n)).length = 6 := rfl
    have hbound6 : base.toNat + 4 * (pre.length + 6) < 2 ^ 64 := by
      simp only [List.length_append, hlen] at hdisj; omega
    have hplen : pre.length + 6 ≤ (pre ++ compileAExpr (.const n) ++ post).length := by
      simp only [List.length_append, hlen]; omega
    have hsub4 : ∀ (j : Nat) (hj : j < 4),
        (pre ++ compileAExpr (.const n) ++ post)[pre.length + j]'(by omega) =
          (loadConst X0 n)[j]'(by simp [loadConst]; omega) := by
      intro j hj
      rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_append_right (by omega)]
      simp only [show pre.length + j - pre.length = j by omega, compileAExpr]
      exact List.getElem_append_left (by simp [loadConst]; omega)
    rw [show (compileAExpr (.const n)).length = 4 + 2 from rfl, run_add]
    obtain ⟨h4h, h4m, h4sp, h4p, h4x0, h4r⟩ := exec_loadConst_X0 (pre ++ compileAExpr (.const n) ++ post)
      base pre.length n s hhalted hpc (by omega) (by omega) hcode hsub4
    have hg4 : (pre ++ compileAExpr (.const n) ++ post)[pre.length + 4]'(by omega) = .subImm SP SP 16#12 0#1 := by
      rw [List.getElem_append_left (by simp [hlen])]
      rw [List.getElem_append_right (by omega)]
      simp [compileAExpr, loadConst]
    have hg5 : (pre ++ compileAExpr (.const n) ++ post)[pre.length + 5]'(by omega) = .str64 X0 SP 0#12 := by
      rw [List.getElem_append_left (by simp [hlen])]
      rw [List.getElem_append_right (by omega)]
      simp [compileAExpr, loadConst]
    obtain ⟨fh, fsp, fp, fval, fmem, fr⟩ := exec_push_X0 (pre ++ compileAExpr (.const n) ++ post)
      base (pre.length + 4) (run 4 s) n h4h h4p h4x0 (by rw [h4sp]; simp [aexprSlots] at hslots; omega)
      (by rw [h4sp]; exact hsp_hi) (by omega) (by omega) (by rw [h4m]; exact hcode) hg4 hg5
    refine ⟨fh, by simpa [hlen, Nat.add_assoc] using fp, by rw [fsp, h4sp],
            by rw [h4sp] at fval; exact fval,
            fun v => by rw [fr _ (varReg_lt_31 v), h4r _ (varReg_ne_X0 v), henv v],
            fun x hx => by rw [fmem x (by rw [h4sp]; simp [aexprSlots] at hx; omega), h4m]⟩
  | var v =>
    have hlen : (compileAExpr (.var v)).length = 3 := rfl
    have hbound3 : base.toNat + 4 * (pre.length + 3) < 2 ^ 64 := by
      simp only [List.length_append, hlen] at hdisj; omega
    have hplen : pre.length + 3 ≤ (pre ++ compileAExpr (.var v) ++ post).length := by
      simp only [List.length_append, hlen]; omega
    have hg0 : (pre ++ compileAExpr (.var v) ++ post)[pre.length]'(by omega) = .orrReg X0 XZR (varReg v) := by
      rw [List.getElem_append_left (by simp [hlen])]
      rw [List.getElem_append_right (by omega)]
      simp [compileAExpr]
    have hg1 : (pre ++ compileAExpr (.var v) ++ post)[pre.length + 1]'(by omega) = .subImm SP SP 16#12 0#1 := by
      rw [List.getElem_append_left (by simp [hlen])]
      rw [List.getElem_append_right (by omega)]
      simp [compileAExpr]
    have hg2 : (pre ++ compileAExpr (.var v) ++ post)[pre.length + 2]'(by omega) = .str64 X0 SP 0#12 := by
      rw [List.getElem_append_left (by simp [hlen])]
      rw [List.getElem_append_right (by omega)]
      simp [compileAExpr]
    rw [show (compileAExpr (.var v)).length = 1 + 2 from rfl, run_add]
    have s0 : step s = exec (.orrReg X0 XZR (varReg v)) s :=
      step_get s _ base pre.length _ hhalted hpc (by omega) hg0 hcode
    let st1 := exec (.orrReg X0 XZR (varReg v)) s
    have h1x0 : st1.getReg X0 = env v := by
      dsimp only [st1, exec]
      rw [getReg_setPc, getReg_setReg_same _ X0 _ (by decide), show s.getReg XZR = 0 from rfl, henv v]
      apply UInt64.eq_of_toBitVec_eq; simp
    have h1p : st1.pc = base + UInt64.ofNat (4 * (pre.length + 1)) := by
      change s.pc + 4 = _; rw [hpc]; exact pc_step base pre.length (by omega)
    have h1h : st1.halted = false := by rw [show st1.halted = s.halted from halted_setReg ..]; exact hhalted
    have h1m : st1.mem = s.mem := mem_setReg ..
    have h1sp : st1.sp = s.sp := sp_setReg ..
    obtain ⟨fh, fsp, fp, fval, fmem, fr⟩ := exec_push_X0 (pre ++ compileAExpr (.var v) ++ post)
      base (pre.length + 1) st1 (env v) h1h h1p h1x0 (by rw [h1sp]; simp [aexprSlots] at hslots; omega)
      (by rw [h1sp]; exact hsp_hi) (by omega) (by omega) (by rw [h1m]; exact hcode) hg1 hg2
    have hrun1 : run 1 s = st1 := s0
    rw [hrun1]
    refine ⟨fh, by simpa [hlen, Nat.add_assoc] using fp, by rw [fsp, h1sp],
            by rw [h1sp] at fval; exact fval,
            fun w => by rw [fr _ (varReg_lt_31 w)]
                        dsimp only [st1, exec]
                        rw [getReg_setPc, getReg_setReg_ne _ X0 _ _ (Ne.symm (varReg_ne_X0 w)), henv w],
            fun x hx => by rw [fmem x (by rw [h1sp]; simp [aexprSlots] at hx; omega), h1m]⟩
  | add a b iha ihb =>
    simpa [compileAExpr, AExpr.eval, aexprSlots, List.length_append, Nat.add_assoc] using
      compileBin_correct a b env base pre post s (.addReg X0 X0 X1) (· + ·) (fun _ => rfl)
        iha ihb hhalted hpc henv hslots hsp_hi hdisj hcode
  | sub a b iha ihb =>
    simpa [compileAExpr, AExpr.eval, aexprSlots, List.length_append, Nat.add_assoc] using
      compileBin_correct a b env base pre post s (.subReg X0 X0 X1) (· - ·) (fun _ => rfl)
        iha ihb hhalted hpc henv hslots hsp_hi hdisj hcode
  | mul a b iha ihb =>
    simpa [compileAExpr, AExpr.eval, aexprSlots, List.length_append, Nat.add_assoc] using
      compileBin_correct a b env base pre post s (.mul X0 X0 X1) (· * ·) (fun _ => rfl)
        iha ihb hhalted hpc henv hslots hsp_hi hdisj hcode

private theorem signExtend_pos_19 (n : Nat) (h : n < 2 ^ 18) :
    (UInt64.ofBitVec ((BitVec.ofInt 19 (n : Int) ++ 0#2).signExtend 64)).toNat = 4 * n := by
  have hb_eq : BitVec.ofInt 19 (n : Int) = BitVec.ofNat 19 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hlt : n < 2 ^ 19 := by omega
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg n) (by exact_mod_cast hlt)]
    simp [Nat.mod_eq_of_lt hlt]
  rw [hb_eq]
  have hb : (BitVec.ofNat 19 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have happ : (BitVec.ofNat 19 n ++ 0#2).toNat = 4 * n := by
    simp [BitVec.toNat_append, hb]; omega
  change (BitVec.signExtend 64 (BitVec.ofNat 19 n ++ 0#2)).toNat = 4 * n
  rw [BitVec.signExtend, BitVec.toNat_ofInt]
  have hint : (BitVec.ofNat 19 n ++ 0#2).toInt = (4 * n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [happ]; omega
  rw [hint]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem signExtend_pos_26 (n : Nat) (h : n < 2 ^ 25) :
    (UInt64.ofBitVec ((BitVec.ofInt 26 (n : Int) ++ 0#2).signExtend 64)).toNat = 4 * n := by
  have hb_eq : BitVec.ofInt 26 (n : Int) = BitVec.ofNat 26 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hlt : n < 2 ^ 26 := by omega
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg n) (by exact_mod_cast hlt)]
    simp [Nat.mod_eq_of_lt hlt]
  rw [hb_eq]
  have hb : (BitVec.ofNat 26 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have happ : (BitVec.ofNat 26 n ++ 0#2).toNat = 4 * n := by
    simp [BitVec.toNat_append, hb]; omega
  change (BitVec.signExtend 64 (BitVec.ofNat 26 n ++ 0#2)).toNat = 4 * n
  rw [BitVec.signExtend, BitVec.toNat_ofInt]
  have hint : (BitVec.ofNat 26 n ++ 0#2).toInt = (4 * n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [happ]; omega
  rw [hint]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

#print axioms compileAExpr_correct

set_option maxHeartbeats 400000 in
/-- Semantic correctness of `compileBExprFalseBranch`:
- when `c.eval env = true`, falls through to `pre.length + len`;
- when `c.eval env = false`, jumps forward by `skipWords` from the `b.cond` instruction. -/
theorem compileBExpr_correct (c : BExpr) (skipWords : Nat) (env : Env)
    (base : UInt64) (pre post : List Instr) (s : State)
    (hskip_lt : skipWords < 2 ^ 18)
    (hbd_skip : base.toNat + 4 * (pre.length + (compileBExprFalseBranch c skipWords).length - 1 + skipWords) < 2 ^ 64)
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * pre.length))
    (henv : EnvMatches env s)
    (hslots : 16 * bexprSlots c ≤ s.sp.toNat)
    (hsp_hi : s.sp.toNat + 16 ≤ 2 ^ 64)
    (hdisj : base.toNat + 4 * (pre ++ compileBExprFalseBranch c skipWords ++ post).length ≤ s.sp.toNat - 16 * bexprSlots c)
    (hcode : CodeLoaded s.mem base (pre ++ compileBExprFalseBranch c skipWords ++ post)) :
    let len := (compileBExprFalseBranch c skipWords).length
    let s' := run len s
    s'.halted = false ∧
    s'.sp = s.sp ∧
    EnvMatches env s' ∧
    (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * bexprSlots c ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x) ∧
    (if c.eval env then
      s'.pc = base + UInt64.ofNat (4 * (pre.length + len))
     else
      s'.pc = base + UInt64.ofNat (4 * (pre.length + len - 1 + skipWords))) := by
  have hrun_tail : ∀ (a b : AExpr) (negCond : Cond)
      (hc_def : compileBExprFalseBranch c skipWords =
        compileAExpr a ++ compileAExpr b ++
        [.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, .addImm SP SP 32#12 0#1, .cmpReg X0 X1,
         .bCond negCond (BitVec.ofInt 19 skipWords)])
      (hslots_ab : bexprSlots c = max (aexprSlots a) (1 + aexprSlots b))
      (hcmp_spec : ∀ (va vb : UInt64) (st : State),
        st.getReg X0 = va → st.getReg X1 = vb →
        va = a.eval env → vb = b.eval env →
        evalCond negCond (exec (.cmpReg X0 X1) st) = !(c.eval env)),
      let len := (compileBExprFalseBranch c skipWords).length
      let s' := run len s
      s'.halted = false ∧ s'.sp = s.sp ∧ EnvMatches env s' ∧
      (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * bexprSlots c ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x) ∧
      (if c.eval env then
        s'.pc = base + UInt64.ofNat (4 * (pre.length + len))
       else
        s'.pc = base + UInt64.ofNat (4 * (pre.length + len - 1 + skipWords))) := by
    intro a b negCond hc_def hslots_ab hcmp_spec
    let tail : List Instr := [.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, .addImm SP SP 32#12 0#1, .cmpReg X0 X1,
      .bCond negCond (BitVec.ofInt 19 skipWords)]
    have htail_len : tail.length = 5 := rfl
    have hlen_eq : (compileBExprFalseBranch c skipWords).length = (compileAExpr a).length + (compileAExpr b).length + 5 := by
      rw [hc_def]; simp [List.length_append]; omega
    have hbd_skip_rw : base.toNat + 4 * (pre.length + ((compileAExpr a).length + (compileAExpr b).length + 5) - 1 + skipWords) < 2 ^ 64 := by
      rw [← hlen_eq]; exact hbd_skip
    have hassoc_a : pre ++ compileBExprFalseBranch c skipWords ++ post =
        pre ++ compileAExpr a ++ (compileAExpr b ++ tail ++ post) := by
      rw [hc_def]; simp [tail, List.append_assoc]
    rw [hassoc_a] at hdisj hcode
    rw [hslots_ab] at hslots hdisj
    obtain ⟨ha_h, ha_p, ha_sp, ha_v, ha_env, ha_m⟩ := compileAExpr_correct a env base pre
      (compileAExpr b ++ tail ++ post) s hhalted hpc henv (by omega) hsp_hi (by omega) hcode
    let s1 := run (compileAExpr a).length s
    have hsp1_nat : s1.sp.toNat = s.sp.toNat - 16 := by
      rw [ha_sp]; exact sp_sub16_toNat (by have := aexprSlots_pos a; omega)
    have hprog_bound : base.toNat + 4 * (pre ++ compileAExpr a ++ (compileAExpr b ++ tail ++ post)).length < 2 ^ 64 := by omega
    have hassoc_b : pre ++ compileAExpr a ++ (compileAExpr b ++ tail ++ post) =
        (pre ++ compileAExpr a) ++ compileAExpr b ++ (tail ++ post) := by simp [List.append_assoc]
    have hcode1 : CodeLoaded s1.mem base ((pre ++ compileAExpr a) ++ compileAExpr b ++ (tail ++ post)) := by
      rw [← hassoc_b]
      exact CodeLoaded_of_mem_eq hcode (by omega) (fun x hx => ha_m x (Or.inl (by omega)))
    obtain ⟨hb_h, hb_p, hb_sp, hb_v, hb_env, hb_m⟩ := compileAExpr_correct b env base
      (pre ++ compileAExpr a) (tail ++ post) s1 ha_h (by simpa [List.length_append] using ha_p)
      ha_env (by rw [hsp1_nat]; omega) (by omega) (by rw [← hassoc_b, hsp1_nat]; omega) hcode1
    let s2 := run (compileAExpr b).length s1
    have hb_pos := aexprSlots_pos b
    have hsp2_eq : s2.sp = s.sp - 32 := by rw [hb_sp, ha_sp]; exact sp_sub32_eq s.sp (by omega)
    have hsp16_nat := sp_sub16_toNat (sp := s.sp) (by omega)
    have hval_b : readU64 s2.mem (s.sp - 32) = b.eval env := by
      have h16 : s1.sp - 16 = s.sp - 32 := by rw [ha_sp]; exact sp_sub32_eq s.sp (by omega)
      rw [← h16]; exact hb_v
    have hval_a : readU64 s2.mem (s.sp - 16) = a.eval env := by
      rw [← ha_v]
      exact readU64_of_mem_eq (by omega) (fun x hx1 hx2 => hb_m x (Or.inr (by omega)))
    have hcode2 : CodeLoaded s2.mem base ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post)) := by
      have hc1' : CodeLoaded s1.mem base ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post)) := by
        simpa [List.append_assoc] using hcode1
      have hbd : base.toNat + 4 * ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post)).length ≤ 2 ^ 64 := by
        simp only [List.length_append] at hprog_bound ⊢; omega
      exact CodeLoaded_of_mem_eq hc1' hbd (fun x hx => hb_m x (Or.inl (by simp only [List.length_append] at hx hdisj hassoc_b ⊢; omega)))
    let idx := pre.length + (compileAExpr a).length + (compileAExpr b).length
    have hget : ∀ (j : Nat) (hj : j < 5),
        ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post))[idx + j]'(by
          simp [idx, tail, List.length_append] at hprog_bound ⊢; omega) = tail[j]'(by simp [tail]; omega) := by
      intro j hj
      rw [List.getElem_append_right (by simp [idx, List.length_append]; omega)]
      simp only [show idx + j - (pre ++ compileAExpr a ++ compileAExpr b).length = j by simp [idx, List.length_append]; omega]
      exact List.getElem_append_left (by simp [tail]; omega)
    have hidx_bd : base.toNat + 4 * (idx + 5) < 2 ^ 64 := by
      simp [idx, tail, List.length_append] at hprog_bound ⊢; omega
    have hplen5 : idx + 5 ≤ ((pre ++ compileAExpr a ++ compileAExpr b) ++ (tail ++ post)).length := by
      simp [idx, tail, List.length_append]; omega
    -- Step 5 tail instructions
    have hb_p' : s2.pc = base + UInt64.ofNat (4 * idx) := by
      simpa [idx, List.length_append, Nat.add_assoc] using hb_p
    have st0 : step s2 = exec (.ldr64 X1 SP 0#12) s2 :=
      step_get s2 _ base idx _ hb_h hb_p' (by omega)
        (by have h := hget 0 (by omega); simp only [Nat.add_zero] at h; exact h) hcode2
    let t1 := exec (.ldr64 X1 SP 0#12) s2
    have ht1p : t1.pc = base + UInt64.ofNat (4 * (idx + 1)) := by
      change s2.pc + 4 = _; rw [hb_p']; exact pc_step base idx (by omega)
    have ht1h : t1.halted = false := by rw [show t1.halted = s2.halted from halted_setReg ..]; exact hb_h
    have ht1m : t1.mem = s2.mem := mem_setReg ..
    have st1 : step t1 = exec (.ldr64 X0 SP 2#12) t1 :=
      step_get t1 _ base (idx + 1) _ ht1h ht1p (by omega) (hget 1 (by omega)) (by rw [ht1m]; exact hcode2)
    let t2 := exec (.ldr64 X0 SP 2#12) t1
    have ht2p : t2.pc = base + UInt64.ofNat (4 * (idx + 2)) := by
      change t1.pc + 4 = _; rw [ht1p]; exact pc_step base (idx + 1) (by omega)
    have ht2h : t2.halted = false := by rw [show t2.halted = t1.halted from halted_setReg ..]; exact ht1h
    have ht2m : t2.mem = s2.mem := by rw [show t2.mem = t1.mem from mem_setReg .., ht1m]
    have st2 : step t2 = exec (.addImm SP SP 32#12 0#1) t2 :=
      step_get t2 _ base (idx + 2) _ ht2h ht2p (by omega) (hget 2 (by omega)) (by rw [ht2m]; exact hcode2)
    let t3 := exec (.addImm SP SP 32#12 0#1) t2
    have ht3eq : t3 = { t2 with sp := t2.sp + 32, pc := t2.pc + 4 } := rfl
    have ht3p : t3.pc = base + UInt64.ofNat (4 * (idx + 3)) := by rw [ht3eq]; change t2.pc + 4 = _; rw [ht2p]; exact pc_step base (idx + 2) (by omega)
    have ht3h : t3.halted = false := by rw [ht3eq]; exact ht2h
    have ht3m : t3.mem = s2.mem := by rw [ht3eq]; exact ht2m
    have ht3sp : t3.sp = s.sp := by rw [ht3eq]; change s2.sp + 32 = _; rw [hsp2_eq]; exact sp_sub32_add32 s.sp (by omega)
    have st3 : step t3 = exec (.cmpReg X0 X1) t3 :=
      step_get t3 _ base (idx + 3) _ ht3h ht3p (by omega) (hget 3 (by omega)) (by rw [ht3m]; exact hcode2)
    let t4 := exec (.cmpReg X0 X1) t3
    have ht4p : t4.pc = base + UInt64.ofNat (4 * (idx + 4)) := by change t3.pc + 4 = _; rw [ht3p]; exact pc_step base (idx + 3) (by omega)
    have ht4h : t4.halted = false := ht3h
    have ht4m : t4.mem = s2.mem := ht3m
    have st4 : step t4 = exec (.bCond negCond (BitVec.ofInt 19 skipWords)) t4 :=
      step_get t4 _ base (idx + 4) _ ht4h ht4p (by omega) (hget 4 (by omega)) (by rw [ht4m]; exact hcode2)
    have hrun_all : run (compileBExprFalseBranch c skipWords).length s =
        exec (.bCond negCond (BitVec.ofInt 19 skipWords)) t4 := by
      rw [hlen_eq, run_add, run_add]
      change step (step (step (step (step s2)))) = _
      rw [st0, st1, st2, st3, st4]
    have ht3_x1 : t3.getReg X1 = b.eval env := by
      rw [ht3eq]; change t2.getReg X1 = _
      rw [show t2 = _ from ldr64_sp_eq X0 2#12 t1]; dsimp only
      rw [getReg_setPc, getReg_setReg_ne _ X0 X1 _ (by decide)]
      rw [show t1 = _ from ldr64_sp_eq X1 0#12 s2]; dsimp only
      rw [getReg_setPc, getReg_setReg_same _ X1 _ (by decide)]
      simp only [show UInt64.ofNat ((0#12).toNat * 8) = 0 from rfl, UInt64.add_zero, hsp2_eq, hval_b]
    have ht3_x0 : t3.getReg X0 = a.eval env := by
      rw [ht3eq]; change t2.getReg X0 = _
      rw [show t2 = _ from ldr64_sp_eq X0 2#12 t1]; dsimp only
      rw [getReg_setPc, getReg_setReg_same _ X0 _ (by decide)]
      rw [ht1m, show t1.sp = s2.sp from sp_setReg .., hsp2_eq,
          show UInt64.ofNat ((2#12).toNat * 8) = 16 from rfl, sp_sub32_add16 s.sp (by omega), hval_a]
    have ht3_env : EnvMatches env t3 := fun v => by
      rw [ht3eq]; change t2.getReg (varReg v) = _
      rw [show t2 = _ from ldr64_sp_eq X0 2#12 t1]; dsimp only
      rw [getReg_setPc, getReg_setReg_ne _ X0 _ _ (Ne.symm (varReg_ne_X0 v))]
      rw [show t1 = _ from ldr64_sp_eq X1 0#12 s2]; dsimp only
      rw [getReg_setPc, getReg_setReg_ne _ X1 _ _ (Ne.symm (varReg_ne_X1 v))]
      exact hb_env v
    have hmem_pres : ∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * max (aexprSlots a) (1 + aexprSlots b) ∨ s.sp.toNat ≤ x.toNat) → s2.mem x = s.mem x :=
      fun x hx => by rw [hb_m x (by rw [hsp1_nat]; omega), ha_m x (by omega)]
    have hcond_eq : evalCond negCond t4 = !(c.eval env) := hcmp_spec (a.eval env) (b.eval env) t3 ht3_x0 ht3_x1 rfl rfl
    have hbd_skip' : base.toNat + 4 * (idx + 4 + skipWords) < 2 ^ 64 := by
      rw [hlen_eq] at hbd_skip; simp [idx]; omega
    have hb_halted : (exec (Instr.bCond negCond (BitVec.ofInt 19 skipWords)) t4).halted = t4.halted := by
      unfold exec; by_cases h : evalCond negCond t4 = true <;> simp [h]
    have hb_sp : (exec (Instr.bCond negCond (BitVec.ofInt 19 skipWords)) t4).sp = t4.sp := by
      unfold exec; by_cases h : evalCond negCond t4 = true <;> simp [h]
    have hb_reg : ∀ r, (exec (Instr.bCond negCond (BitVec.ofInt 19 skipWords)) t4).getReg r = t4.getReg r := by
      intro r; unfold exec; by_cases h : evalCond negCond t4 = true <;> simp [h, getReg_setPc]
    have hb_mem : (exec (Instr.bCond negCond (BitVec.ofInt 19 skipWords)) t4).mem = t4.mem := by
      unfold exec; by_cases h : evalCond negCond t4 = true <;> simp [h]
    dsimp only
    rw [hrun_all]
    have ht4_reg : ∀ r, t4.getReg r = t3.getReg r := fun _ => rfl
    refine ⟨hb_halted.trans ht4h,
            hb_sp.trans ht3sp,
            fun v => (hb_reg (varReg v)).trans ((ht4_reg (varReg v)).trans (ht3_env v)),
            fun x hx => by rw [hb_mem]; exact hmem_pres x (by rw [hslots_ab] at hx; exact hx),
            ?_⟩
    by_cases hc : c.eval env = true
    · simp only [hc, ↓reduceIte, exec, hcond_eq, Bool.not_true, Bool.false_eq_true, ht4p]
      rw [pc_step base (idx + 4) (by omega), hlen_eq]
      congr 2; simp [idx]; omega
    · have hcf : c.eval env = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, exec, hcond_eq, Bool.not_false, ht4p]
      have hsign : (UInt64.ofBitVec ((BitVec.ofInt 19 (skipWords : Int) ++ 0#2).signExtend 64)).toNat = 4 * skipWords :=
        signExtend_pos_19 skipWords hskip_lt
      apply UInt64.toNat_inj.mp
      rw [u64_add_toNat (h := by
        rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat', hsign]; omega)]
      rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat', hsign]
      rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']
      rw [hlen_eq]; simp [idx]; omega
  cases c with
  | lt a b =>
    exact hrun_tail a b Cond.CS rfl rfl
      (fun va vb st h0 h1 hva hvb => by
        change decide (st.getReg X0 ≥ st.getReg X1) = !(decide (a.eval env < b.eval env))
        rw [h0, h1, hva, hvb]
        by_cases hlt : a.eval env < b.eval env
        · simp [hlt, show ¬(b.eval env ≤ a.eval env) from fun h => Nat.not_lt_of_ge (UInt64.le_iff_toNat_le.mp h) (UInt64.lt_iff_toNat_lt.mp hlt)]
        · simp [hlt, UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt (by simpa [UInt64.lt_iff_toNat_lt] using hlt))])
  | eq a b =>
    exact hrun_tail a b Cond.NE rfl rfl
      (fun va vb st h0 h1 hva hvb => by
        change (!(st.getReg X0 - st.getReg X1 == 0)) = (!(a.eval env == b.eval env))
        rw [h0, h1, hva, hvb]
        by_cases he : a.eval env = b.eval env
        · simp [he]
        · have hne : a.eval env - b.eval env ≠ 0 := fun hz => he (by
            have := congrArg (· + b.eval env) hz; simpa using this)
          rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr he])
  | ne a b =>
    exact hrun_tail a b Cond.EQ rfl rfl
      (fun va vb st h0 h1 hva hvb => by
        change (st.getReg X0 - st.getReg X1 == 0) = (!(a.eval env != b.eval env))
        rw [h0, h1, hva, hvb]
        by_cases he : a.eval env = b.eval env
        · simp [he]
        · have hne : a.eval env - b.eval env ≠ 0 := fun hz => he (by
            have := congrArg (· + b.eval env) hz; simpa using this)
          rw [beq_eq_false_iff_ne.mpr hne]
          simp [bne, beq_eq_false_iff_ne.mpr he])

#print axioms compileBExpr_correct

/-- End-to-end semantic soundness for straight-line + `if`/`else` `Imp` statements
over encoded 32-bit AArch64 machine code executed by `Arm64.run`. -/
theorem compileStmt_correct (stmt : Stmt) (fuel : Nat) (env env' : Env)
    (base : UInt64) (pre post : List Instr) (s : State)
    (hstruct : isStructured stmt = true)
    (heval : Stmt.eval fuel env stmt = some env')
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * pre.length))
    (henv : EnvMatches env s)
    (hslots : 16 * stmtSlots stmt ≤ s.sp.toNat)
    (hsp_hi : s.sp.toNat + 16 ≤ 2 ^ 64)
    (hjump_lt : (compileStmt stmt).length + 2 < 2 ^ 18)
    (hdisj : base.toNat + 4 * (pre ++ compileStmt stmt ++ post).length ≤ s.sp.toNat - 16 * stmtSlots stmt)
    (hcode : CodeLoaded s.mem base (pre ++ compileStmt stmt ++ post)) :
    ∃ steps : Nat,
      let s' := run steps s
      s'.halted = false ∧
      s'.pc = base + UInt64.ofNat (4 * (pre.length + (compileStmt stmt).length)) ∧
      s'.sp = s.sp ∧
      EnvMatches env' s' ∧
      (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * stmtSlots stmt ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x) := by
  induction stmt generalizing fuel env env' pre post s with
  | loop _ _ => simp [isStructured] at hstruct
  | skip =>
    have heq : env' = env := by simp [Stmt.eval] at heval; exact heval.symm
    subst heq
    exact ⟨0, hhalted, hpc, rfl, henv, fun _ _ => rfl⟩
  | assign x e =>
    have heq : env' = env.set x (e.eval env) := by simp [Stmt.eval] at heval; exact heval.symm
    subst heq
    let tail : List Instr := [.ldr64 (varReg x) SP 0#12, .addImm SP SP 16#12 0#1]
    have hassoc : pre ++ compileStmt (.assign x e) ++ post = pre ++ compileAExpr e ++ (tail ++ post) := by
      simp [compileStmt, tail, List.append_assoc]
    rw [hassoc] at hdisj hcode
    simp only [stmtSlots] at hslots hdisj
    have hlen_stmt : (compileStmt (.assign x e)).length = (compileAExpr e).length + 2 := by
      simp [compileStmt, List.length_append]
    obtain ⟨ha_h, ha_p, ha_sp, ha_v, ha_env, ha_m⟩ := compileAExpr_correct e env base pre (tail ++ post) s
      hhalted hpc henv hslots hsp_hi hdisj hcode
    let s1 := run (compileAExpr e).length s
    let idx := pre.length + (compileAExpr e).length
    have hprog_bd : base.toNat + 4 * (pre ++ compileAExpr e ++ (tail ++ post)).length < 2 ^ 64 := by omega
    have hcode1 : CodeLoaded s1.mem base (pre ++ compileAExpr e ++ (tail ++ post)) :=
      CodeLoaded_of_mem_eq hcode (by omega) (fun a ha => ha_m a (Or.inl (by omega)))
    have hg0 : (pre ++ compileAExpr e ++ (tail ++ post))[idx]'(by simp [idx, tail, List.length_append]) =
        .ldr64 (varReg x) SP 0#12 := by
      rw [List.getElem_append_right (by simp [idx, List.length_append])]
      simp [idx, tail, List.length_append]
    have hg1 : (pre ++ compileAExpr e ++ (tail ++ post))[idx + 1]'(by simp [idx, tail, List.length_append]; omega) =
        .addImm SP SP 16#12 0#1 := by
      rw [List.getElem_append_right (by simp [idx, List.length_append])]
      simp [idx, tail, List.length_append]
    have st0 : step s1 = exec (.ldr64 (varReg x) SP 0#12) s1 :=
      step_get s1 _ base idx _ ha_h (by simpa [idx] using ha_p) (by simp [idx, tail, List.length_append]) hg0 hcode1
    let t1 := exec (.ldr64 (varReg x) SP 0#12) s1
    have ht1p : t1.pc = base + UInt64.ofNat (4 * (idx + 1)) := by
      change s1.pc + 4 = _; rw [show s1.pc = base + UInt64.ofNat (4 * idx) from by simpa [idx] using ha_p]
      exact pc_step base idx (by simp [tail, List.length_append] at hprog_bd; omega)
    have ht1h : t1.halted = false := by rw [show t1.halted = s1.halted from halted_setReg ..]; exact ha_h
    have ht1m : t1.mem = s1.mem := mem_setReg ..
    have st1 : step t1 = exec (.addImm SP SP 16#12 0#1) t1 :=
      step_get t1 _ base (idx + 1) _ ht1h ht1p (by simp [idx, tail, List.length_append]; omega) hg1 (by rw [ht1m]; exact hcode1)
    have hrun2 : run 2 s1 = exec (.addImm SP SP 16#12 0#1) t1 := by change step (step s1) = _; rw [st0, st1]
    refine ⟨(compileAExpr e).length + 2, ?_⟩
    rw [run_add]
    change let s' := run 2 s1; _
    rw [hrun2, sp_add16_eq_add_imm]
    refine ⟨ht1h,
            by change t1.pc + 4 = _; rw [ht1p, hlen_stmt]
               rw [pc_step base (idx + 1) (by simp [tail, List.length_append] at hprog_bd; omega)]
               simp [idx, Nat.add_assoc],
            by change t1.sp + 16 = _; rw [show t1.sp = s1.sp from sp_setReg .., ha_sp]
               exact sp_sub16_add16 s.sp (by have := aexprSlots_pos e; omega),
            fun y => by
              change t1.getReg (varReg y) = env.set x (e.eval env) y
              rw [show t1 = _ from ldr64_sp_eq (varReg x) 0#12 s1]; dsimp only
              rw [getReg_setPc]
              by_cases hyx : y = x
              · subst hyx
                rw [getReg_setReg_same _ _ _ (varReg_lt_31 y), ha_sp,
                    show UInt64.ofNat ((0#12).toNat * 8) = 0 from rfl, UInt64.add_zero, ha_v]
                simp [Env.set]
              · have hne : varReg x ≠ varReg y := fun h => hyx (varReg_inj y x h.symm)
                rw [getReg_setReg_ne _ _ _ _ hne, ha_env y]
                simp [Env.set, hyx],
            fun a ha => by rw [ht1m, ha_m a ha]⟩
  | seq s1 s2 ih1 ih2 =>
    have hs1 : isStructured s1 = true := by simp [isStructured] at hstruct; exact hstruct.1
    have hs2 : isStructured s2 = true := by simp [isStructured] at hstruct; exact hstruct.2
    simp only [Stmt.eval] at heval
    cases h1 : Stmt.eval fuel env s1 with
    | none => simp [h1] at heval
    | some env1 =>
      simp only [h1] at heval
      have hassoc1 : pre ++ compileStmt (.seq s1 s2) ++ post = pre ++ compileStmt s1 ++ (compileStmt s2 ++ post) := by
        simp [compileStmt, List.append_assoc]
      have hcode1 : CodeLoaded s.mem base (pre ++ compileStmt s1 ++ (compileStmt s2 ++ post)) := by
        rw [← hassoc1]; exact hcode
      have hdisj1 : base.toNat + 4 * (pre ++ compileStmt s1 ++ (compileStmt s2 ++ post)).length ≤ s.sp.toNat - 16 * stmtSlots s1 := by
        rw [← hassoc1]; simp only [stmtSlots] at hdisj; omega
      obtain ⟨k1, h1h, h1p, h1sp, h1env, h1m⟩ := ih1 fuel env env1 pre (compileStmt s2 ++ post) s
        hs1 h1 hhalted hpc henv (by simp only [stmtSlots] at hslots; omega) hsp_hi
        (by simp [compileStmt, List.length_append] at hjump_lt; omega) hdisj1 hcode1
      let st1 := run k1 s
      have hprog_bd : base.toNat + 4 * (pre ++ compileStmt (.seq s1 s2) ++ post).length < 2 ^ 64 := by omega
      have hassoc2 : pre ++ compileStmt (.seq s1 s2) ++ post = (pre ++ compileStmt s1) ++ compileStmt s2 ++ post := by
        simp [compileStmt, List.append_assoc]
      have hcode2 : CodeLoaded st1.mem base ((pre ++ compileStmt s1) ++ compileStmt s2 ++ post) := by
        rw [← hassoc2]
        exact CodeLoaded_of_mem_eq hcode (by omega) (fun a ha => h1m a (Or.inl (by simp only [stmtSlots] at hdisj; omega)))
      have hdisj2 : base.toNat + 4 * ((pre ++ compileStmt s1) ++ compileStmt s2 ++ post).length ≤ st1.sp.toNat - 16 * stmtSlots s2 := by
        rw [← hassoc2, h1sp]; simp only [stmtSlots] at hdisj; omega
      obtain ⟨k2, h2h, h2p, h2sp, h2env, h2m⟩ := ih2 fuel env1 env' (pre ++ compileStmt s1) post st1
        hs2 heval h1h (by simpa [List.length_append] using h1p) h1env (by rw [h1sp]; simp only [stmtSlots] at hslots; omega)
        (by rw [h1sp]; exact hsp_hi) (by simp [compileStmt, List.length_append] at hjump_lt; omega) hdisj2 hcode2
      refine ⟨k1 + k2, ?_⟩
      rw [run_add]
      exact ⟨h2h, by simpa [compileStmt, List.length_append, Nat.add_assoc] using h2p,
             by rw [h2sp, h1sp], h2env,
             fun a ha => by rw [h2m a (by rw [h1sp]; simp only [stmtSlots] at ha; omega), h1m a (by simp only [stmtSlots] at ha; omega)]⟩
  | ite c t e iht ihe =>
    have ht_s : isStructured t = true := by simp [isStructured] at hstruct; exact hstruct.1
    have he_s : isStructured e = true := by simp [isStructured] at hstruct; exact hstruct.2
    let skipThen : Nat := (compileStmt t).length + 2
    let skipElse : Nat := (compileStmt e).length + 1
    let cCode := compileBExprFalseBranch c skipThen
    let tCode := compileStmt t
    let eCode := compileStmt e
    have hite_def : compileStmt (.ite c t e) = cCode ++ tCode ++ [Instr.b (BitVec.ofInt 26 skipElse)] ++ eCode := rfl
    have hlen_ite : (compileStmt (.ite c t e)).length = cCode.length + tCode.length + 1 + eCode.length := by
      rw [hite_def]; simp [List.length_append]; omega
    have hprog_bd : base.toNat + 4 * (pre ++ compileStmt (.ite c t e) ++ post).length < 2 ^ 64 := by omega
    have hcode_c : CodeLoaded s.mem base (pre ++ cCode ++ (tCode ++ [Instr.b (BitVec.ofInt 26 skipElse)] ++ eCode ++ post)) := by
      simpa [hite_def, List.append_assoc] using hcode
    have hdisj_c : base.toNat + 4 * (pre ++ cCode ++ (tCode ++ [Instr.b (BitVec.ofInt 26 skipElse)] ++ eCode ++ post)).length ≤
        s.sp.toNat - 16 * bexprSlots c := by
      have : (pre ++ cCode ++ (tCode ++ [Instr.b (BitVec.ofInt 26 skipElse)] ++ eCode ++ post)).length =
          (pre ++ compileStmt (.ite c t e) ++ post).length := by simp [hite_def, List.length_append]
      rw [this]; simp only [stmtSlots] at hdisj; omega
    have hlen_cpos : 1 ≤ cCode.length := by
      cases c <;> simp [cCode, compileBExprFalseBranch, List.length_append] <;> omega
    have hbd_skip : base.toNat + 4 * (pre.length + cCode.length - 1 + skipThen) < 2 ^ 64 := by
      simp only [List.length_append, hlen_ite] at hprog_bd
      change base.toNat + 4 * (pre.length + (cCode.length + tCode.length + 1 + eCode.length) + post.length) < 2 ^ 64 at hprog_bd
      have hst : skipThen = tCode.length + 2 := rfl
      omega
    obtain ⟨hc_h, hc_sp, hc_env, hc_m, hc_pc⟩ := compileBExpr_correct c skipThen env base pre
      (tCode ++ [Instr.b (BitVec.ofInt 26 skipElse)] ++ eCode ++ post) s
      (by have hst : skipThen = tCode.length + 2 := rfl; omega) hbd_skip hhalted hpc henv
      (by simp only [stmtSlots] at hslots; omega) hsp_hi hdisj_c hcode_c
    let s1 := run cCode.length s
    have hcode1 : CodeLoaded s1.mem base (pre ++ compileStmt (.ite c t e) ++ post) :=
      CodeLoaded_of_mem_eq hcode (by omega) (fun a ha => hc_m a (Or.inl (by simp only [stmtSlots] at hdisj; omega)))
    by_cases hct : c.eval env = true
    · -- Then branch taken
      simp only [Stmt.eval, hct, ↓reduceIte] at heval
      simp only [hct, ↓reduceIte] at hc_pc
      have hcode_t : CodeLoaded s1.mem base ((pre ++ cCode) ++ tCode ++ ([Instr.b (BitVec.ofInt 26 skipElse)] ++ eCode ++ post)) := by
        simpa [hite_def, List.append_assoc] using hcode1
      have hdisj_t : base.toNat + 4 * ((pre ++ cCode) ++ tCode ++ ([Instr.b (BitVec.ofInt 26 skipElse)] ++ eCode ++ post)).length ≤
          s1.sp.toNat - 16 * stmtSlots t := by
        have : ((pre ++ cCode) ++ tCode ++ ([Instr.b (BitVec.ofInt 26 skipElse)] ++ eCode ++ post)).length =
            (pre ++ compileStmt (.ite c t e) ++ post).length := by simp [hite_def, List.length_append]
        rw [this, hc_sp]; simp only [stmtSlots] at hdisj; omega
      obtain ⟨kt, ht_h, ht_p, ht_sp, ht_env, ht_m⟩ := iht fuel env env' (pre ++ cCode)
        ([Instr.b (BitVec.ofInt 26 skipElse)] ++ eCode ++ post) s1 ht_s heval hc_h
        (by simpa [List.length_append] using hc_pc) hc_env
        (by rw [hc_sp]; simp only [stmtSlots] at hslots; omega) (by rw [hc_sp]; exact hsp_hi)
        (by change tCode.length + 2 < 2 ^ 18; omega) hdisj_t hcode_t
      let s2 := run kt s1
      have hcode2 : CodeLoaded s2.mem base (pre ++ compileStmt (.ite c t e) ++ post) :=
        CodeLoaded_of_mem_eq hcode1 (by omega) (fun a ha => ht_m a (Or.inl (by rw [hc_sp]; simp only [stmtSlots] at hdisj; omega)))
      let jmpIdx := pre.length + cCode.length + tCode.length
      have hgj : (pre ++ compileStmt (.ite c t e) ++ post)[jmpIdx]'(by simp [jmpIdx, List.length_append, hlen_ite]; omega) =
          Instr.b (BitVec.ofInt 26 skipElse) := by
        have hlist : pre ++ compileStmt (.ite c t e) ++ post = (pre ++ cCode ++ tCode) ++ ([Instr.b (BitVec.ofInt 26 skipElse)] ++ (eCode ++ post)) := by
          simp [hite_def, List.append_assoc]
        have hidx_eq : jmpIdx = (pre ++ cCode ++ tCode).length := by simp [jmpIdx, List.length_append, Nat.add_assoc]
        rw [List.getElem_of_eq hlist]
        rw [List.getElem_append_right (by omega)]
        simp [jmpIdx, Nat.add_assoc]
      have st_j : step s2 = exec (Instr.b (BitVec.ofInt 26 skipElse)) s2 :=
        step_get s2 _ base jmpIdx _ ht_h (by simpa [jmpIdx, List.length_append, Nat.add_assoc] using ht_p)
          (by simp [jmpIdx, List.length_append, hlen_ite]; omega) hgj hcode2
      have hsign_b : (UInt64.ofBitVec ((BitVec.ofInt 26 (skipElse : Int) ++ 0#2).signExtend 64)).toNat = 4 * skipElse :=
        signExtend_pos_26 skipElse (by simp only [skipElse]; change eCode.length + 1 < 2 ^ 25; omega)
      refine ⟨cCode.length + kt + 1, ?_⟩
      have hstep_run : run (cCode.length + kt + 1) s = step s2 := by
        rw [run_add, run_add]; rfl
      change let s' := run (cCode.length + kt + 1) s; _
      rw [hstep_run, st_j]
      refine ⟨ht_h, ?_, ht_sp.trans hc_sp, ht_env,
              fun a ha => (ht_m a (by rw [hc_sp]; simp only [stmtSlots] at ha; omega)).trans
                (hc_m a (by simp only [stmtSlots] at ha; omega))⟩
      change s2.pc + UInt64.ofBitVec ((BitVec.ofInt 26 (skipElse : Int) ++ 0#2).signExtend 64) = _
      rw [show s2.pc = base + UInt64.ofNat (4 * jmpIdx) from by simpa [jmpIdx, List.length_append, Nat.add_assoc] using ht_p]
      apply UInt64.toNat_inj.mp
      have hjp_bd : base.toNat + 4 * (jmpIdx + skipElse) < 2 ^ 64 := by
        simp only [List.length_append, hlen_ite] at hprog_bd
        change base.toNat + 4 * (pre.length + (cCode.length + tCode.length + 1 + eCode.length) + post.length) < 2 ^ 64 at hprog_bd
        have hs1' : jmpIdx = pre.length + cCode.length + tCode.length := rfl
        have hs2' : skipElse = eCode.length + 1 := rfl
        omega
      have hj_bd : 4 * jmpIdx < 2 ^ 64 := by omega
      have hbj_bd : base.toNat + 4 * jmpIdx < 2 ^ 64 := by omega
      have htot_bd : 4 * (pre.length + (compileStmt (.ite c t e)).length) < 2 ^ 64 := by
        simp only [List.length_append, hlen_ite] at hprog_bd; omega
      rw [u64_add_toNat (h := by
        rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj_bd]; exact hbj_bd),
            UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj_bd, hsign_b]
        omega)]
      rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj_bd]; exact hbj_bd),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt hj_bd, hsign_b]
      rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt htot_bd]; simp only [List.length_append, hlen_ite] at hprog_bd; omega),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt htot_bd]
      rw [hlen_ite]
      have hs1' : jmpIdx = pre.length + cCode.length + tCode.length := rfl
      have hs2' : skipElse = eCode.length + 1 := rfl
      omega
    · -- Else branch taken
      have hcf : c.eval env = false := Bool.eq_false_iff.mpr hct
      simp only [Stmt.eval, hcf, Bool.false_eq_true, ↓reduceIte] at heval
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hc_pc
      have hc_pc' : s1.pc = base + UInt64.ofNat (4 * (pre ++ cCode ++ tCode ++ [Instr.b (BitVec.ofInt 26 skipElse)]).length) := by
        change s1.pc = base + UInt64.ofNat (4 * (pre.length + cCode.length - 1 + skipThen)) at hc_pc
        rw [hc_pc]; congr 2
        simp only [List.length_append, List.length_singleton]
        have hst : skipThen = tCode.length + 2 := rfl
        omega
      have hcode_e : CodeLoaded s1.mem base ((pre ++ cCode ++ tCode ++ [Instr.b (BitVec.ofInt 26 skipElse)]) ++ eCode ++ post) := by
        simpa [hite_def, List.append_assoc] using hcode1
      have hdisj_e : base.toNat + 4 * ((pre ++ cCode ++ tCode ++ [Instr.b (BitVec.ofInt 26 skipElse)]) ++ eCode ++ post).length ≤
          s1.sp.toNat - 16 * stmtSlots e := by
        have : ((pre ++ cCode ++ tCode ++ [Instr.b (BitVec.ofInt 26 skipElse)]) ++ eCode ++ post).length =
            (pre ++ compileStmt (.ite c t e) ++ post).length := by simp [hite_def, List.length_append]
        rw [this, hc_sp]; simp only [stmtSlots] at hdisj; omega
      obtain ⟨ke, he_h, he_p, he_sp, he_env, he_m⟩ := ihe fuel env env'
        (pre ++ cCode ++ tCode ++ [Instr.b (BitVec.ofInt 26 skipElse)]) post s1 he_s heval hc_h hc_pc' hc_env
        (by rw [hc_sp]; simp only [stmtSlots] at hslots; omega) (by rw [hc_sp]; exact hsp_hi)
        (by change eCode.length + 2 < 2 ^ 18; omega) hdisj_e hcode_e
      refine ⟨cCode.length + ke, ?_⟩
      rw [run_add]
      exact ⟨he_h, by rw [he_p, hlen_ite]; congr 2; simp only [List.length_append, List.length_singleton]; have hec : (compileStmt e).length = eCode.length := rfl; rw [hec]; omega,
             by rw [he_sp, hc_sp], he_env,
             fun a ha => by rw [he_m a (by rw [hc_sp]; simp only [stmtSlots] at ha; omega), hc_m a (by simp only [stmtSlots] at ha; omega)]⟩

private theorem codeLoaded_initial (mem0 : UInt64 → UInt8) (base : UInt64) (prog : List Instr)
    (h : base.toNat + 4 * prog.length ≤ 2 ^ 64) :
    CodeLoaded (loadBytes mem0 base (encodeInstrs prog)) base prog :=
  fun k hk => readU32_loadBytes_encodeInstrs mem0 base prog k hk h

set_option maxHeartbeats 400000 in
/-- End-to-end semantic correctness of `compileProg` for any straight-line + `if`/`else` program. -/
theorem compileProg_correct (stmt : Stmt) (retVar : Var) (fuel : Nat) (res : UInt64)
    (base : UInt64 := 0x1000) (initSP : UInt64 := 0x7fff0000)
    (hstruct : isStructured stmt = true)
    (heval : evalProg stmt retVar fuel = some res)
    (hslots : 16 * stmtSlots stmt ≤ initSP.toNat)
    (hsp_hi : initSP.toNat + 16 ≤ 2 ^ 64)
    (hjump_lt : (compileStmt stmt).length + 2 < 2 ^ 18)
    (hdisj : base.toNat + 4 * (compileProg stmt retVar).length ≤ initSP.toNat - 16 * stmtSlots stmt) :
    let prog := compileProg stmt retVar
    let s0 : State := { regs := fun _ => 0, sp := initSP, pc := base, mem := loadBytes (fun _ => 0) base (encodeInstrs prog) }
    ∃ steps : Nat, (run steps s0).getReg X0 = res := by
  unfold evalProg at heval
  cases hst : Stmt.eval fuel emptyEnv stmt with
  | none => simp [hst] at heval
  | some env' =>
    simp only [hst, Option.map_some, Option.some.injEq] at heval
    let init8 : List Instr :=
      [ .movz (varReg 0) 0#16 0#2, .movz (varReg 1) 0#16 0#2,
        .movz (varReg 2) 0#16 0#2, .movz (varReg 3) 0#16 0#2,
        .movz (varReg 4) 0#16 0#2, .movz (varReg 5) 0#16 0#2,
        .movz (varReg 6) 0#16 0#2, .movz (varReg 7) 0#16 0#2 ]
    let epil2 : List Instr := [.orrReg X0 XZR (varReg retVar), .ret X30]
    have hprog_eq : compileProg stmt retVar = init8 ++ compileStmt stmt ++ epil2 := by
      simp [compileProg, init8, epil2]
    have hprog_bd : base.toNat + 4 * (compileProg stmt retVar).length < 2 ^ 64 := by
      omega
    have hprog_le : base.toNat + 4 * (compileProg stmt retVar).length ≤ 2 ^ 64 := Nat.le_of_lt hprog_bd
    have hcode : CodeLoaded (loadBytes (fun _ => 0) base (encodeInstrs (compileProg stmt retVar))) base (compileProg stmt retVar) :=
      codeLoaded_initial (fun _ => 0) base (compileProg stmt retVar) hprog_le
    have hinit_zero : ∀ (mem0 : UInt64 → UInt8) (k : Nat), k ≤ 8 →
        CodeLoaded mem0 base (compileProg stmt retVar) →
        let st := run k { regs := fun _ => 0, sp := initSP, pc := base, mem := mem0 }
        st.halted = false ∧ st.mem = mem0 ∧ st.sp = initSP ∧
        st.pc = base + UInt64.ofNat (4 * k) ∧
        (∀ v : Var, st.getReg (varReg v) = 0) := by
      intro mem0 k hk hcd0
      induction k with
      | zero => exact ⟨rfl, rfl, rfl, by change base = _; simp, fun v => by change (if (varReg v).toNat < 31 then (0 : UInt64) else 0) = 0; split <;> rfl⟩
      | succ k ih =>
        obtain ⟨kh, km, ksp, kp, kr⟩ := ih (by omega)
        have hlt_k : k < 8 := by omega
        have hlen_p : k < (compileProg stmt retVar).length := by rw [hprog_eq]; simp [init8]; omega
        have hgk : (compileProg stmt retVar)[k]'hlen_p = .movz (varReg ⟨k, hlt_k⟩) 0#16 0#2 := by
          have : (compileProg stmt retVar)[k]'hlen_p = init8[k]'(by simp [init8]; omega) := by
            rw [List.getElem_of_eq hprog_eq, List.getElem_append_left (by simp [init8]; omega), List.getElem_append_left (by simp [init8]; omega)]
          rw [this]
          match k, hlt_k with
          | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        have hstep_k : step (run k { regs := fun _ => 0, sp := initSP, pc := base, mem := mem0 }) =
            exec (.movz (varReg ⟨k, hlt_k⟩) 0#16 0#2) (run k { regs := fun _ => 0, sp := initSP, pc := base, mem := mem0 }) :=
          step_get _ (compileProg stmt retVar) base k _ kh kp hlen_p hgk (by rw [km]; exact hcd0)
        have hrun_sk : run (k + 1) { regs := fun _ => 0, sp := initSP, pc := base, mem := mem0 } =
            step (run k { regs := fun _ => 0, sp := initSP, pc := base, mem := mem0 }) := by
          rw [run_add]; rfl
        refine ⟨by rw [hrun_sk, hstep_k]; exact halted_setReg .. |>.trans kh,
                by rw [hrun_sk, hstep_k]; exact mem_setReg .. |>.trans km,
                by rw [hrun_sk, hstep_k]; exact sp_setReg .. |>.trans ksp,
                by rw [hrun_sk, hstep_k]; change (run k _).pc + 4 = _; rw [kp]; exact pc_step base k (by rw [hprog_eq] at hprog_bd; simp [init8] at hprog_bd; omega),
                fun v => by
                  rw [hrun_sk, hstep_k]; dsimp only [exec]; rw [getReg_setPc]
                  by_cases hv : v = ⟨k, hlt_k⟩
                  · subst hv; rw [getReg_setReg_same _ _ _ (varReg_lt_31 _)]; rfl
                  · have hne : varReg ⟨k, hlt_k⟩ ≠ varReg v := fun h => hv (varReg_inj v _ h.symm)
                    rw [getReg_setReg_ne _ _ _ _ hne, kr v]⟩
    dsimp only
    obtain ⟨h8h, h8m, h8sp, h8p, h8r⟩ := hinit_zero (loadBytes (fun _ => 0) base (encodeInstrs (compileProg stmt retVar))) 8 (by omega) hcode
    let s8 := run 8 { regs := fun _ => 0, sp := initSP, pc := base, mem := loadBytes (fun _ => 0) base (encodeInstrs (compileProg stmt retVar)) }
    obtain ⟨ks, hsh, hsp_pc, hsp_sp, hsp_env, hsp_m⟩ := compileStmt_correct stmt fuel emptyEnv env'
      base init8 epil2 s8 hstruct hst h8h (by simpa [init8] using h8p) (fun v => h8r v)
      (by rw [h8sp]; exact hslots) (by rw [h8sp]; exact hsp_hi) hjump_lt
      (by rw [h8sp, ← hprog_eq]; exact hdisj) (by rw [h8m, ← hprog_eq]; exact hcode)
    let s9 := run ks s8
    have hcode9 : CodeLoaded s9.mem base (compileProg stmt retVar) := by
      have : CodeLoaded s8.mem base (compileProg stmt retVar) := by rw [h8m]; exact hcode
      exact CodeLoaded_of_mem_eq this (by omega) (fun a ha => hsp_m a (Or.inl (by rw [h8sp]; omega)))
    let retIdx := 8 + (compileStmt stmt).length
    have hgr : (compileProg stmt retVar)[retIdx]'(by rw [hprog_eq]; simp [retIdx, init8, epil2, List.length_append]; omega) =
        .orrReg X0 XZR (varReg retVar) := by
      rw [List.getElem_of_eq hprog_eq, List.getElem_append_right (by simp [retIdx, init8]; omega)]
      have heq0 : ∀ (l : List Instr) (i : Nat) (hi : i < l.length) (h0 : 0 < l.length), i = 0 → l[i]'hi = l[0]'h0 := by
        intro l i hi h0 h; subst h; rfl
      rw [heq0 epil2 _ _ (by simp [epil2]) (by simp [retIdx, init8]; omega)]
      rfl
    have st_ret : step s9 = exec (.orrReg X0 XZR (varReg retVar)) s9 :=
      step_get s9 (compileProg stmt retVar) base retIdx _ hsh (by simpa [retIdx, init8] using hsp_pc)
        (by rw [hprog_eq]; simp [retIdx, init8, epil2, List.length_append]; omega) hgr hcode9
    refine ⟨8 + ks + 1, ?_⟩
    rw [run_add, run_add]
    change (step s9).getReg X0 = res
    rw [st_ret]; dsimp only [exec]
    rw [getReg_setPc, getReg_setReg_same _ X0 _ (by decide), show s9.getReg XZR = 0 from rfl, hsp_env retVar, heval]
    apply UInt64.eq_of_toBitVec_eq; simp

/-- Instantiation: verified `maxProg 17 42` returns `42` on encoded AArch64 machine code. -/
theorem maxProg_17_42_exec_correct :
    ∃ steps : Nat,
      (run steps { regs := fun _ => 0, sp := 0x7fff0000, pc := 0x1000,
                   mem := loadBytes (fun _ => 0) 0x1000 (encodeInstrs (compileProg (maxProg 17 42) 2)) }).getReg X0 = 42 :=
  compileProg_correct (maxProg 17 42) 2 100 42 0x1000 0x7fff0000 rfl maxProg_eval
    (by decide) (by decide) (by decide) (by decide)

#print axioms compileStmt_correct
#print axioms compileProg_correct
#print axioms maxProg_17_42_exec_correct

end Arm64.ImpCorrect
