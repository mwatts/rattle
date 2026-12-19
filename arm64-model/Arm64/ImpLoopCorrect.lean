-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.ImpCorrect

namespace Arm64.ImpLoopCorrect

open Arm64
open Arm64.Demo
open Arm64.Imp
open Arm64.ImpCorrect

private theorem u64_add_toNat (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem pc_step (base : UInt64) (k : Nat) (h : base.toNat + 4 * (k + 1) < 2 ^ 64) :
    (base + UInt64.ofNat (4 * k)) + 4 = base + UInt64.ofNat (4 * (k + 1)) := by
  have hk : (base + UInt64.ofNat (4 * k)).toNat = base.toNat + 4 * k := by
    rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']; omega
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat (h := by rw [hk]; change base.toNat + 4 * k + 4 < 2 ^ 64; omega),
      hk, u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']
  change base.toNat + 4 * k + 4 = base.toNat + 4 * (k + 1) % 2 ^ 64; omega

private theorem codeLoaded_of_mem_eq {m1 m2 : UInt64 → UInt8} {base : UInt64} {prog : List Instr}
    (hc : CodeLoaded m1 base prog)
    (hbd : base.toNat + 4 * prog.length ≤ 2 ^ 64)
    (hm : ∀ a : UInt64, a.toNat < base.toNat + 4 * prog.length → m2 a = m1 a) :
    CodeLoaded m2 base prog := by
  intro k hk
  have h1 := hc k hk
  have hk_nat : (base + UInt64.ofNat (4 * k)).toNat = base.toNat + 4 * k := by
    rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']; omega
  have hb : ∀ i : Nat, i < 4 → m2 (base + UInt64.ofNat (4 * k) + UInt64.ofNat i) =
      m1 (base + UInt64.ofNat (4 * k) + UInt64.ofNat i) := by
    intro i hi
    apply hm
    rw [u64_add_toNat (h := by rw [hk_nat, UInt64.toNat_ofNat']; omega), hk_nat, UInt64.toNat_ofNat']
    omega
  unfold readU32 at h1 ⊢
  have h0 : m2 (base + UInt64.ofNat (4 * k)) = m1 (base + UInt64.ofNat (4 * k)) := by simpa using hb 0 (by omega)
  have h1' : m2 (base + UInt64.ofNat (4 * k) + 1) = m1 (base + UInt64.ofNat (4 * k) + 1) := hb 1 (by omega)
  have h2' : m2 (base + UInt64.ofNat (4 * k) + 2) = m1 (base + UInt64.ofNat (4 * k) + 2) := hb 2 (by omega)
  have h3' : m2 (base + UInt64.ofNat (4 * k) + 3) = m1 (base + UInt64.ofNat (4 * k) + 3) := hb 3 (by omega)
  rw [h0, h1', h2', h3']
  exact h1

private theorem step_get (s : State) (prog : List Instr) (base : UInt64) (idx : Nat) (instr : Instr)
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * idx))
    (hidx : idx < prog.length)
    (hget : prog[idx]'hidx = instr)
    (hcode : CodeLoaded s.mem base prog) :
    step s = exec instr s := by
  unfold step
  simp only [hhalted, Bool.false_eq_true, ↓reduceIte]
  rw [hpc, hcode idx hidx, hget, decode_encode]

private theorem codeLoaded_initial (mem0 : UInt64 → UInt8) (base : UInt64) (prog : List Instr)
    (h : base.toNat + 4 * prog.length ≤ 2 ^ 64) :
    CodeLoaded (loadBytes mem0 base (encodeInstrs prog)) base prog :=
  fun k hk => readU32_loadBytes_encodeInstrs mem0 base prog k hk h

private theorem varReg_lt_31 (v : Var) : (varReg v).toNat < 31 := by
  simp [varReg]; omega

private theorem varReg_inj (v w : Var) (h : varReg v = varReg w) : v = w := by
  have := congrArg BitVec.toNat h
  simp only [varReg, BitVec.toNat_ofNat] at this
  exact Fin.ext (by omega)

/-- Exact 64-bit two's-complement representation of a negative 26-bit PC-relative branch offset. -/
theorem signExtend_neg_26 (n : Nat) (hpos : 0 < n) (h : n < 2 ^ 25) :
    (UInt64.ofBitVec ((BitVec.ofInt 26 (-(n : Int)) ++ 0#2).signExtend 64)).toNat =
      2 ^ 64 - 4 * n := by
  have h26 : (BitVec.ofInt 26 (-(n : Int))).toNat = 2 ^ 26 - n := by
    rw [BitVec.toNat_ofInt]
    have hm : (-(n : Int)) % (2 ^ 26 : Int) = (2 ^ 26 - n : Int) := by
      have heq : (-(n : Int)) = (2 ^ 26 - n : Int) + (-1) * (2 ^ 26 : Int) := by omega
      calc (-(n : Int)) % (2 ^ 26 : Int)
          = ((2 ^ 26 - n : Int) + (-1) * (2 ^ 26 : Int)) % (2 ^ 26 : Int) := by rw [heq]
        _ = (2 ^ 26 - n : Int) % (2 ^ 26 : Int) := Int.add_mul_emod_self_right ..
        _ = (2 ^ 26 - n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [show ((2 ^ 26 : Nat) : Int) = (2 ^ 26 : Int) from by decide, hm]; omega
  have happ : (BitVec.ofInt 26 (-(n : Int)) ++ 0#2).toNat = 2 ^ 28 - 4 * n := by
    simp [BitVec.toNat_append, h26]; omega
  change (BitVec.signExtend 64 (BitVec.ofInt 26 (-(n : Int)) ++ 0#2)).toNat = 2 ^ 64 - 4 * n
  rw [BitVec.signExtend, BitVec.toNat_ofInt]
  have hint : (BitVec.ofInt 26 (-(n : Int)) ++ 0#2).toInt = -(4 * n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]; simp [happ]; omega
  rw [hint]
  have hm64 : (-(4 * n : Int)) % (2 ^ 64 : Int) = (2 ^ 64 - 4 * n : Int) := by
    have heq : (-(4 * n : Int)) = (2 ^ 64 - 4 * n : Int) + (-1) * (2 ^ 64 : Int) := by omega
    calc (-(4 * n : Int)) % (2 ^ 64 : Int)
        = ((2 ^ 64 - 4 * n : Int) + (-1) * (2 ^ 64 : Int)) % (2 ^ 64 : Int) := by rw [heq]
      _ = (2 ^ 64 - 4 * n : Int) % (2 ^ 64 : Int) := Int.add_mul_emod_self_right ..
      _ = (2 ^ 64 - 4 * n : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) from by decide, hm64]; omega

/-- Applying a negative branch offset `-n` from instruction index `p + n` lands exactly on `p`. -/
theorem pc_back_step (base : UInt64) (p n : Nat)
    (hpos : 0 < n) (hlt : n < 2 ^ 25)
    (hbd : base.toNat + 4 * (p + n) < 2 ^ 64) :
    (base + UInt64.ofNat (4 * (p + n))) +
      UInt64.ofBitVec ((BitVec.ofInt 26 (-(n : Int)) ++ 0#2).signExtend 64) =
    base + UInt64.ofNat (4 * p) := by
  have hsign := signExtend_neg_26 n hpos hlt
  have hpn : (base + UInt64.ofNat (4 * (p + n))).toNat = base.toNat + 4 * (p + n) := by
    rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']; omega
  have hp : (base + UInt64.ofNat (4 * p)).toNat = base.toNat + 4 * p := by
    rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']; omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, hpn, hsign, hp]
  have heq : base.toNat + 4 * (p + n) + (2 ^ 64 - 4 * n) = (base.toNat + 4 * p) + 2 ^ 64 := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Fuel-bounded semantic soundness for any `Stmt.loop c body` with a structured body `body`
executed over encoded 32-bit AArch64 machine code bytes in `Arm64.run`. -/
theorem whileLoop_correct (c : BExpr) (body : Stmt) (fuel : Nat) (env env' : Env)
    (base : UInt64) (pre post : List Instr) (s : State)
    (hbody_struct : isStructured body = true)
    (heval : Stmt.eval fuel env (.loop c body) = some env')
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * pre.length))
    (henv : EnvMatches env s)
    (hslots : 16 * stmtSlots (.loop c body) ≤ s.sp.toNat)
    (hsp_hi : s.sp.toNat + 16 ≤ 2 ^ 64)
    (hjump_lt : (compileStmt (.loop c body)).length + 2 < 2 ^ 18)
    (hdisj : base.toNat + 4 * (pre ++ compileStmt (.loop c body) ++ post).length ≤
      s.sp.toNat - 16 * stmtSlots (.loop c body))
    (hcode : CodeLoaded s.mem base (pre ++ compileStmt (.loop c body) ++ post)) :
    ∃ steps : Nat,
      let s' := run steps s
      s'.halted = false ∧
      s'.pc = base + UInt64.ofNat (4 * (pre.length + (compileStmt (.loop c body)).length)) ∧
      s'.sp = s.sp ∧
      EnvMatches env' s' ∧
      (∀ x : UInt64,
        (x.toNat < s.sp.toNat - 16 * stmtSlots (.loop c body) ∨ s.sp.toNat ≤ x.toNat) →
          s'.mem x = s.mem x) := by
  induction fuel generalizing env s with
  | zero => simp [Stmt.eval] at heval
  | succ fuel ih =>
    let bodyCode := compileStmt body
    let skipBody : Nat := bodyCode.length + 2
    let condCode := compileBExprFalseBranch c skipBody
    let backOff : Nat := condCode.length + bodyCode.length
    have hloop_def : compileStmt (.loop c body) =
        condCode ++ bodyCode ++ [Instr.b (BitVec.ofInt 26 (-(backOff : Int)))] := rfl
    have hlen_loop : (compileStmt (.loop c body)).length = condCode.length + bodyCode.length + 1 := by
      rw [hloop_def]; simp [List.length_append, Nat.add_assoc]
    have hlen_cpos : 1 ≤ condCode.length := by
      cases c <;> simp only [condCode, compileBExprFalseBranch, List.length_append, List.length_cons, List.length_nil] <;> omega
    have hprog_bd : base.toNat + 4 * (pre ++ compileStmt (.loop c body) ++ post).length < 2 ^ 64 := by
      simp only [List.length_append, hlen_loop] at hdisj ⊢; omega
    have hcode_c : CodeLoaded s.mem base
        (pre ++ condCode ++ (bodyCode ++ [Instr.b (BitVec.ofInt 26 (-(backOff : Int)))] ++ post)) := by
      simpa [hloop_def, List.append_assoc] using hcode
    have hdisj_c : base.toNat + 4 *
        (pre ++ condCode ++ (bodyCode ++ [Instr.b (BitVec.ofInt 26 (-(backOff : Int)))] ++ post)).length ≤
        s.sp.toNat - 16 * bexprSlots c := by
      have : (pre ++ condCode ++ (bodyCode ++ [Instr.b (BitVec.ofInt 26 (-(backOff : Int)))] ++ post)).length =
          (pre ++ compileStmt (.loop c body) ++ post).length := by simp [hloop_def, List.length_append]
      rw [this]; simp only [stmtSlots] at hdisj; omega
    have hbd_skip : base.toNat + 4 * (pre.length + condCode.length - 1 + skipBody) < 2 ^ 64 := by
      simp only [List.length_append, hlen_loop] at hprog_bd
      have hsb : skipBody = bodyCode.length + 2 := rfl
      omega
    obtain ⟨hc_h, hc_sp, hc_env, hc_m, hc_pc⟩ := compileBExpr_correct c skipBody env base pre
      (bodyCode ++ [Instr.b (BitVec.ofInt 26 (-(backOff : Int)))] ++ post) s
      (by have hsb : skipBody = bodyCode.length + 2 := rfl; omega) hbd_skip hhalted hpc henv
      (by simp only [stmtSlots] at hslots; omega) hsp_hi hdisj_c hcode_c
    let s1 := run condCode.length s
    have hcode1 : CodeLoaded s1.mem base (pre ++ compileStmt (.loop c body) ++ post) :=
      codeLoaded_of_mem_eq hcode (by omega)
        (fun a ha => hc_m a (Or.inl (by simp only [stmtSlots] at hdisj; omega)))
    by_cases hct : c.eval env = true
    · -- Loop body executes, then jumps back to loop header
      simp only [Stmt.eval, hct, ↓reduceIte] at heval
      simp only [hct, ↓reduceIte] at hc_pc
      cases hb_ev : Stmt.eval fuel env body with
      | none => simp [hb_ev] at heval
      | some env1 =>
        simp only [hb_ev] at heval
        have hcode_b : CodeLoaded s1.mem base
            ((pre ++ condCode) ++ bodyCode ++ ([Instr.b (BitVec.ofInt 26 (-(backOff : Int)))] ++ post)) := by
          simpa [hloop_def, List.append_assoc] using hcode1
        have hdisj_b : base.toNat + 4 *
            ((pre ++ condCode) ++ bodyCode ++ ([Instr.b (BitVec.ofInt 26 (-(backOff : Int)))] ++ post)).length ≤
            s1.sp.toNat - 16 * stmtSlots body := by
          have : ((pre ++ condCode) ++ bodyCode ++ ([Instr.b (BitVec.ofInt 26 (-(backOff : Int)))] ++ post)).length =
              (pre ++ compileStmt (.loop c body) ++ post).length := by simp [hloop_def, List.length_append]
          rw [this, hc_sp]; simp only [stmtSlots] at hdisj; omega
        obtain ⟨kb, hb_h, hb_p, hb_sp, hb_env, hb_m⟩ := compileStmt_correct body fuel env env1
          base (pre ++ condCode) ([Instr.b (BitVec.ofInt 26 (-(backOff : Int)))] ++ post) s1
          hbody_struct hb_ev hc_h (by simpa [List.length_append] using hc_pc) hc_env
          (by rw [hc_sp]; simp only [stmtSlots] at hslots; omega) (by rw [hc_sp]; exact hsp_hi)
          (by change bodyCode.length + 2 < 2 ^ 18; omega) hdisj_b hcode_b
        let s2 := run kb s1
        have hcode2 : CodeLoaded s2.mem base (pre ++ compileStmt (.loop c body) ++ post) :=
          codeLoaded_of_mem_eq hcode1 (by omega)
            (fun a ha => hb_m a (Or.inl (by rw [hc_sp]; simp only [stmtSlots] at hdisj; omega)))
        let backIdx := pre.length + condCode.length + bodyCode.length
        have hgb : (pre ++ compileStmt (.loop c body) ++ post)[backIdx]'(by
            simp [backIdx, List.length_append, hlen_loop]; omega) =
            Instr.b (BitVec.ofInt 26 (-(backOff : Int))) := by
          have hlist : pre ++ compileStmt (.loop c body) ++ post =
              (pre ++ condCode ++ bodyCode) ++ ([Instr.b (BitVec.ofInt 26 (-(backOff : Int)))] ++ post) := by
            simp [hloop_def, List.append_assoc]
          have hidx_eq : backIdx = (pre ++ condCode ++ bodyCode).length := by
            simp [backIdx, List.length_append, Nat.add_assoc]
          rw [List.getElem_of_eq hlist, List.getElem_append_right (by omega)]
          simp [backIdx, Nat.add_assoc]
        have st_back : step s2 = exec (Instr.b (BitVec.ofInt 26 (-(backOff : Int)))) s2 :=
          step_get s2 _ base backIdx _ hb_h
            (by simpa [backIdx, List.length_append, Nat.add_assoc] using hb_p)
            (by simp [backIdx, List.length_append, hlen_loop]; omega) hgb hcode2
        let s3 := exec (Instr.b (BitVec.ofInt 26 (-(backOff : Int)))) s2
        have h3_pc : s3.pc = base + UInt64.ofNat (4 * pre.length) := by
          change s2.pc + UInt64.ofBitVec ((BitVec.ofInt 26 (-(backOff : Int)) ++ 0#2).signExtend 64) = _
          rw [show s2.pc = base + UInt64.ofNat (4 * (pre.length + backOff)) from by
            simpa [backIdx, backOff, List.length_append, Nat.add_assoc] using hb_p]
          exact pc_back_step base pre.length backOff (by omega) (by omega) (by
            simp only [List.length_append, hlen_loop] at hprog_bd; omega)
        have h3_h : s3.halted = false := hb_h
        have h3_sp : s3.sp = s.sp := hb_sp.trans hc_sp
        have h3_env : EnvMatches env1 s3 := hb_env
        have h3_m : ∀ x : UInt64,
            (x.toNat < s.sp.toNat - 16 * stmtSlots (.loop c body) ∨ s.sp.toNat ≤ x.toNat) →
              s3.mem x = s.mem x :=
          fun x hx => (hb_m x (by rw [hc_sp]; simp only [stmtSlots] at hx; omega)).trans
            (hc_m x (by simp only [stmtSlots] at hx; omega))
        have hcode3 : CodeLoaded s3.mem base (pre ++ compileStmt (.loop c body) ++ post) := hcode2
        obtain ⟨krest, hr_h, hr_p, hr_sp, hr_env, hr_m⟩ := ih env1 s3 heval h3_h h3_pc h3_env
          (by rw [h3_sp]; exact hslots) (by rw [h3_sp]; exact hsp_hi)
          (by rw [h3_sp]; exact hdisj) hcode3
        refine ⟨condCode.length + kb + 1 + krest, ?_⟩
        have hrun_eq : run (condCode.length + kb + 1 + krest) s = run krest s3 := by
          rw [run_add, run_add, run_add]
          change run krest (step s2) = run krest s3
          rw [st_back]
        change let s' := run (condCode.length + kb + 1 + krest) s; _
        rw [hrun_eq]
        exact ⟨hr_h, hr_p, hr_sp.trans h3_sp, hr_env,
               fun x hx => (hr_m x (by rw [h3_sp]; exact hx)).trans (h3_m x hx)⟩
    · -- Loop terminates immediately (c.eval env = false)
      have hcf : c.eval env = false := Bool.eq_false_iff.mpr hct
      simp only [Stmt.eval, hcf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval
      subst heval
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hc_pc
      refine ⟨condCode.length, hc_h, ?_, hc_sp, hc_env,
              fun x hx => hc_m x (by simp only [stmtSlots] at hx; omega)⟩
      change s1.pc = base + UInt64.ofNat (4 * (pre.length + condCode.length - 1 + skipBody)) at hc_pc
      rw [hc_pc, hlen_loop]; congr 2
      have hsb : skipBody = bodyCode.length + 2 := rfl
      omega

/-- End-to-end semantic soundness for any `init ; while c { body }` program with structured `init` and `body`. -/
theorem compileProg_loop_correct (init : Stmt) (c : BExpr) (body : Stmt) (retVar : Var)
    (fuel : Nat) (res : UInt64)
    (base : UInt64 := 0x1000) (initSP : UInt64 := 0x7fff0000)
    (hinit_struct : isStructured init = true)
    (hbody_struct : isStructured body = true)
    (heval : evalProg (.seq init (.loop c body)) retVar fuel = some res)
    (hslots : 16 * stmtSlots (.seq init (.loop c body)) ≤ initSP.toNat)
    (hsp_hi : initSP.toNat + 16 ≤ 2 ^ 64)
    (hjump_lt : (compileStmt (.seq init (.loop c body))).length + 2 < 2 ^ 18)
    (hdisj : base.toNat + 4 * (compileProg (.seq init (.loop c body)) retVar).length ≤
      initSP.toNat - 16 * stmtSlots (.seq init (.loop c body))) :
    let prog := compileProg (.seq init (.loop c body)) retVar
    let s0 : State := { regs := fun _ => 0, sp := initSP, pc := base,
                        mem := loadBytes (fun _ => 0) base (encodeInstrs prog) }
    ∃ steps : Nat, (run steps s0).getReg X0 = res := by
  unfold evalProg at heval
  cases hst : Stmt.eval fuel emptyEnv (.seq init (.loop c body)) with
  | none => simp [hst] at heval
  | some env' =>
    simp only [hst, Option.map_some, Option.some.injEq] at heval
    simp only [Stmt.eval] at hst
    cases hi_ev : Stmt.eval fuel emptyEnv init with
    | none => simp [hi_ev] at hst
    | some env1 =>
      simp only [hi_ev] at hst
      let init8 : List Instr :=
        [ .movz (varReg 0) 0#16 0#2, .movz (varReg 1) 0#16 0#2,
          .movz (varReg 2) 0#16 0#2, .movz (varReg 3) 0#16 0#2,
          .movz (varReg 4) 0#16 0#2, .movz (varReg 5) 0#16 0#2,
          .movz (varReg 6) 0#16 0#2, .movz (varReg 7) 0#16 0#2 ]
      let epil2 : List Instr := [.orrReg X0 XZR (varReg retVar), .ret X30]
      let prog := compileProg (.seq init (.loop c body)) retVar
      have hprog_eq : prog = init8 ++ compileStmt init ++ (compileStmt (.loop c body) ++ epil2) := by
        simp [prog, compileProg, compileStmt, init8, epil2, List.append_assoc]
      have hprog_eq2 : prog = (init8 ++ compileStmt init) ++ compileStmt (.loop c body) ++ epil2 := by
        simp [hprog_eq, List.append_assoc]
      have hprog_bd : base.toNat + 4 * prog.length < 2 ^ 64 := by
        change base.toNat + 4 * (compileProg (.seq init (.loop c body)) retVar).length < 2 ^ 64
        omega
      have hcode : CodeLoaded (loadBytes (fun _ => 0) base (encodeInstrs prog)) base prog :=
        codeLoaded_initial (fun _ => 0) base prog (Nat.le_of_lt hprog_bd)
      have hinit_zero : ∀ (mem0 : UInt64 → UInt8) (k : Nat), k ≤ 8 →
          CodeLoaded mem0 base prog →
          let st := run k { regs := fun _ => 0, sp := initSP, pc := base, mem := mem0 }
          st.halted = false ∧ st.mem = mem0 ∧ st.sp = initSP ∧
          st.pc = base + UInt64.ofNat (4 * k) ∧
          (∀ v : Var, st.getReg (varReg v) = 0) := by
        intro mem0 k hk hcd0
        induction k with
        | zero => exact ⟨rfl, rfl, rfl, by change base = _; simp, fun v => by
            change (if (varReg v).toNat < 31 then (0 : UInt64) else 0) = 0; split <;> rfl⟩
        | succ k ih =>
          obtain ⟨kh, km, ksp, kp, kr⟩ := ih (by omega)
          have hlt_k : k < 8 := by omega
          have hlen_p : k < prog.length := by rw [hprog_eq]; simp [init8]; omega
          have hgk : prog[k]'hlen_p = .movz (varReg ⟨k, hlt_k⟩) 0#16 0#2 := by
            have : prog[k]'hlen_p = init8[k]'(by simp [init8]; omega) := by
              rw [List.getElem_of_eq hprog_eq, List.getElem_append_left (by simp [init8]; omega),
                  List.getElem_append_left (by simp [init8]; omega)]
            rw [this]
            match k, hlt_k with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
          have hstep_k : step (run k { regs := fun _ => 0, sp := initSP, pc := base, mem := mem0 }) =
              exec (.movz (varReg ⟨k, hlt_k⟩) 0#16 0#2)
                (run k { regs := fun _ => 0, sp := initSP, pc := base, mem := mem0 }) :=
            step_get _ prog base k _ kh kp hlen_p hgk (by rw [km]; exact hcd0)
          have hrun_sk : run (k + 1) { regs := fun _ => 0, sp := initSP, pc := base, mem := mem0 } =
              step (run k { regs := fun _ => 0, sp := initSP, pc := base, mem := mem0 }) := by
            rw [run_add]; rfl
          refine ⟨by rw [hrun_sk, hstep_k]; exact (halted_setReg ..).trans kh,
                  by rw [hrun_sk, hstep_k]; exact (mem_setReg ..).trans km,
                  by rw [hrun_sk, hstep_k]; exact (sp_setReg ..).trans ksp,
                  by rw [hrun_sk, hstep_k]; change (run k _).pc + 4 = _; rw [kp]
                     exact pc_step base k (by rw [hprog_eq] at hprog_bd; simp [init8] at hprog_bd; omega),
                  fun v => by
                    rw [hrun_sk, hstep_k]; dsimp only [exec]
                    change ((run k _).setReg (varReg ⟨k, hlt_k⟩) 0).getReg (varReg v) = 0
                    by_cases hv : v = ⟨k, hlt_k⟩
                    · subst hv; rw [getReg_setReg_same _ _ _ (varReg_lt_31 _)]
                    · have hne : varReg ⟨k, hlt_k⟩ ≠ varReg v := fun h => hv (varReg_inj v _ h.symm)
                      rw [getReg_setReg_ne _ _ _ _ hne, kr v]⟩
      dsimp only
      obtain ⟨h8h, h8m, h8sp, h8p, h8r⟩ := hinit_zero
        (loadBytes (fun _ => 0) base (encodeInstrs prog)) 8 (by omega) hcode
      let s8 := run 8 { regs := fun _ => 0, sp := initSP, pc := base,
                        mem := loadBytes (fun _ => 0) base (encodeInstrs prog) }
      have hcode8 : CodeLoaded s8.mem base prog := by rw [h8m]; exact hcode
      have hlen_seq : (compileStmt (.seq init (.loop c body))).length =
          (compileStmt init).length + (compileStmt (.loop c body)).length := by
        simp [compileStmt, List.length_append]
      have hslots_seq : stmtSlots (.seq init (.loop c body)) =
          max (stmtSlots init) (stmtSlots (.loop c body)) := rfl
      have hprog_len_eq : prog.length = (compileProg (.seq init (.loop c body)) retVar).length := rfl
      have hinit_disj : base.toNat + 4 * (init8 ++ compileStmt init ++ (compileStmt (.loop c body) ++ epil2)).length ≤
          initSP.toNat - 16 * stmtSlots init := by
        rw [← hprog_eq, hprog_len_eq]; rw [hslots_seq] at hdisj; omega
      obtain ⟨ki, hih, hip, hisp, hienv, him⟩ := compileStmt_correct init fuel emptyEnv env1
        base init8 (compileStmt (.loop c body) ++ epil2) s8 hinit_struct hi_ev h8h
        (by simpa [init8] using h8p) (fun v => h8r v)
        (by rw [h8sp]; rw [hslots_seq] at hslots; omega)
        (by rw [h8sp]; exact hsp_hi)
        (by rw [hlen_seq] at hjump_lt; omega)
        (by rw [h8sp]; exact hinit_disj)
        (by rw [← hprog_eq]; exact hcode8)
      let s9 := run ki s8
      have hcode9 : CodeLoaded s9.mem base prog :=
        codeLoaded_of_mem_eq hcode8 (by omega)
          (fun a ha => him a (Or.inl (by rw [h8sp]; rw [hslots_seq] at hdisj; omega)))
      have hloop_disj : base.toNat + 4 * ((init8 ++ compileStmt init) ++ compileStmt (.loop c body) ++ epil2).length ≤
          initSP.toNat - 16 * stmtSlots (.loop c body) := by
        rw [← hprog_eq2, hprog_len_eq]; rw [hslots_seq] at hdisj; omega
      obtain ⟨kl, hlh, hlp, hlsp, hlenv, hlm⟩ := whileLoop_correct c body fuel env1 env'
        base (init8 ++ compileStmt init) epil2 s9 hbody_struct hst hih
        (by simpa [List.length_append] using hip) hienv
        (by rw [hisp, h8sp]; rw [hslots_seq] at hslots; omega)
        (by rw [hisp, h8sp]; exact hsp_hi)
        (by rw [hlen_seq] at hjump_lt; omega)
        (by rw [hisp, h8sp]; exact hloop_disj)
        (by rw [← hprog_eq2]; exact hcode9)
      let s10 := run kl s9
      have hcode10 : CodeLoaded s10.mem base prog :=
        codeLoaded_of_mem_eq hcode9 (by omega)
          (fun a ha => hlm a (Or.inl (by rw [hisp, h8sp]; rw [hslots_seq] at hdisj; omega)))
      let retIdx := (init8 ++ compileStmt init).length + (compileStmt (.loop c body)).length
      have hgr : prog[retIdx]'(by rw [hprog_eq2]; simp [retIdx, epil2, List.length_append]; omega) =
          .orrReg X0 XZR (varReg retVar) := by
        rw [List.getElem_of_eq hprog_eq2, List.getElem_append_right (by simp [retIdx]; omega)]
        have heq0 : ∀ (l : List Instr) (i : Nat) (hi : i < l.length) (h0 : 0 < l.length),
            i = 0 → l[i]'hi = l[0]'h0 := by
          intro l i hi h0 h; subst h; rfl
        rw [heq0 epil2 _ _ (by simp [epil2]) (by simp [retIdx, List.length_append]; omega)]
        rfl
      have st_ret : step s10 = exec (.orrReg X0 XZR (varReg retVar)) s10 :=
        step_get s10 prog base retIdx _ hlh (by simpa [retIdx] using hlp)
          (by rw [hprog_eq2]; simp [retIdx, epil2, List.length_append]; omega) hgr hcode10
      refine ⟨8 + ki + kl + 1, ?_⟩
      have hrun_eq : run (8 + ki + kl + 1)
          { regs := fun _ => 0, sp := initSP, pc := base,
            mem := loadBytes (fun _ => 0) base (encodeInstrs prog) } = step s10 := by
        rw [run_add, run_add, run_add]; rfl
      rw [hrun_eq, st_ret]; dsimp only [exec]
      change (s10.setReg X0 (s10.getReg XZR ||| s10.getReg (varReg retVar))).getReg X0 = res
      rw [getReg_setReg_same _ X0 _ (by decide),
          show s10.getReg XZR = 0 from rfl, hlenv retVar, heval]
      apply UInt64.eq_of_toBitVec_eq; simp

private def sum10Init : Stmt :=
  .seq (.assign 0 (.const 1))
    (.seq (.assign 1 (.const 0)) (.assign 2 (.add (.const 10) (.const 1))))

private def sum10Body : Stmt :=
  .seq (.assign 1 (.add (.var 1) (.var 0))) (.assign 0 (.add (.var 0) (.const 1)))

private def sum10Cond : BExpr := .lt (.var 0) (.var 2)

private theorem sum10_eval :
    evalProg (.seq sum10Init (.loop sum10Cond sum10Body)) 1 11 = some 55 := by
  have h1 : ∀ (k : Nat) (env : Env) (i acc : UInt64),
      env 0 = i → env 1 = acc → env 2 = 11 →
      i.toNat + k = 11 →
      (Stmt.eval (k + 1) env (.loop sum10Cond sum10Body)).map (fun e => e 1) =
        some (acc + UInt64.ofNat (k * (2 * i.toNat + k - 1) / 2)) := by
    intro k
    induction k with
    | zero =>
      intro env i acc h0 h1 h2 hsum
      have hi11 : ¬(i < 11) := by rw [UInt64.lt_iff_toNat_lt]; change ¬(i.toNat < 11); omega
      simp [Stmt.eval, sum10Cond, BExpr.eval, AExpr.eval, h0, h1, h2, hi11]
    | succ k ih =>
      intro env i acc h0 h1 h2 hsum
      have hlt : i < 11 := by rw [UInt64.lt_iff_toNat_lt]; change i.toNat < 11; omega
      rw [Stmt.eval]
      simp only [sum10Cond, BExpr.eval, AExpr.eval, h0, h2, hlt, decide_true, ↓reduceIte, sum10Body]
      let env' := (env.set 1 (acc + i)).set 0 (i + 1)
      have he0 : env' 0 = i + 1 := by simp [env', Env.set]
      have he1 : env' 1 = acc + i := by simp [env', Env.set]
      have he2 : env' 2 = 11 := by simp [env', Env.set, h2]
      have hi1 : (i + 1).toNat = i.toNat + 1 := by
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hrec := ih env' (i + 1) (acc + i) he0 he1 he2 (by omega)
      have hbody : Stmt.eval (k + 1) env (.seq (.assign 1 (.add (.var 1) (.var 0))) (.assign 0 (.add (.var 0) (.const 1)))) = some env' := by
        simp [Stmt.eval, AExpr.eval, env', Env.set, h0, h1]
      rw [hbody]
      change Option.map (fun e => e 1) (Stmt.eval (k + 1) env' (Stmt.loop sum10Cond sum10Body)) = _
      rw [hrec]
      congr 1
      rw [UInt64.add_assoc]
      congr 1
      apply UInt64.toNat_inj.mp
      rw [hi1, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      have hmath : i.toNat + (k * (2 * (i.toNat + 1) + k - 1) / 2) =
          (k + 1) * (2 * i.toNat + (k + 1) - 1) / 2 := by
        have h1' : (k + 1) * (2 * i.toNat + k) = 2 * i.toNat + k * (2 * i.toNat + k + 1) := by
          simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
          omega
        have h2' : 2 * (i.toNat + 1) + k - 1 = 2 * i.toNat + k + 1 := by omega
        have h3' : 2 * i.toNat + (k + 1) - 1 = 2 * i.toNat + k := by omega
        rw [h2', h3', h1']
        omega
      have hbd1 : k * (2 * (i.toNat + 1) + k - 1) / 2 < 2 ^ 64 := by
        have : k * (2 * (i.toNat + 1) + k - 1) ≤ 11 * 22 := by
          have hk11 : k ≤ 11 := by omega
          have ht : 2 * (i.toNat + 1) + k - 1 ≤ 22 := by omega
          exact Nat.mul_le_mul hk11 ht
        omega
      have hbd2 : (k + 1) * (2 * i.toNat + (k + 1) - 1) / 2 < 2 ^ 64 := by
        have : (k + 1) * (2 * i.toNat + (k + 1) - 1) ≤ 11 * 22 := by
          have hk11 : k + 1 ≤ 11 := by omega
          have ht : 2 * i.toNat + (k + 1) - 1 ≤ 22 := by omega
          exact Nat.mul_le_mul hk11 ht
        omega
      rw [Nat.mod_eq_of_lt hbd1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hbd2]
      exact hmath
  unfold evalProg
  have hinit : Stmt.eval 11 emptyEnv sum10Init = some (((emptyEnv.set 0 1).set 1 0).set 2 (10 + 1)) := by
    simp [Stmt.eval, sum10Init, AExpr.eval]
  rw [Stmt.eval]
  simp only [hinit]
  have h11 := h1 10 (((emptyEnv.set 0 1).set 1 0).set 2 (10 + 1)) 1 0
    (by simp [Env.set]) (by simp [Env.set]) (by simp [Env.set]) (by decide)
  exact h11

/-- Concrete verified loop execution: `sumProg 10` returns `55` on encoded AArch64 machine code! -/
theorem sumProg_10_exec_correct :
    ∃ steps : Nat,
      (run steps { regs := fun _ => 0, sp := 0x7fff0000, pc := 0x1000,
                   mem := loadBytes (fun _ => 0) 0x1000
                     (encodeInstrs (compileProg (.seq sum10Init (.loop sum10Cond sum10Body)) 1)) }).getReg X0 = 55 :=
  compileProg_loop_correct sum10Init sum10Cond sum10Body 1 11 55 0x1000 0x7fff0000
    rfl rfl sum10_eval (by decide) (by decide) (by decide) (by decide)

private def countdown5Init : Stmt :=
  .seq (.assign 0 (.const 5)) (.assign 1 (.const 0))

private def countdown5Body : Stmt :=
  .seq (.assign 1 (.add (.var 1) (.var 0))) (.assign 0 (.sub (.var 0) (.const 1)))

private def countdown5Cond : BExpr := .ne (.var 0) (.const 0)

private theorem countdown5_eval :
    evalProg (.seq countdown5Init (.loop countdown5Cond countdown5Body)) 1 6 = some 15 := by
  have hstep : ∀ (env : Env) (k : Nat) (acc : UInt64),
      env 0 = UInt64.ofNat k → env 1 = acc → k ≤ 5 →
      (Stmt.eval (k + 1) env (.loop countdown5Cond countdown5Body)).map (fun e => e 1) =
        some (acc + UInt64.ofNat (k * (k + 1) / 2)) := by
    intro env k
    induction k generalizing env with
    | zero =>
      intro acc h0 h1 _
      simp [Stmt.eval, countdown5Cond, BExpr.eval, AExpr.eval, h0, h1]
    | succ k ih =>
      intro acc h0 h1 hk
      have hne : UInt64.ofNat (k + 1) ≠ 0 := by
        intro h; have := congrArg UInt64.toNat h
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), show (0 : UInt64).toNat = 0 from rfl] at this; omega
      rw [Stmt.eval]
      simp only [countdown5Cond, BExpr.eval, AExpr.eval, h0, bne_iff_ne, countdown5Body]
      rw [ite_eq_left hne]
      let env' := (env.set 1 (acc + UInt64.ofNat (k + 1))).set 0 (UInt64.ofNat (k + 1) - 1)
      have he0 : env' 0 = UInt64.ofNat k := by
        have hval : env' 0 = UInt64.ofNat (k + 1) - 1 := by simp [env', Env.set]
        rw [hval]
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; change 1 ≤ k + 1; omega))]
        rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        change k + 1 - 1 = k; omega
      have he1 : env' 1 = acc + UInt64.ofNat (k + 1) := by simp [env', Env.set]
      have hrec := ih env' (acc + UInt64.ofNat (k + 1)) he0 he1 (by omega)
      have hbody : Stmt.eval (k + 1) env (.seq (.assign 1 (.add (.var 1) (.var 0))) (.assign 0 (.sub (.var 0) (.const 1)))) = some env' := by
        simp [Stmt.eval, AExpr.eval, env', Env.set, h0, h1]
      rw [hbody]
      change Option.map (fun e => e 1) (Stmt.eval (k + 1) env' (Stmt.loop countdown5Cond countdown5Body)) = _
      rw [hrec]
      congr 1; rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']
      have hmath : (k + 1) + k * (k + 1) / 2 = (k + 1) * (k + 2) / 2 := by
        have heq : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
          simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega
        rw [heq]; omega
      have hbd1 : k * (k + 1) / 2 < 2 ^ 64 := by
        have := Nat.mul_le_mul (show k ≤ 5 by omega) (show k + 1 ≤ 6 by omega); omega
      have hbd2 : (k + 1) * (k + 2) / 2 < 2 ^ 64 := by
        have := Nat.mul_le_mul (show k + 1 ≤ 5 by omega) (show k + 2 ≤ 6 by omega); omega
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hbd1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hbd2]
      exact hmath
  unfold evalProg
  have hinit : Stmt.eval 6 emptyEnv countdown5Init = some ((emptyEnv.set 0 5).set 1 0) := by
    simp [Stmt.eval, countdown5Init, AExpr.eval]
  rw [Stmt.eval]
  simp only [hinit]
  exact hstep ((emptyEnv.set 0 5).set 1 0) 5 0 (by simp [Env.set]) (by simp [Env.set]) (by decide)

/-- Concrete verified loop execution: `countdownProg 5` returns `15` on encoded AArch64 machine code! -/
theorem countdownProg_5_exec_correct :
    ∃ steps : Nat,
      (run steps { regs := fun _ => 0, sp := 0x7fff0000, pc := 0x1000,
                   mem := loadBytes (fun _ => 0) 0x1000
                     (encodeInstrs (compileProg (.seq countdown5Init (.loop countdown5Cond countdown5Body)) 1)) }).getReg X0 = 15 :=
  compileProg_loop_correct countdown5Init countdown5Cond countdown5Body 1 6 15 0x1000 0x7fff0000
    rfl rfl countdown5_eval (by decide) (by decide) (by decide) (by decide)

#print axioms signExtend_neg_26
#print axioms pc_back_step
#print axioms whileLoop_correct
#print axioms compileProg_loop_correct
#print axioms sumProg_10_exec_correct
#print axioms countdownProg_5_exec_correct

end Arm64.ImpLoopCorrect
