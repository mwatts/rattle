/-
  End-to-end semantic soundness proof for `Arm64.Imp.fibProg 10` executed
  over encoded 32-bit AArch64 machine code bytes in `Arm64.run`.

  Reuses `Arm64.ImpLoopCorrect.compileProg_loop_correct` directly via
  list-append associativity of `compileStmt` on sequential initializers.
  Proved with standard axioms only (`[propext, Classical.choice, Quot.sound]`).
-/
import Arm64.ImpLoopCorrect

namespace Arm64.ImpFibCorrect

open Arm64
open Arm64.Imp
open Arm64.ImpCorrect
open Arm64.ImpLoopCorrect

private def fib10Init : Stmt :=
  .seq (.assign 0 (.const 0))
    (.seq (.assign 1 (.const 1))
      (.seq (.assign 2 (.const 0))
        (.assign 3 (.const 10))))

private def fib10Cond : BExpr := .lt (.var 2) (.var 3)

private def fib10Body : Stmt :=
  .seq (.assign 4 (.add (.var 0) (.var 1)))
    (.seq (.assign 0 (.var 1))
      (.seq (.assign 1 (.var 4))
        (.assign 2 (.add (.var 2) (.const 1)))))

private def fibNat : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNat n + fibNat (n + 1)

private theorem fibNat_10 : fibNat 10 = 55 := by decide

private theorem fibNat_le (n : Nat) (h : n ≤ 11) : fibNat n ≤ 89 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | n + 12 => omega

private theorem fib10_eval :
    evalProg (.seq fib10Init (.loop fib10Cond fib10Body)) 0 11 = some 55 := by
  have hloop : ∀ (k : Nat) (env : Env) (m : Nat),
      env 0 = UInt64.ofNat (fibNat m) →
      env 1 = UInt64.ofNat (fibNat (m + 1)) →
      env 2 = UInt64.ofNat m →
      env 3 = 10 →
      m + k = 10 →
      (Stmt.eval (k + 1) env (.loop fib10Cond fib10Body)).map (fun e => e 0) =
        some (UInt64.ofNat (fibNat (m + k))) := by
    intro k
    induction k with
    | zero =>
      intro env m h0 h1 h2 h3 hm
      have hm10 : m = 10 := by omega
      subst hm10
      have hnotlt : ¬((10 : UInt64) < 10) := by decide
      simp [Stmt.eval, fib10Cond, BExpr.eval, AExpr.eval, h0, h2, h3, hnotlt]
    | succ k ih =>
      intro env m h0 h1 h2 h3 hm
      have hlt : UInt64.ofNat m < 10 := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        change m < 10; omega
      rw [Stmt.eval]
      simp only [fib10Cond, BExpr.eval, AExpr.eval, h2, h3, hlt, decide_true, ↓reduceIte, fib10Body]
      let fsum : UInt64 := UInt64.ofNat (fibNat m) + UInt64.ofNat (fibNat (m + 1))
      let env' : Env :=
        (((env.set 4 fsum).set 0 (UInt64.ofNat (fibNat (m + 1)))).set 1 fsum).set 2 (UInt64.ofNat m + 1)
      have hbody :
          Stmt.eval (k + 1) env
            (.seq (.assign 4 (.add (.var 0) (.var 1)))
              (.seq (.assign 0 (.var 1))
                (.seq (.assign 1 (.var 4))
                  (.assign 2 (.add (.var 2) (.const 1)))))) = some env' := by
        simp [Stmt.eval, AExpr.eval, env', fsum, Env.set, h0, h1, h2]
      rw [hbody]
      change Option.map (fun e => e 0) (Stmt.eval (k + 1) env' (Stmt.loop fib10Cond fib10Body)) = _
      have hfsum_eq : fsum = UInt64.ofNat (fibNat (m + 2)) := by
        apply UInt64.toNat_inj.mp
        have hb1 := fibNat_le m (by omega)
        have hb2 := fibNat_le (m + 1) (by omega)
        have hdef : fibNat (m + 2) = fibNat m + fibNat (m + 1) := rfl
        rw [show fsum = UInt64.ofNat (fibNat m) + UInt64.ofNat (fibNat (m + 1)) from rfl,
            UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hdef]
      have hm1_eq : UInt64.ofNat m + 1 = UInt64.ofNat (m + 1) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
            show (1 : UInt64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hrec := ih env' (m + 1)
        (by simp only [env', Env.set]; rfl)
        (by have h : env' 1 = fsum := by simp only [env', Env.set]; rfl
            rw [h, hfsum_eq])
        (by have h : env' 2 = UInt64.ofNat m + 1 := by simp only [env', Env.set]; rfl
            rw [h, hm1_eq])
        (by have h : env' 3 = env 3 := by simp only [env', Env.set]; rfl
            rw [h, h3])
        (by omega)
      rw [hrec, show m + 1 + k = m + (k + 1) by omega]
  unfold evalProg
  have hinit :
      Stmt.eval 11 emptyEnv fib10Init =
        some ((((emptyEnv.set 0 0).set 1 1).set 2 0).set 3 10) := by
    simp [Stmt.eval, fib10Init, AExpr.eval]
  rw [Stmt.eval]
  simp only [hinit]
  have h10 := hloop 10 ((((emptyEnv.set 0 0).set 1 1).set 2 0).set 3 10) 0
    (by simp [Env.set, fibNat])
    (by simp [Env.set, fibNat])
    (by simp [Env.set])
    (by simp [Env.set])
    (by decide)
  rw [show 0 + 10 = 10 by decide, fibNat_10] at h10
  exact h10

/-- `compileProg` on `Imp.fibProg 10` produces the exact same instruction list as the
left-associated `fib10Init` form (by associativity of `List.append`). -/
private theorem compileProg_fibProg_10_eq :
    compileProg (fibProg 10) 0 = compileProg (.seq fib10Init (.loop fib10Cond fib10Body)) 0 := by
  simp only [compileProg, fibProg, fib10Init, fib10Cond, fib10Body, compileStmt, List.append_assoc]

/-- Concrete verified execution of `Imp.fibProg 10`: running the encoded 32-bit AArch64
machine code bytes of `compileProg (fibProg 10) 0` in `Arm64.run` terminates with `X0 = 55`. -/
theorem fibProg_10_exec_correct :
    ∃ steps : Nat,
      (run steps { regs := fun _ => 0, sp := 0x7fff0000, pc := 0x1000,
                   mem := loadBytes (fun _ => 0) 0x1000
                     (encodeInstrs (compileProg (fibProg 10) 0)) }).getReg X0 = 55 := by
  rw [compileProg_fibProg_10_eq]
  exact compileProg_loop_correct fib10Init fib10Cond fib10Body 0 11 55 0x1000 0x7fff0000
    rfl rfl fib10_eval (by decide) (by decide) (by decide) (by decide)

#print axioms fibProg_10_exec_correct

end Arm64.ImpFibCorrect
