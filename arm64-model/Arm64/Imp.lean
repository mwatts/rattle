-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.MachO

namespace Arm64.Imp

open Arm64
open Arm64.MachO

/-- 8 mutable 64-bit local variables mapped to caller-saved `X2..X9`. -/
abbrev Var := Fin 8

/-- Maps variable index `0..7` to ARM64 register `X2..X9` (never `X18`, `X29`, `X30`, or `SP`). -/
def varReg (v : Var) : Reg :=
  BitVec.ofNat 5 (v.val + 2)

/-- Arithmetic expressions over 64-bit unsigned words and local variables. -/
inductive AExpr where
  | const (n : UInt64)
  | var (x : Var)
  | add (a b : AExpr)
  | sub (a b : AExpr)
  | mul (a b : AExpr)
  deriving Repr, DecidableEq

/-- Boolean comparisons over arithmetic expressions (unsigned `<`, `==`, `!=`). -/
inductive BExpr where
  | lt (a b : AExpr)
  | eq (a b : AExpr)
  | ne (a b : AExpr)
  deriving Repr, DecidableEq

/-- Structured imperative statements with `if` and `while`. -/
inductive Stmt where
  | skip
  | assign (x : Var) (e : AExpr)
  | seq (s1 s2 : Stmt)
  | ite (c : BExpr) (t e : Stmt)
  | loop (c : BExpr) (body : Stmt)
  deriving Repr, DecidableEq

abbrev Env := Var → UInt64

def emptyEnv : Env := fun _ => 0

def Env.set (env : Env) (x : Var) (v : UInt64) : Env :=
  fun y => if y == x then v else env y

def AExpr.eval (env : Env) : AExpr → UInt64
  | .const n => n
  | .var x => env x
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env

def BExpr.eval (env : Env) : BExpr → Bool
  | .lt a b => a.eval env < b.eval env
  | .eq a b => a.eval env == b.eval env
  | .ne a b => a.eval env != b.eval env

def Stmt.eval : Nat → Env → Stmt → Option Env
  | _, env, .skip => some env
  | _, env, .assign x e => some (env.set x (e.eval env))
  | fuel, env, .seq s1 s2 =>
    match Stmt.eval fuel env s1 with
    | some env' => Stmt.eval fuel env' s2
    | none => none
  | fuel, env, .ite c t e =>
    if c.eval env then Stmt.eval fuel env t else Stmt.eval fuel env e
  | 0, _, .loop _ _ => none
  | fuel + 1, env, .loop c body =>
    if c.eval env then
      match Stmt.eval fuel env body with
      | some env' => Stmt.eval fuel env' (.loop c body)
      | none => none
    else
      some env

def evalProg (s : Stmt) (retVar : Var) (fuel : Nat := 1000) : Option UInt64 :=
  (Stmt.eval fuel emptyEnv s).map (fun env => env retVar)

/-- Materializes a 64-bit constant into `rd` using `movz` + 3× `movk`. -/
def loadConst (rd : Reg) (n : UInt64) : List Instr :=
  let b0 : BitVec 16 := BitVec.ofNat 16 n.toNat
  let b1 : BitVec 16 := BitVec.ofNat 16 (n >>> 16).toNat
  let b2 : BitVec 16 := BitVec.ofNat 16 (n >>> 32).toNat
  let b3 : BitVec 16 := BitVec.ofNat 16 (n >>> 48).toNat
  [ .movz rd b0 0#2,
    .movk rd b1 1#2,
    .movk rd b2 2#2,
    .movk rd b3 3#2 ]

/-- Compiles `e` to instructions pushing `e.eval` onto a 16-byte-aligned stack slot at `[SP]`. -/
def compileAExpr : AExpr → List Instr
  | .const n =>
    loadConst X0 n ++
    [ .subImm SP SP 16#12 0#1,
      .str64 X0 SP 0#12 ]
  | .var x =>
    [ .orrReg X0 XZR (varReg x),
      .subImm SP SP 16#12 0#1,
      .str64 X0 SP 0#12 ]
  | .add a b =>
    compileAExpr a ++ compileAExpr b ++
    [ .ldr64 X1 SP 0#12,
      .ldr64 X0 SP 2#12,
      .addReg X0 X0 X1,
      .addImm SP SP 16#12 0#1,
      .str64 X0 SP 0#12 ]
  | .sub a b =>
    compileAExpr a ++ compileAExpr b ++
    [ .ldr64 X1 SP 0#12,
      .ldr64 X0 SP 2#12,
      .subReg X0 X0 X1,
      .addImm SP SP 16#12 0#1,
      .str64 X0 SP 0#12 ]
  | .mul a b =>
    compileAExpr a ++ compileAExpr b ++
    [ .ldr64 X1 SP 0#12,
      .ldr64 X0 SP 2#12,
      .mul X0 X0 X1,
      .addImm SP SP 16#12 0#1,
      .str64 X0 SP 0#12 ]

/-- Compiles `c` and branches forward by `skipWords` instructions if `c` evaluates to `false`. -/
def compileBExprFalseBranch (c : BExpr) (skipWords : Int) : List Instr :=
  let (a, b, negCond) :=
    match c with
    | .lt a b => (a, b, Cond.CS) -- jump if a >= b (unsigned)
    | .eq a b => (a, b, Cond.NE) -- jump if a != b
    | .ne a b => (a, b, Cond.EQ) -- jump if a == b
  compileAExpr a ++ compileAExpr b ++
  [ .ldr64 X1 SP 0#12,
    .ldr64 X0 SP 2#12,
    .addImm SP SP 32#12 0#1,
    .cmpReg X0 X1,
    .bCond negCond (BitVec.ofInt 19 skipWords) ]

/-- Compiles a structured `Stmt` using `cmp`/`b.cond`/`b` and 16-byte aligned stack temporaries. -/
def compileStmt : Stmt → List Instr
  | .skip => []
  | .assign x e =>
    compileAExpr e ++
    [ .ldr64 (varReg x) SP 0#12,
      .addImm SP SP 16#12 0#1 ]
  | .seq s1 s2 => compileStmt s1 ++ compileStmt s2
  | .ite c t e =>
    let tCode := compileStmt t
    let eCode := compileStmt e
    let skipThen : Int := (tCode.length + 2 : Nat)
    let skipElse : Int := (eCode.length + 1 : Nat)
    compileBExprFalseBranch c skipThen ++
    tCode ++
    [ .b (BitVec.ofInt 26 skipElse) ] ++
    eCode
  | .loop c body =>
    let bodyCode := compileStmt body
    let skipBody : Int := (bodyCode.length + 2 : Nat)
    let condCode := compileBExprFalseBranch c skipBody
    let backOff : Int := -((condCode.length + bodyCode.length : Nat) : Int)
    condCode ++ bodyCode ++ [ .b (BitVec.ofInt 26 backOff) ]

/-- Compiles a complete Darwin AAPCS64 `int _main(void)` function returning `retVar` in `x0`. -/
def compileProg (s : Stmt) (retVar : Var) : List Instr :=
  -- Zero all locals X2..X9 so behavior matches `emptyEnv`
  [ .movz (varReg 0) 0#16 0#2,
    .movz (varReg 1) 0#16 0#2,
    .movz (varReg 2) 0#16 0#2,
    .movz (varReg 3) 0#16 0#2,
    .movz (varReg 4) 0#16 0#2,
    .movz (varReg 5) 0#16 0#2,
    .movz (varReg 6) 0#16 0#2,
    .movz (varReg 7) 0#16 0#2 ] ++
  compileStmt s ++
  [ .orrReg X0 XZR (varReg retVar),
    .ret X30 ]

/-- Builds a linkable ARM64 macOS Mach-O `MH_OBJECT` exporting `_main` for an `Imp` program. -/
def impMachOObject (s : Stmt) (retVar : Var) : ByteArray :=
  buildMachO64 ((compileProg s retVar).map encode)

/-! ### Concrete verified sample programs -/

/-- Iterative `sum(1..n)` using a `while` loop. Result is stored in local `1`. -/
def sumProg (n : UInt64) : Stmt :=
  let i : Var := 0
  let sum : Var := 1
  let lim : Var := 2
  .seq (.assign i (.const 1))
  (.seq (.assign sum (.const 0))
  (.seq (.assign lim (.add (.const n) (.const 1)))
  (.loop (.lt (.var i) (.var lim))
    (.seq (.assign sum (.add (.var sum) (.var i)))
          (.assign i (.add (.var i) (.const 1)))))))

/-- Iterative `fib(n)` using a `while` loop. Result is stored in local `0`. -/
def fibProg (n : UInt64) : Stmt :=
  let a : Var := 0
  let b : Var := 1
  let i : Var := 2
  let lim : Var := 3
  let tmp : Var := 4
  .seq (.assign a (.const 0))
  (.seq (.assign b (.const 1))
  (.seq (.assign i (.const 0))
  (.seq (.assign lim (.const n))
  (.loop (.lt (.var i) (.var lim))
    (.seq (.assign tmp (.add (.var a) (.var b)))
    (.seq (.assign a (.var b))
    (.seq (.assign b (.var tmp))
          (.assign i (.add (.var i) (.const 1))))))))))

/-- Conditional `max(a, b)` using `ite`. Result is stored in local `2`. -/
def maxProg (a b : UInt64) : Stmt :=
  let x : Var := 0
  let y : Var := 1
  let out : Var := 2
  .seq (.assign x (.const a))
  (.seq (.assign y (.const b))
  (.ite (.lt (.var x) (.var y))
        (.assign out (.var y))
        (.assign out (.var x))))

/-- Countdown equality loop checking `!=` and `while`. Result is stored in local `1`. -/
def countdownProg (n : UInt64) : Stmt :=
  let i : Var := 0
  let acc : Var := 1
  .seq (.assign i (.const n))
  (.seq (.assign acc (.const 0))
  (.loop (.ne (.var i) (.const 0))
    (.seq (.assign acc (.add (.var acc) (.const 3)))
          (.assign i (.sub (.var i) (.const 1))))))

/-! ### Formal Darwin ABI invariants & sanity theorems -/

/-- True iff `i` preserves 16-byte `SP` alignment (either leaves `SP` alone, or adds/subtracts a multiple of 16 to `SP`). -/
def preservesSPAlign16 : Instr → Bool
  | .addImm rd rn imm12 sh =>
    if rd == SP then
      rn == SP && ((imm12.toNat <<< (if sh == 1#1 then 12 else 0)) % 16 == 0)
    else true
  | .subImm rd rn imm12 sh =>
    if rd == SP then
      rn == SP && ((imm12.toNat <<< (if sh == 1#1 then 12 else 0)) % 16 == 0)
    else true
  | _ => true

theorem sp_aligned_exec (i : Instr) (s : State)
    (halign : s.sp.toNat % 16 = 0)
    (hi : preservesSPAlign16 i = true) :
    (exec i s).sp.toNat % 16 = 0 := by
  have himm : ∀ (imm12 : BitVec 12) (sh : BitVec 1),
      (imm12.toNat <<< (if sh = 1#1 then 12 else 0)) % 16 = 0 →
      (UInt64.ofNat imm12.toNat <<< (if sh == 1#1 then 12 else 0)).toNat % 16 = 0 := by
    intro imm12 sh hmod
    have hlt : imm12.toNat < 4096 := imm12.isLt
    by_cases h : sh = 1#1
    · subst h
      change (UInt64.ofNat imm12.toNat <<< (12 : UInt64)).toNat % 16 = 0
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat']
      simp
      omega
    · have hb : (sh == 1#1) = false := by simp [h]
      rw [hb]
      simp only [h, Bool.false_eq_true, ↓reduceIte, Nat.shiftLeft_zero] at hmod ⊢
      have hz : (UInt64.ofNat imm12.toNat <<< (0 : UInt64)) = UInt64.ofNat imm12.toNat := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_shiftLeft]; simp
      rw [hz, UInt64.toNat_ofNat']
      omega
  cases i with
  | addImm rd rn imm12 sh =>
    by_cases hrd : rd = SP
    · subst hrd
      simp [preservesSPAlign16] at hi
      rcases hi with ⟨hrn, hmod⟩
      subst hrn
      have hsh := himm imm12 sh hmod
      have hsp : (exec (.addImm SP SP imm12 sh) s).sp =
          s.sp + (UInt64.ofNat imm12.toNat <<< (if sh == 1#1 then 12 else 0)) := by
        simp [exec, State.setRegSP, State.getRegSP, SP]
      rw [hsp, UInt64.toNat_add]
      omega
    · have hne : rd.toNat ≠ 31 := fun heq => hrd (BitVec.eq_of_toNat_eq heq)
      simp only [exec, State.setRegSP, hne, ↓reduceIte, sp_setReg, halign]
  | subImm rd rn imm12 sh =>
    by_cases hrd : rd = SP
    · subst hrd
      simp [preservesSPAlign16] at hi
      rcases hi with ⟨hrn, hmod⟩
      subst hrn
      have hsh := himm imm12 sh hmod
      have hsp : (exec (.subImm SP SP imm12 sh) s).sp =
          s.sp - (UInt64.ofNat imm12.toNat <<< (if sh == 1#1 then 12 else 0)) := by
        simp [exec, State.setRegSP, State.getRegSP, SP]
      rw [hsp, UInt64.toNat_sub]
      omega
    · have hne : rd.toNat ≠ 31 := fun heq => hrd (BitVec.eq_of_toNat_eq heq)
      simp only [exec, State.setRegSP, hne, ↓reduceIte, sp_setReg, halign]
  | bCond _ _ | hvc _ =>
    simp only [exec]; split <;> exact halign
  | svc imm16 =>
    simp only [exec, execSvc]
    repeat (first | split | exact halign | (simp [halign]; done))
  | _ =>
    simp [exec, halign]

theorem sp_aligned_step (s : State)
    (halign : s.sp.toNat % 16 = 0)
    (hdec : ∀ (instr : Instr), decode (readU32 s.mem s.pc) = some instr → preservesSPAlign16 instr = true) :
    (step s).sp.toNat % 16 = 0 := by
  unfold step
  split
  · exact halign
  · split
    · next instr h => exact sp_aligned_exec instr s halign (hdec instr h)
    · exact halign

theorem sp_aligned_run (n : Nat) (s : State)
    (halign : s.sp.toNat % 16 = 0)
    (hinv : ∀ (st : State) (instr : Instr), decode (readU32 st.mem st.pc) = some instr → preservesSPAlign16 instr = true) :
    (run n s).sp.toNat % 16 = 0 := by
  induction n generalizing s with
  | zero => exact halign
  | succ n ih => exact ih (step s) (sp_aligned_step s halign (hinv s))

private theorem varReg_ne_X18 (v : Var) : varReg v ≠ X18 := by
  intro h; have := congrArg BitVec.toNat h; simp [varReg, X18] at this; omega

private theorem varReg_ne_X29 (v : Var) : varReg v ≠ X29 := by
  intro h; have := congrArg BitVec.toNat h; simp [varReg, X29] at this; omega

private theorem varReg_ne_X30 (v : Var) : varReg v ≠ X30 := by
  intro h; have := congrArg BitVec.toNat h; simp [varReg, X30] at this; omega

private theorem loadConst_no_uses (rd : Reg) (n : UInt64) (r : Reg) (hne : rd ≠ r) :
    ∀ i ∈ loadConst rd n, usesReg r i = false := by
  intro i hi
  simp only [loadConst, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> simp [usesReg, hne]

private theorem loadConst_sp_align16 (rd : Reg) (n : UInt64) :
    ∀ i ∈ loadConst rd n, preservesSPAlign16 i = true := by
  intro i hi
  simp only [loadConst, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

theorem compileAExpr_no_uses (e : AExpr) (r : Reg)
    (hr0 : r ≠ X0) (hr1 : r ≠ X1) (hrsp : r ≠ SP) (hrzr : r ≠ XZR)
    (hrv : ∀ v : Var, varReg v ≠ r) :
    ∀ i ∈ compileAExpr e, usesReg r i = false := by
  induction e with
  | const n =>
    intro i hi
    simp only [compileAExpr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hc | rfl | rfl
    · exact loadConst_no_uses X0 n r (Ne.symm hr0) i hc
    all_goals simp [usesReg, Ne.symm hr0, Ne.symm hrsp]
  | var x =>
    intro i hi
    simp only [compileAExpr, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;>
      simp [usesReg, Ne.symm hr0, Ne.symm hrsp, Ne.symm hrzr, hrv x]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro i hi
    simp only [compileAExpr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (ha | hb) | rfl | rfl | rfl | rfl | rfl
    · exact iha i ha
    · exact ihb i hb
    all_goals simp [usesReg, Ne.symm hr0, Ne.symm hr1, Ne.symm hrsp]

theorem compileAExpr_sp_align16 (e : AExpr) :
    ∀ i ∈ compileAExpr e, preservesSPAlign16 i = true := by
  induction e with
  | const n =>
    intro i hi
    simp only [compileAExpr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hc | rfl | rfl
    · exact loadConst_sp_align16 X0 n i hc
    all_goals decide
  | var x =>
    intro i hi
    simp only [compileAExpr, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    intro i hi
    simp only [compileAExpr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (ha | hb) | rfl | rfl | rfl | rfl | rfl
    · exact iha i ha
    · exact ihb i hb
    all_goals rfl

theorem compileBExpr_no_uses (c : BExpr) (skip : Int) (r : Reg)
    (hr0 : r ≠ X0) (hr1 : r ≠ X1) (hrsp : r ≠ SP) (hrzr : r ≠ XZR)
    (hrv : ∀ v : Var, varReg v ≠ r) :
    ∀ i ∈ compileBExprFalseBranch c skip, usesReg r i = false := by
  cases c with
  | lt a b | eq a b | ne a b =>
    intro i hi
    simp only [compileBExprFalseBranch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (ha | hb) | rfl | rfl | rfl | rfl | rfl
    · exact compileAExpr_no_uses a r hr0 hr1 hrsp hrzr hrv i ha
    · exact compileAExpr_no_uses b r hr0 hr1 hrsp hrzr hrv i hb
    all_goals simp [usesReg, Ne.symm hr0, Ne.symm hr1, Ne.symm hrsp]

theorem compileBExpr_sp_align16 (c : BExpr) (skip : Int) :
    ∀ i ∈ compileBExprFalseBranch c skip, preservesSPAlign16 i = true := by
  cases c with
  | lt a b | eq a b | ne a b =>
    intro i hi
    simp only [compileBExprFalseBranch, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (ha | hb) | rfl | rfl | rfl | rfl | rfl
    · exact compileAExpr_sp_align16 a i ha
    · exact compileAExpr_sp_align16 b i hb
    all_goals rfl

theorem compileStmt_no_uses (s : Stmt) (r : Reg)
    (hr0 : r ≠ X0) (hr1 : r ≠ X1) (hrsp : r ≠ SP) (hrzr : r ≠ XZR)
    (hrv : ∀ v : Var, varReg v ≠ r) :
    ∀ i ∈ compileStmt s, usesReg r i = false := by
  induction s with
  | skip => simp [compileStmt]
  | assign x e =>
    intro i hi
    simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with he | rfl | rfl
    · exact compileAExpr_no_uses e r hr0 hr1 hrsp hrzr hrv i he
    all_goals simp [usesReg, hrv x, Ne.symm hrsp]
  | seq s1 s2 ih1 ih2 =>
    intro i hi
    simp only [compileStmt, List.mem_append] at hi
    exact hi.elim (ih1 i) (ih2 i)
  | ite c t e iht ihe =>
    intro i hi
    simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((hc | ht) | rfl) | he
    · exact compileBExpr_no_uses c _ r hr0 hr1 hrsp hrzr hrv i hc
    · exact iht i ht
    · rfl
    · exact ihe i he
  | loop c body ihb =>
    intro i hi
    simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (hc | hb) | rfl
    · exact compileBExpr_no_uses c _ r hr0 hr1 hrsp hrzr hrv i hc
    · exact ihb i hb
    · rfl

theorem compileStmt_sp_align16 (s : Stmt) :
    ∀ i ∈ compileStmt s, preservesSPAlign16 i = true := by
  induction s with
  | skip => simp [compileStmt]
  | assign x e =>
    intro i hi
    simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with he | rfl | rfl
    · exact compileAExpr_sp_align16 e i he
    all_goals rfl
  | seq s1 s2 ih1 ih2 =>
    intro i hi
    simp only [compileStmt, List.mem_append] at hi
    exact hi.elim (ih1 i) (ih2 i)
  | ite c t e iht ihe =>
    intro i hi
    simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((hc | ht) | rfl) | he
    · exact compileBExpr_sp_align16 c _ i hc
    · exact iht i ht
    · rfl
    · exact ihe i he
  | loop c body ihb =>
    intro i hi
    simp only [compileStmt, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (hc | hb) | rfl
    · exact compileBExpr_sp_align16 c _ i hc
    · exact ihb i hb
    · rfl

theorem compileProg_decode_encode (s : Stmt) (retVar : Var) :
    ∀ i ∈ compileProg s retVar, decode (encode i) = some i :=
  fun i _ => decode_encode i

theorem compileProg_no_x18 (s : Stmt) (retVar : Var) :
    ∀ i ∈ compileProg s retVar, usesReg X18 i = false := by
  intro i hi
  simp only [compileProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (hinit | hbody) | (rfl | rfl)
  · rcases hinit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact compileStmt_no_uses s X18 (by decide) (by decide) (by decide) (by decide) varReg_ne_X18 i hbody
  · simp [usesReg, varReg_ne_X18]; exact ⟨by decide, by decide⟩
  · decide

theorem compileProg_preserves_fp_lr (s : Stmt) (retVar : Var) :
    ∀ i ∈ compileProg s retVar, writesReg X29 i = false ∧ writesReg X30 i = false := by
  intro i hi
  have hwrites_of_uses : ∀ r, usesReg r i = false → writesReg r i = false := by
    intro r hu; cases i <;> simp_all [usesReg, writesReg]
  simp only [compileProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (hinit | hbody) | (rfl | rfl)
  · rcases hinit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact ⟨hwrites_of_uses X29 (compileStmt_no_uses s X29 (by decide) (by decide) (by decide) (by decide) varReg_ne_X29 i hbody),
           hwrites_of_uses X30 (compileStmt_no_uses s X30 (by decide) (by decide) (by decide) (by decide) varReg_ne_X30 i hbody)⟩
  · exact ⟨by simp [writesReg]; decide, by simp [writesReg]; decide⟩
  · exact ⟨by decide, by decide⟩

theorem compileProg_sp_align16 (s : Stmt) (retVar : Var) :
    ∀ i ∈ compileProg s retVar, preservesSPAlign16 i = true := by
  intro i hi
  simp only [compileProg, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with (hinit | hbody) | (rfl | rfl)
  · rcases hinit with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · exact compileStmt_sp_align16 s i hbody
  · rfl
  · rfl

theorem impMachO_magic (s : Stmt) (retVar : Var) :
    (buildMachO64Bytes ((compileProg s retVar).map encode)).take 4 = [0xcf, 0xfa, 0xed, 0xfe] :=
  buildMachO64_magic _

theorem impMachO_instr_preserved (s : Stmt) (retVar : Var) (k : Nat)
    (hk : k < (compileProg s retVar).length) :
    ((buildMachO64Bytes ((compileProg s retVar).map encode)).drop (MACHO_CODE_OFFSET + 4 * k)).take 4 =
      u32LE (encode (compileProg s retVar)[k]) :=
  buildMachO64_instr_preserved (compileProg s retVar) k hk

/-! ### Verified sample evaluations -/

local macro "eval_imp" : tactic =>
  `(tactic| (simp [evalProg, sumProg, fibProg, maxProg, countdownProg,
                   Stmt.eval, AExpr.eval, BExpr.eval, Env.set, emptyEnv];
             all_goals decide))

theorem sumProg_10_eval : evalProg (sumProg 10) 1 100 = some 55 := by eval_imp
theorem sumProg_20_eval : evalProg (sumProg 20) 1 100 = some 210 := by eval_imp
theorem fibProg_10_eval : evalProg (fibProg 10) 0 100 = some 55 := by eval_imp
theorem fibProg_12_eval : evalProg (fibProg 12) 0 100 = some 144 := by eval_imp
theorem maxProg_eval : evalProg (maxProg 17 42) 2 100 = some 42 := by eval_imp
theorem countdownProg_eval : evalProg (countdownProg 10) 1 100 = some 30 := by eval_imp

#print axioms sp_aligned_run
#print axioms compileProg_no_x18
#print axioms compileProg_preserves_fp_lr
#print axioms compileProg_sp_align16
#print axioms impMachO_instr_preserved
#print axioms fibProg_10_eval

end Arm64.Imp
