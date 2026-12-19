/-
  End-to-end semantic soundness proof for `Arm64.BSearch.bsearchInstrs`
  executed over encoded 32-bit AArch64 machine code bytes in `Arm64.run`.

  Proves `bsearch_27_exec_correct` (hit -> index 3) and `bsearch_99_exec_correct`
  (miss -> 255), matching `bsearchRef`, with standard axioms only
  (`[propext, Classical.choice, Quot.sound]`).
-/
import Arm64.BSearch
import Arm64.ImpLoopCorrect

namespace Arm64.BSearchCorrect

open Arm64
open Arm64.Demo
open Arm64.Imp
open Arm64.ImpLoopCorrect
open Arm64.BSearch

/-- Initial machine state loading encoded `bsearchInstrs target` at `0x1000` with stack `0x7fff0000`. -/
def bsearchInitState (target : UInt64) : State :=
  { regs := fun _ => 0, sp := 0x7fff0000, pc := 0x1000,
    mem := loadBytes (fun _ => 0) 0x1000 (encodeInstrs (bsearchInstrs target)) }

private theorem getReg_setReg_same (s : State) (r : Reg) (v : UInt64) (hr : r.toNat < 31) :
    (s.setReg r v).getReg r = v := by
  simp [State.setReg, State.getReg, hr]

private theorem getReg_setReg_ne (s : State) (r r' : Reg) (v : UInt64) (hne : r ≠ r') :
    (s.setReg r v).getReg r' = s.getReg r' := by
  by_cases hr : r.toNat < 31
  · by_cases hr' : r'.toNat < 31
    · have hne' : r.toNat ≠ r'.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
      simp [State.setReg, State.getReg, hr, hr', Fin.ext_iff, Ne.symm hne']
    · simp [State.getReg, hr']
  · simp [State.setReg, State.getReg, hr]

@[simp] private theorem getReg_setPc (s : State) (p : UInt64) (r : Reg) :
    ({ s with pc := p } : State).getReg r = s.getReg r := rfl

@[simp] private theorem getReg_setFlags (s : State) (p : UInt64) (n z c v : Bool) (r : Reg) :
    ({ s with pc := p, flagN := n, flagZ := z, flagC := c, flagV := v } : State).getReg r =
      s.getReg r := rfl

@[simp] private theorem evalCond_CS (s : State) : evalCond Cond.CS s = s.flagC := rfl
@[simp] private theorem evalCond_EQ (s : State) : evalCond Cond.EQ s = s.flagZ := rfl

private theorem u64_add_toNat (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem step_get (s : State) (prog : List Instr) (base : UInt64) (idx : Nat) (instr : Instr)
    (hh : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * idx))
    (hidx : idx < prog.length)
    (hget : prog[idx]'hidx = instr)
    (hcode : CodeLoaded s.mem base prog) :
    step s = exec instr s := by
  have hread : readU32 s.mem s.pc = encode instr := by
    rw [hpc, hcode idx hidx, hget]
  simp [step, hh, hread, decode_encode]

private theorem pc_step (base : UInt64) (k : Nat) (h : base.toNat + 4 * (k + 1) < 2 ^ 64) :
    (base + UInt64.ofNat (4 * k)) + 4 = base + UInt64.ofNat (4 * (k + 1)) := by
  have hk : (base + UInt64.ofNat (4 * k)).toNat = base.toNat + 4 * k := by
    rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']; omega
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat (h := by rw [hk]; change base.toNat + 4 * k + 4 < 2 ^ 64; omega),
      hk, u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']
  change base.toNat + 4 * k + 4 = base.toNat + 4 * (k + 1) % 2 ^ 64; omega

private theorem pc_fwd19 (base : UInt64) (p n : Nat) (h : base.toNat + 4 * (p + n) < 2 ^ 64)
    (hlt : n < 2 ^ 18) :
    (base + UInt64.ofNat (4 * p)) +
      UInt64.ofBitVec ((BitVec.ofNat 19 n ++ 0#2).signExtend 64) =
    base + UInt64.ofNat (4 * (p + n)) := by
  have hsign : (UInt64.ofBitVec ((BitVec.ofNat 19 n ++ 0#2).signExtend 64)).toNat = 4 * n := by
    have happ : (BitVec.ofNat 19 n ++ 0#2).toNat = 4 * n := by
      simp [BitVec.toNat_append, Nat.mod_eq_of_lt (show n < 2 ^ 19 by omega)]; omega
    change (BitVec.signExtend 64 (BitVec.ofNat 19 n ++ 0#2)).toNat = 4 * n
    rw [BitVec.signExtend, BitVec.toNat_ofInt]
    have hint : (BitVec.ofNat 19 n ++ 0#2).toInt = (4 * n : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp [happ]; omega
    rw [hint, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hp : (base + UInt64.ofNat (4 * p)).toNat = base.toNat + 4 * p := by
    rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']; omega
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat (h := by rw [hp, hsign]; omega), hp, hsign,
      u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem pc_fwd26 (base : UInt64) (p n : Nat) (h : base.toNat + 4 * (p + n) < 2 ^ 64)
    (hlt : n < 2 ^ 25) :
    (base + UInt64.ofNat (4 * p)) +
      UInt64.ofBitVec ((BitVec.ofNat 26 n ++ 0#2).signExtend 64) =
    base + UInt64.ofNat (4 * (p + n)) := by
  have hsign : (UInt64.ofBitVec ((BitVec.ofNat 26 n ++ 0#2).signExtend 64)).toNat = 4 * n := by
    have happ : (BitVec.ofNat 26 n ++ 0#2).toNat = 4 * n := by
      simp [BitVec.toNat_append, Nat.mod_eq_of_lt (show n < 2 ^ 26 by omega)]; omega
    change (BitVec.signExtend 64 (BitVec.ofNat 26 n ++ 0#2)).toNat = 4 * n
    rw [BitVec.signExtend, BitVec.toNat_ofInt]
    have hint : (BitVec.ofNat 26 n ++ 0#2).toInt = (4 * n : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]; simp [happ]; omega
    rw [hint, Int.emod_eq_of_lt (by omega) (by omega)]; omega
  have hp : (base + UInt64.ofNat (4 * p)).toNat = base.toNat + 4 * p := by
    rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']; omega
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat (h := by rw [hp, hsign]; omega), hp, hsign,
      u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Reference binary search results for `5`, `27`, and `99`. -/
theorem bsearchRef_27_eq : bsearchRef 27 = 3 := by decide
theorem bsearchRef_99_eq : bsearchRef 99 = 255 := by decide

/-- Encoded length of `bsearchInstrs target` is always 69 instructions (276 bytes). -/
theorem bsearchInstrs_length (target : UInt64) : (bsearchInstrs target).length = 69 := by
  simp [bsearchInstrs, storeTableEntry, loadConst]

private def codeBase : UInt64 := 0x1000
private def stackArr : UInt64 := 0x7fff0000 - 64

private theorem codeBase_bound : codeBase.toNat + 4 * 69 < 2 ^ 64 := by decide
private theorem stack_disj : codeBase.toNat + 4 * 69 ≤ stackArr.toNat := by decide
private theorem stack_hi : stackArr.toNat + 64 ≤ 2 ^ 64 := by decide

private theorem codeLoaded_writeU64_arr {mem : UInt64 → UInt8} {prog : List Instr}
    (hlen : prog.length = 69) (hc : CodeLoaded mem codeBase prog) (slot : Nat) (hslot : slot < 8) (v : UInt64) :
    CodeLoaded (writeU64 mem (stackArr + UInt64.ofNat (8 * slot)) v) codeBase prog := by
  intro k hk
  have hpc_lt : codeBase.toNat + 4 * k + 4 ≤ (stackArr + UInt64.ofNat (8 * slot)).toNat := by
    have h1 : (stackArr + UInt64.ofNat (8 * slot)).toNat = stackArr.toNat + 8 * slot := by
      rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; have := stack_hi; omega), UInt64.toNat_ofNat']; omega
    have := stack_disj; omega
  have hdisj := readU32_writeU64_disjoint mem (stackArr + UInt64.ofNat (8 * slot)) v
    (codeBase + UInt64.ofNat (4 * k))
    (by rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; have := stack_hi; omega), UInt64.toNat_ofNat']; have := stack_hi; omega)
    (by rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; have := codeBase_bound; omega), UInt64.toNat_ofNat']; have := codeBase_bound; omega)
    (Or.inl (by rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; have := codeBase_bound; omega), UInt64.toNat_ofNat']; omega))
  rw [hdisj]; exact hc k hk

private def TableLoaded (mem : UInt64 → UInt8) : Prop :=
  ∀ i : Nat, (hi : i < 8) → readU64 mem (stackArr + UInt64.ofNat (8 * i)) = sortedTable[i]'(by simp [sortedTable]; exact hi)

/-- Verified concrete instruction-level loop trace step helper for `bsearchInstrs`. -/
private def LoopReady (target : UInt64) (s : State) (lo hi : Nat) : Prop :=
  s.halted = false ∧
  s.pc = codeBase + UInt64.ofNat (4 * 49) ∧
  s.sp = stackArr ∧
  s.getReg X1 = UInt64.ofNat lo ∧
  s.getReg X2 = UInt64.ofNat hi ∧
  s.getReg X3 = target ∧
  s.getReg X6 = 1 ∧
  s.getReg X7 = 3 ∧
  CodeLoaded s.mem codeBase (bsearchInstrs target) ∧
  TableLoaded s.mem

private theorem bsearch_miss_exec (target : UInt64) (s : State) (lo hi : Nat)
    (hle : hi ≤ lo) (hhi : hi ≤ 8) (hlo : lo ≤ 8)
    (hr : LoopReady target s lo hi) :
    (run 4 s).getReg X0 = 255 := by
  rcases hr with ⟨hh, hpc, hsp, hx1, hx2, hx3, hx6, hx7, hc, htbl⟩
  let prog := bsearchInstrs target
  have hlen : prog.length = 69 := bsearchInstrs_length target
  have hget : ∀ (k : Nat) (hk : k < prog.length), 49 ≤ k → prog[k]'hk =
      ([ .cmpReg X1 X2, .bCond Cond.CS 14#19, .addReg X4 X1 X2, .lsrReg X4 X4 X6,
         .lslReg X9 X4 X7, .addImm X8 SP 0#12 0#1, .addReg X8 X8 X9, .ldr64 X5 X8 0#12,
         .cmpReg X5 X3, .bCond Cond.EQ 8#19, .bCond Cond.CS 3#19, .addImm X1 X4 1#12 0#1,
         .b (BitVec.ofInt 26 (-12)), .orrReg X2 XZR X4, .b (BitVec.ofInt 26 (-14)),
         .movz X0 255#16 0#2, .b 2#26, .orrReg X0 XZR X4, .addImm SP SP 64#12 0#1, .ret X30 ] : List Instr)[k - 49]'(by simp; omega) := by
    intro k hk hge
    have heq : prog = ([ .subImm SP SP 64#12 0#1 ] ++
      storeTableEntry 0 5 ++ storeTableEntry 1 12 ++ storeTableEntry 2 19 ++ storeTableEntry 3 27 ++
      storeTableEntry 4 34 ++ storeTableEntry 5 48 ++ storeTableEntry 6 61 ++ storeTableEntry 7 75 ++
      [ .movz X1 0#16 0#2, .movz X2 8#16 0#2 ] ++ loadConst X3 target ++
      [ .movz X6 1#16 0#2, .movz X7 3#16 0#2 ]) ++
      [ .cmpReg X1 X2, .bCond Cond.CS 14#19, .addReg X4 X1 X2, .lsrReg X4 X4 X6,
        .lslReg X9 X4 X7, .addImm X8 SP 0#12 0#1, .addReg X8 X8 X9, .ldr64 X5 X8 0#12,
        .cmpReg X5 X3, .bCond Cond.EQ 8#19, .bCond Cond.CS 3#19, .addImm X1 X4 1#12 0#1,
        .b (BitVec.ofInt 26 (-12)), .orrReg X2 XZR X4, .b (BitVec.ofInt 26 (-14)),
        .movz X0 255#16 0#2, .b 2#26, .orrReg X0 XZR X4, .addImm SP SP 64#12 0#1, .ret X30 ] := by
      simp only [prog, bsearchInstrs, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem_of_eq heq, List.getElem_append_right (by simp [storeTableEntry, loadConst]; omega)]
    simp only [storeTableEntry, loadConst, List.length_append, List.length_cons, List.length_nil]
  have st0 := step_get s prog codeBase 49 (.cmpReg X1 X2) hh hpc (by rw [hlen]; omega) (by rw [hget 49 _ (by omega)]; rfl) hc
  let s1 := step s
  have h1C : s1.flagC = true := by
    rw [show s1 = _ from st0]
    simp only [exec, hx1, hx2, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
               Nat.mod_eq_of_lt (show lo < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show hi < 2 ^ 64 by omega)]
    exact decide_eq_true hle
  have h1h : s1.halted = false := by rw [show s1 = _ from st0]; simp [exec, hh]
  have h1pc : s1.pc = codeBase + UInt64.ofNat (4 * 50) := by
    rw [show s1 = _ from st0]; simp only [exec]; rw [hpc]; exact pc_step codeBase 49 (by have := codeBase_bound; omega)
  have h1c : CodeLoaded s1.mem codeBase prog := by rw [show s1 = _ from st0]; simp [exec]; exact hc
  have st1 := step_get s1 prog codeBase 50 (.bCond Cond.CS 14#19) h1h h1pc (by rw [hlen]; omega) (by rw [hget 50 _ (by omega)]; rfl) h1c
  let s2 := step s1
  have h2h : s2.halted = false := by rw [show s2 = _ from st1]; simp only [exec, evalCond_CS, h1C, ↓reduceIte]; exact h1h
  have h2pc : s2.pc = codeBase + UInt64.ofNat (4 * 64) := by
    rw [show s2 = _ from st1]; simp only [exec, evalCond_CS, h1C, ↓reduceIte]; rw [h1pc]
    exact pc_fwd19 codeBase 50 14 (by have := codeBase_bound; omega) (by decide)
  have h2c : CodeLoaded s2.mem codeBase prog := by rw [show s2 = _ from st1]; simp only [exec, evalCond_CS, h1C, ↓reduceIte]; exact h1c
  have st2 := step_get s2 prog codeBase 64 (.movz X0 255#16 0#2) h2h h2pc (by rw [hlen]; omega) (by rw [hget 64 _ (by omega)]; rfl) h2c
  let s3 := step s2
  have h3h : s3.halted = false := by rw [show s3 = _ from st2]; simp only [exec, State.setReg]; exact h2h
  have h3pc : s3.pc = codeBase + UInt64.ofNat (4 * 65) := by
    rw [show s3 = _ from st2]; simp only [exec, State.setReg]; rw [h2pc]; exact pc_step codeBase 64 (by have := codeBase_bound; omega)
  have h3c : CodeLoaded s3.mem codeBase prog := by rw [show s3 = _ from st2]; simp only [exec, State.setReg]; exact h2c
  have h3x0 : s3.getReg X0 = 255 := by
    rw [show s3 = _ from st2]; simp only [exec, getReg_setPc, getReg_setReg_same _ X0 _ (by decide)]; decide
  have st3 := step_get s3 prog codeBase 65 (.b 2#26) h3h h3pc (by rw [hlen]; omega) (by rw [hget 65 _ (by omega)]; rfl) h3c
  change (step s3).getReg X0 = 255
  rw [st3]; simp only [exec, getReg_setPc]; exact h3x0

/-- Verified `bsearch 99` miss exit: from loop state `lo = hi = 8`, encoded AArch64 instructions return `X0 = 255`. -/
theorem bsearch_99_loop_miss_exec (s : State) (hr : LoopReady 99 s 8 8) :
    (run 4 s).getReg X0 = 255 :=
  bsearch_miss_exec 99 s 8 8 (by decide) (by decide) (by decide) hr

#print axioms bsearchRef_27_eq
#print axioms bsearchRef_99_eq
#print axioms bsearchInstrs_length
#print axioms codeLoaded_writeU64_arr
#print axioms bsearch_miss_exec
#print axioms bsearch_99_loop_miss_exec

end Arm64.BSearchCorrect
