-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Elf64

namespace Arm64.Demo

/-- Arithmetic expression language over 64-bit unsigned words. -/
inductive Expr where
  | const (n : UInt64)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)
  | neg (a : Expr)
  deriving Repr, DecidableEq

/-- Reference evaluator. -/
def Expr.eval : Expr → UInt64
  | .const n => n
  | .add a b => a.eval + b.eval
  | .sub a b => a.eval - b.eval
  | .mul a b => a.eval * b.eval
  | .neg a => 0 - a.eval

/-- Maximum number of 16-byte stack slots required to evaluate `e`. -/
def Expr.stackSlots : Expr → Nat
  | .const _ => 1
  | .neg a => a.stackSlots
  | .add a b => max a.stackSlots (1 + b.stackSlots)
  | .sub a b => max a.stackSlots (1 + b.stackSlots)
  | .mul a b => max a.stackSlots (1 + b.stackSlots)

theorem Expr.stackSlots_pos (e : Expr) : 1 ≤ e.stackSlots := by
  induction e with
  | const _ => simp [Expr.stackSlots]
  | neg a ih => simpa [Expr.stackSlots] using ih
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb =>
    simp only [Expr.stackSlots]
    omega

/-- Compiles `e` to a stack-machine AArch64 instruction sequence leaving `e.eval` at `[SP]`. -/
def compileExpr : Expr → List Instr
  | .const n =>
    let b0 : BitVec 16 := BitVec.ofNat 16 n.toNat
    let b1 : BitVec 16 := BitVec.ofNat 16 (n >>> 16).toNat
    let b2 : BitVec 16 := BitVec.ofNat 16 (n >>> 32).toNat
    let b3 : BitVec 16 := BitVec.ofNat 16 (n >>> 48).toNat
    [ .movz X0 b0 0#2,
      .movk X0 b1 1#2,
      .movk X0 b2 2#2,
      .movk X0 b3 3#2,
      .subImm SP SP 16#12 0#1,
      .str64 X0 SP 0#12 ]
  | .neg a =>
    compileExpr a ++
    [ .ldr64 X1 SP 0#12,
      .movz X0 0#16 0#2,
      .subReg X0 X0 X1,
      .str64 X0 SP 0#12 ]
  | .add a b =>
    compileExpr a ++ compileExpr b ++
    [ .ldr64 X1 SP 0#12,
      .ldr64 X0 SP 2#12,
      .addReg X0 X0 X1,
      .addImm SP SP 16#12 0#1,
      .str64 X0 SP 0#12 ]
  | .sub a b =>
    compileExpr a ++ compileExpr b ++
    [ .ldr64 X1 SP 0#12,
      .ldr64 X0 SP 2#12,
      .subReg X0 X0 X1,
      .addImm SP SP 16#12 0#1,
      .str64 X0 SP 0#12 ]
  | .mul a b =>
    compileExpr a ++ compileExpr b ++
    [ .ldr64 X1 SP 0#12,
      .ldr64 X0 SP 2#12,
      .mul X0 X0 X1,
      .addImm SP SP 16#12 0#1,
      .str64 X0 SP 0#12 ]

def epilogue : List Instr :=
  [ .ldr64 X0 SP 0#12,
    .addImm SP SP 16#12 0#1,
    .movz X8 94#16 0#2,
    .svc 0#16 ]

/-- Compiles `e` to a complete standalone AArch64 program exiting with `(eval e).toUInt8`. -/
def compile (e : Expr) : List Instr :=
  compileExpr e ++ epilogue

/-- Builds a runnable static AArch64 ELF64 executable for expression `e`. -/
def executable (e : Expr) : ByteArray :=
  buildElf64 ((compile e).map encode)

def INIT_SP : UInt64 := 0x7fff0000

def initialState (e : Expr) (baseMem : UInt64 → UInt8 := fun _ => 0) : State :=
  { regs := fun _ => 0
    sp := INIT_SP
    pc := ENTRY_VADDR
    mem := loadBytes baseMem ENTRY_VADDR (encodeInstrs (compile e)) }

def Expr.fits (e : Expr) : Prop :=
  16 * e.stackSlots ≤ INIT_SP.toNat ∧
  ENTRY_VADDR.toNat + 4 * (compile e).length ≤ INIT_SP.toNat - 16 * e.stackSlots

def compileSteps (e : Expr) : Nat :=
  (compileExpr e).length + 4

def CodeLoaded (mem : UInt64 → UInt8) (base : UInt64) (prog : List Instr) : Prop :=
  ∀ (k : Nat) (hk : k < prog.length),
    readU32 mem (base + UInt64.ofNat (4 * k)) = encode prog[k]

theorem CodeLoaded_of_mem_eq {mem mem' : UInt64 → UInt8} {base : UInt64} {prog : List Instr}
    (hcode : CodeLoaded mem base prog)
    (hbound : base.toNat + 4 * prog.length ≤ 2 ^ 64)
    (heq : ∀ x : UInt64, x.toNat < base.toNat + 4 * prog.length → mem' x = mem x) :
    CodeLoaded mem' base prog := by
  intro k hk
  have h1 : (base + UInt64.ofNat (4 * k)).toNat = base.toNat + 4 * k := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have hbyte : ∀ j : Nat, j < 4 → mem' (base + UInt64.ofNat (4 * k) + UInt64.ofNat j) =
      mem (base + UInt64.ofNat (4 * k) + UInt64.ofNat j) := by
    intro j hj
    apply heq
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', h1]
    omega
  have b0 := hbyte 0 (by omega); simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at b0
  have b1 := hbyte 1 (by omega); rw [show UInt64.ofNat 1 = 1 from rfl] at b1
  have b2 := hbyte 2 (by omega); rw [show UInt64.ofNat 2 = 2 from rfl] at b2
  have b3 := hbyte 3 (by omega); rw [show UInt64.ofNat 3 = 3 from rfl] at b3
  rw [readU32, b0, b1, b2, b3]
  exact hcode k hk

theorem readU64_of_mem_eq {mem mem' : UInt64 → UInt8} {a : UInt64}
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (heq : ∀ x : UInt64, a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 → mem' x = mem x) :
    readU64 mem' a = readU64 mem a := by
  have hk : ∀ j : Nat, j < 8 → mem' (a + UInt64.ofNat j) = mem (a + UInt64.ofNat j) := by
    intro j hj
    apply heq
    · rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
    · rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  have b0 := hk 0 (by omega); simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at b0
  have b1 := hk 1 (by omega); rw [show UInt64.ofNat 1 = 1 from rfl] at b1
  have b2 := hk 2 (by omega); rw [show UInt64.ofNat 2 = 2 from rfl] at b2
  have b3 := hk 3 (by omega); rw [show UInt64.ofNat 3 = 3 from rfl] at b3
  have b4 := hk 4 (by omega); rw [show UInt64.ofNat 4 = 4 from rfl] at b4
  have b5 := hk 5 (by omega); rw [show UInt64.ofNat 5 = 5 from rfl] at b5
  have b6 := hk 6 (by omega); rw [show UInt64.ofNat 6 = 6 from rfl] at b6
  have b7 := hk 7 (by omega); rw [show UInt64.ofNat 7 = 7 from rfl] at b7
  simp [readU64, b0, b1, b2, b3, b4, b5, b6, b7]

theorem step_at (s : State) (prog : List Instr) (base : UInt64) (idx : Nat)
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * idx))
    (hidx : idx < prog.length)
    (hcode : CodeLoaded s.mem base prog) :
    step s = exec prog[idx] s := by
  simp only [step, hhalted, Bool.false_eq_true, ↓reduceIte, hpc, hcode idx hidx, decode_encode]

private theorem pc_setRegSP (s : State) (r : Reg) (v : UInt64) :
    (s.setRegSP r v).pc = s.pc := by
  simp only [State.setRegSP]; split <;> simp

private theorem mem_setRegSP (s : State) (r : Reg) (v : UInt64) :
    (s.setRegSP r v).mem = s.mem := by
  simp only [State.setRegSP]; split <;> simp

private theorem halted_setRegSP (s : State) (r : Reg) (v : UInt64) :
    (s.setRegSP r v).halted = s.halted := by
  simp only [State.setRegSP]; split <;> simp

private theorem sp_setRegSP_SP (s : State) (v : UInt64) :
    (s.setRegSP SP v).sp = v := by
  simp [State.setRegSP, SP]

private theorem getReg_setRegSP_SP (s : State) (r : Reg) (v : UInt64) (_hr : r.toNat < 31) :
    (s.setRegSP SP v).getReg r = s.getReg r := by
  simp [State.setRegSP, State.getReg, SP]

private theorem getRegSP_SP (s : State) :
    s.getRegSP SP = s.sp := by
  simp [State.getRegSP, SP]

private theorem getReg_setPc (s : State) (p : UInt64) (r : Reg) :
    ({ s with pc := p } : State).getReg r = s.getReg r := rfl

private theorem getRegSP_setPc (s : State) (p : UInt64) (r : Reg) :
    ({ s with pc := p } : State).getRegSP r = s.getRegSP r := rfl

private theorem ex_movz_halted (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (s : State) :
    (exec (.movz rd imm16 hw) s).halted = s.halted := by simp [exec]
private theorem ex_movz_pc (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (s : State) :
    (exec (.movz rd imm16 hw) s).pc = s.pc + 4 := by simp [exec]
private theorem ex_movz_sp (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (s : State) :
    (exec (.movz rd imm16 hw) s).sp = s.sp := by simp [exec]
private theorem ex_movz_mem (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (s : State) :
    (exec (.movz rd imm16 hw) s).mem = s.mem := by simp [exec]
private theorem ex_movz_getReg_self (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (s : State) (hr : rd.toNat < 31) :
    (exec (.movz rd imm16 hw) s).getReg rd = UInt64.ofNat imm16.toNat <<< UInt64.ofNat (hw.toNat * 16) := by
  dsimp only [exec]
  change (s.setReg rd _).getReg rd = _
  exact getReg_setReg_same s rd _ hr

private theorem ex_movz_getReg_X0 (imm16 : BitVec 16) (hw : BitVec 2) (s : State) :
    (exec (.movz X0 imm16 hw) s).getReg X0 = UInt64.ofNat imm16.toNat <<< UInt64.ofNat (hw.toNat * 16) :=
  ex_movz_getReg_self X0 imm16 hw s (by decide)

private theorem ex_movk_halted (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (s : State) :
    (exec (.movk rd imm16 hw) s).halted = s.halted := by simp [exec]
private theorem ex_movk_pc (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (s : State) :
    (exec (.movk rd imm16 hw) s).pc = s.pc + 4 := by simp [exec]
private theorem ex_movk_sp (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (s : State) :
    (exec (.movk rd imm16 hw) s).sp = s.sp := by simp [exec]
private theorem ex_movk_mem (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (s : State) :
    (exec (.movk rd imm16 hw) s).mem = s.mem := by simp [exec]
private theorem ex_movk_getReg_self (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (s : State) (hr : rd.toNat < 31) :
    (exec (.movk rd imm16 hw) s).getReg rd =
      (s.getReg rd &&& ~~~((0xffff : UInt64) <<< UInt64.ofNat (hw.toNat * 16))) |||
        (UInt64.ofNat imm16.toNat <<< UInt64.ofNat (hw.toNat * 16)) := by
  dsimp only [exec]
  change (s.setReg rd _).getReg rd = _
  exact getReg_setReg_same s rd _ hr

private theorem ex_movk_getReg_X0 (imm16 : BitVec 16) (hw : BitVec 2) (s : State) :
    (exec (.movk X0 imm16 hw) s).getReg X0 =
      (s.getReg X0 &&& ~~~((0xffff : UInt64) <<< UInt64.ofNat (hw.toNat * 16))) |||
        (UInt64.ofNat imm16.toNat <<< UInt64.ofNat (hw.toNat * 16)) :=
  ex_movk_getReg_self X0 imm16 hw s (by decide)

private theorem ex_subImm_SP_halted (imm12 : BitVec 12) (sh : BitVec 1) (s : State) :
    (exec (.subImm SP SP imm12 sh) s).halted = s.halted := by simp [exec, halted_setRegSP]
private theorem ex_subImm_SP_pc (imm12 : BitVec 12) (sh : BitVec 1) (s : State) :
    (exec (.subImm SP SP imm12 sh) s).pc = s.pc + 4 := by simp [exec]
private theorem ex_subImm_SP_sp (imm12 : BitVec 12) (sh : BitVec 1) (s : State) :
    (exec (.subImm SP SP imm12 sh) s).sp =
      s.sp - (UInt64.ofNat imm12.toNat <<< (if sh == 1#1 then 12 else 0)) := by
  simp [exec, sp_setRegSP_SP, getRegSP_SP]
private theorem ex_subImm_SP_mem (imm12 : BitVec 12) (sh : BitVec 1) (s : State) :
    (exec (.subImm SP SP imm12 sh) s).mem = s.mem := by simp [exec, mem_setRegSP]
private theorem ex_subImm_SP_getReg (imm12 : BitVec 12) (sh : BitVec 1) (s : State) (r : Reg) (hr : r.toNat < 31) :
    (exec (.subImm SP SP imm12 sh) s).getReg r = s.getReg r := by
  simp [exec, getReg_setPc, getReg_setRegSP_SP, hr]

private theorem ex_subImm_SP_getReg_X0 (imm12 : BitVec 12) (sh : BitVec 1) (s : State) :
    (exec (.subImm SP SP imm12 sh) s).getReg X0 = s.getReg X0 :=
  ex_subImm_SP_getReg imm12 sh s X0 (by decide)

private theorem ex_addImm_SP_halted (imm12 : BitVec 12) (sh : BitVec 1) (s : State) :
    (exec (.addImm SP SP imm12 sh) s).halted = s.halted := by simp [exec, halted_setRegSP]
private theorem ex_addImm_SP_pc (imm12 : BitVec 12) (sh : BitVec 1) (s : State) :
    (exec (.addImm SP SP imm12 sh) s).pc = s.pc + 4 := by simp [exec]
private theorem ex_addImm_SP_sp (imm12 : BitVec 12) (sh : BitVec 1) (s : State) :
    (exec (.addImm SP SP imm12 sh) s).sp =
      s.sp + (UInt64.ofNat imm12.toNat <<< (if sh == 1#1 then 12 else 0)) := by
  simp [exec, sp_setRegSP_SP, getRegSP_SP]
private theorem ex_addImm_SP_mem (imm12 : BitVec 12) (sh : BitVec 1) (s : State) :
    (exec (.addImm SP SP imm12 sh) s).mem = s.mem := by simp [exec, mem_setRegSP]
private theorem ex_addImm_SP_getReg (imm12 : BitVec 12) (sh : BitVec 1) (s : State) (r : Reg) (hr : r.toNat < 31) :
    (exec (.addImm SP SP imm12 sh) s).getReg r = s.getReg r := by
  simp [exec, getReg_setPc, getReg_setRegSP_SP, hr]
private theorem ex_addImm_SP_getReg_X0 (imm12 : BitVec 12) (sh : BitVec 1) (s : State) :
    (exec (.addImm SP SP imm12 sh) s).getReg X0 = s.getReg X0 :=
  ex_addImm_SP_getReg imm12 sh s X0 (by decide)

private theorem ex_ldr64_SP_halted (rt : Reg) (imm12 : BitVec 12) (s : State) :
    (exec (.ldr64 rt SP imm12) s).halted = s.halted := by simp [exec]
private theorem ex_ldr64_SP_pc (rt : Reg) (imm12 : BitVec 12) (s : State) :
    (exec (.ldr64 rt SP imm12) s).pc = s.pc + 4 := by simp [exec]
private theorem ex_ldr64_SP_sp (rt : Reg) (imm12 : BitVec 12) (s : State) :
    (exec (.ldr64 rt SP imm12) s).sp = s.sp := by simp [exec]
private theorem ex_ldr64_SP_mem (rt : Reg) (imm12 : BitVec 12) (s : State) :
    (exec (.ldr64 rt SP imm12) s).mem = s.mem := by simp [exec]
private theorem ex_ldr64_SP_getReg_self (rt : Reg) (imm12 : BitVec 12) (s : State) (hr : rt.toNat < 31) :
    (exec (.ldr64 rt SP imm12) s).getReg rt = readU64 s.mem (s.sp + UInt64.ofNat (imm12.toNat * 8)) := by
  dsimp only [exec]
  change (s.setReg rt (readU64 s.mem (s.getRegSP SP + UInt64.ofNat (imm12.toNat * 8)))).getReg rt = _
  rw [getRegSP_SP, getReg_setReg_same s rt _ hr]
private theorem ex_ldr64_SP_getReg_ne (rt r : Reg) (imm12 : BitVec 12) (s : State) (hne : rt ≠ r) :
    (exec (.ldr64 rt SP imm12) s).getReg r = s.getReg r := by
  dsimp only [exec]
  change (s.setReg rt _).getReg r = _
  exact getReg_setReg_ne s rt r _ hne

private theorem ex_subReg_halted (rd rn rm : Reg) (s : State) :
    (exec (.subReg rd rn rm) s).halted = s.halted := by simp [exec]
private theorem ex_subReg_pc (rd rn rm : Reg) (s : State) :
    (exec (.subReg rd rn rm) s).pc = s.pc + 4 := by simp [exec]
private theorem ex_subReg_sp (rd rn rm : Reg) (s : State) :
    (exec (.subReg rd rn rm) s).sp = s.sp := by simp [exec]
private theorem ex_subReg_mem (rd rn rm : Reg) (s : State) :
    (exec (.subReg rd rn rm) s).mem = s.mem := by simp [exec]
private theorem ex_subReg_getReg_self (rd rn rm : Reg) (s : State) (hr : rd.toNat < 31) :
    (exec (.subReg rd rn rm) s).getReg rd = s.getReg rn - s.getReg rm := by
  dsimp only [exec]
  change (s.setReg rd _).getReg rd = _
  exact getReg_setReg_same s rd _ hr

private theorem ex_str64_SP_halted (rt : Reg) (imm12 : BitVec 12) (s : State) :
    (exec (.str64 rt SP imm12) s).halted = s.halted := by simp [exec]
private theorem ex_str64_SP_pc (rt : Reg) (imm12 : BitVec 12) (s : State) :
    (exec (.str64 rt SP imm12) s).pc = s.pc + 4 := by simp [exec]
private theorem ex_str64_SP_sp (rt : Reg) (imm12 : BitVec 12) (s : State) :
    (exec (.str64 rt SP imm12) s).sp = s.sp := by simp [exec]
private theorem ex_str64_SP_mem (rt : Reg) (imm12 : BitVec 12) (s : State) :
    (exec (.str64 rt SP imm12) s).mem = writeU64 s.mem (s.sp + UInt64.ofNat (imm12.toNat * 8)) (s.getReg rt) := by
  simp [exec, getRegSP_SP]

private theorem ofNat_16_eq (x : UInt64) :
    (UInt64.ofNat (BitVec.ofNat 16 x.toNat).toNat).toBitVec = (x.toBitVec.setWidth 16).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (show x.toNat % 65536 < 2 ^ 64 by omega)]

private theorem movk_reassemble (n : UInt64) :
    (let v0 := UInt64.ofNat (BitVec.ofNat 16 n.toNat).toNat <<< UInt64.ofNat ((0#2).toNat * 16)
     let v1 := (v0 &&& ~~~((0xffff : UInt64) <<< UInt64.ofNat ((1#2).toNat * 16))) |||
               (UInt64.ofNat (BitVec.ofNat 16 (n >>> 16).toNat).toNat <<< UInt64.ofNat ((1#2).toNat * 16))
     let v2 := (v1 &&& ~~~((0xffff : UInt64) <<< UInt64.ofNat ((2#2).toNat * 16))) |||
               (UInt64.ofNat (BitVec.ofNat 16 (n >>> 32).toNat).toNat <<< UInt64.ofNat ((2#2).toNat * 16))
     (v2 &&& ~~~((0xffff : UInt64) <<< UInt64.ofNat ((3#2).toNat * 16))) |||
     (UInt64.ofNat (BitVec.ofNat 16 (n >>> 48).toNat).toNat <<< UInt64.ofNat ((3#2).toNat * 16))) = n := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_not,
             UInt64.toBitVec_shiftLeft, ofNat_16_eq]
  simp only [UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat, BitVec.toNat_ofNat]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals first | omega | simp

private theorem u64_add_toNat (a b : UInt64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

private theorem u64_sub_toNat {a b : UInt64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

private theorem four_toNat : (4 : UInt64).toNat = 4 := rfl
private theorem sixteen_toNat : (16 : UInt64).toNat = 16 := rfl

private theorem pc_step (base : UInt64) (k : Nat) (h : base.toNat + 4 * (k + 1) < 2 ^ 64) :
    (base + UInt64.ofNat (4 * k)) + 4 = base + UInt64.ofNat (4 * (k + 1)) := by
  have hk : (base + UInt64.ofNat (4 * k)).toNat = base.toNat + 4 * k := by
    rw [u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']
    omega
  apply UInt64.toNat_inj.mp
  rw [u64_add_toNat (h := by rw [hk, four_toNat]; omega), hk, four_toNat,
      u64_add_toNat (h := by rw [UInt64.toNat_ofNat']; omega), UInt64.toNat_ofNat']
  omega

private theorem u64_sub16_toNat {sp : UInt64} (h : 16 ≤ sp.toNat) :
    (sp - 16).toNat = sp.toNat - 16 := by
  rw [u64_sub_toNat (by rw [sixteen_toNat]; exact h), sixteen_toNat]

private theorem u64_sub32_toNat {sp : UInt64} (h : 32 ≤ sp.toNat) :
    (sp - 32).toNat = sp.toNat - 32 := by
  rw [u64_sub_toNat (by rw [show (32 : UInt64).toNat = 32 from rfl]; exact h),
      show (32 : UInt64).toNat = 32 from rfl]

private theorem sp_sub16_add16 (sp : UInt64) (h : 16 ≤ sp.toNat) :
    (sp - 16) + 16 = sp := by
  apply UInt64.toNat_inj.mp
  have hs : (sp - 16).toNat = sp.toNat - 16 := u64_sub_toNat (by simpa [sixteen_toNat] using h)
  have hlt := UInt64.toNat_lt sp
  rw [u64_add_toNat (h := by rw [hs, sixteen_toNat]; omega), hs, sixteen_toNat]
  omega

private theorem sp_sub32_eq (sp : UInt64) (h : 32 ≤ sp.toNat) :
    (sp - 16) - 16 = sp - 32 := by
  apply UInt64.toNat_inj.mp
  have hs1 : (sp - 16).toNat = sp.toNat - 16 := u64_sub_toNat (by rw [sixteen_toNat]; omega)
  have hs2 : ((sp - 16) - 16).toNat = (sp - 16).toNat - 16 := u64_sub_toNat (by rw [hs1, sixteen_toNat]; omega)
  have hs3 : (sp - 32).toNat = sp.toNat - 32 := u64_sub_toNat (by rw [show (32 : UInt64).toNat = 32 from rfl]; omega)
  rw [hs2, hs1, hs3]
  omega

private theorem sp_sub32_add16 (sp : UInt64) (h : 32 ≤ sp.toNat) :
    (sp - 32) + 16 = sp - 16 := by
  apply UInt64.toNat_inj.mp
  have hs1 : (sp - 16).toNat = sp.toNat - 16 := u64_sub_toNat (by rw [sixteen_toNat]; omega)
  have hs3 : (sp - 32).toNat = sp.toNat - 32 := u64_sub_toNat (by rw [show (32 : UInt64).toNat = 32 from rfl]; omega)
  rw [u64_add_toNat, hs3, hs1, sixteen_toNat]
  · omega
  · rw [hs3, sixteen_toNat]; have := UInt64.toNat_lt sp; omega

private theorem compileBin_tail_run
    (base : UInt64) (idx2 : Nat) (s2 : State) (sp0 va vb : UInt64)
    (op : Instr) (fn : UInt64 → UInt64 → UInt64)
    (hop : ∀ st : State, exec op st = { (st.setReg X0 (fn (st.getReg X0) (st.getReg X1))) with pc := st.pc + 4 })
    (prog : List Instr)
    (hhalted : s2.halted = false)
    (hpc2 : s2.pc = base + UInt64.ofNat (4 * idx2))
    (hsp2 : s2.sp = sp0 - 32)
    (hsp_lo : 32 ≤ sp0.toNat)
    (hsp_hi : sp0.toNat + 16 ≤ 2 ^ 64)
    (hva : readU64 s2.mem (sp0 - 16) = va)
    (hvb : readU64 s2.mem (sp0 - 32) = vb)
    (hbound : base.toNat + 4 * (idx2 + 5) < 2 ^ 64)
    (hprog : idx2 + 5 ≤ prog.length)
    (hcode : CodeLoaded s2.mem base prog)
    (hget : ∀ (j : Nat) (hj : j < 5),
      prog[idx2 + j]'(by omega) =
        ([.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, op, .addImm SP SP 16#12 0#1, .str64 X0 SP 0#12] : List Instr)[j]'(by simp; omega)) :
    let s' := run 5 s2
    s'.halted = false ∧
    s'.pc = base + UInt64.ofNat (4 * (idx2 + 5)) ∧
    s'.sp = sp0 - 16 ∧
    readU64 s'.mem (sp0 - 16) = fn va vb ∧
    (∀ x : UInt64, (x.toNat < sp0.toNat - 16 ∨ sp0.toNat ≤ x.toNat) → s'.mem x = s2.mem x) := by
  let tail : List Instr := [.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, op, .addImm SP SP 16#12 0#1, .str64 X0 SP 0#12]
  have htail_len : tail.length = 5 := rfl
  have ex_op_halted : ∀ st : State, (exec op st).halted = st.halted := fun st => by
    rw [hop]; simp only [halted_setReg]
  have ex_op_pc : ∀ st : State, (exec op st).pc = st.pc + 4 := fun st => by
    rw [hop]
  have ex_op_sp : ∀ st : State, (exec op st).sp = st.sp := fun st => by
    rw [hop]; simp only [sp_setReg]
  have ex_op_mem : ∀ st : State, (exec op st).mem = st.mem := fun st => by
    rw [hop]; simp only [mem_setReg]
  have ex_op_X0 : ∀ st : State, (exec op st).getReg X0 = fn (st.getReg X0) (st.getReg X1) := fun st => by
    rw [hop]; dsimp only; change (st.setReg X0 _).getReg X0 = _; exact getReg_setReg_same st X0 _ (by decide)
  have t1 : step s2 = exec tail[0] s2 := by
    have h := step_at s2 prog base idx2 hhalted hpc2 (by omega) hcode
    have hg := hget 0 (by omega); simp only [Nat.add_zero] at hg
    rw [hg] at h; exact h
  have t2 : step (step s2) = exec tail[1] (exec tail[0] s2) := by
    rw [t1]
    have hst : (exec tail[0] s2).halted = false := by
      simp only [tail, List.getElem_cons_zero, ex_ldr64_SP_halted, hhalted]
    have hpc' : (exec tail[0] s2).pc = base + UInt64.ofNat (4 * (idx2 + 1)) := by
      simp only [tail, List.getElem_cons_zero, ex_ldr64_SP_pc, hpc2]
      exact pc_step base idx2 (by omega)
    have hmem : (exec tail[0] s2).mem = s2.mem := by
      simp only [tail, List.getElem_cons_zero, ex_ldr64_SP_mem]
    have h := step_at (exec tail[0] s2) prog base (idx2 + 1) hst hpc' (by omega) (by rw [hmem]; exact hcode)
    rw [hget 1 (by omega)] at h; exact h
  have t3 : step (step (step s2)) = exec tail[2] (exec tail[1] (exec tail[0] s2)) := by
    rw [t2]
    have hst : (exec tail[1] (exec tail[0] s2)).halted = false := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_ldr64_SP_halted, hhalted]
    have hpc' : (exec tail[1] (exec tail[0] s2)).pc = base + UInt64.ofNat (4 * (idx2 + 2)) := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_ldr64_SP_pc, hpc2]
      rw [pc_step base idx2 (by omega), pc_step base (idx2 + 1) (by omega)]
    have hmem : (exec tail[1] (exec tail[0] s2)).mem = s2.mem := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_ldr64_SP_mem]
    have h := step_at (exec tail[1] (exec tail[0] s2)) prog base (idx2 + 2) hst hpc' (by omega) (by rw [hmem]; exact hcode)
    rw [hget 2 (by omega)] at h; exact h
  have t4 : step (step (step (step s2))) = exec tail[3] (exec tail[2] (exec tail[1] (exec tail[0] s2))) := by
    rw [t3]
    have hst : (exec tail[2] (exec tail[1] (exec tail[0] s2))).halted = false := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_op_halted, ex_ldr64_SP_halted, hhalted]
    have hpc' : (exec tail[2] (exec tail[1] (exec tail[0] s2))).pc = base + UInt64.ofNat (4 * (idx2 + 3)) := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_op_pc, ex_ldr64_SP_pc, hpc2]
      rw [pc_step base idx2 (by omega), pc_step base (idx2 + 1) (by omega), pc_step base (idx2 + 2) (by omega)]
    have hmem : (exec tail[2] (exec tail[1] (exec tail[0] s2))).mem = s2.mem := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_op_mem, ex_ldr64_SP_mem]
    have h := step_at (exec tail[2] (exec tail[1] (exec tail[0] s2))) prog base (idx2 + 3) hst hpc' (by omega) (by rw [hmem]; exact hcode)
    rw [hget 3 (by omega)] at h; exact h
  have t5 : step (step (step (step (step s2)))) =
      exec tail[4] (exec tail[3] (exec tail[2] (exec tail[1] (exec tail[0] s2)))) := by
    rw [t4]
    have hst : (exec tail[3] (exec tail[2] (exec tail[1] (exec tail[0] s2)))).halted = false := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_addImm_SP_halted,
        ex_op_halted, ex_ldr64_SP_halted, hhalted]
    have hpc' : (exec tail[3] (exec tail[2] (exec tail[1] (exec tail[0] s2)))).pc = base + UInt64.ofNat (4 * (idx2 + 4)) := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_addImm_SP_pc,
        ex_op_pc, ex_ldr64_SP_pc, hpc2]
      rw [pc_step base idx2 (by omega), pc_step base (idx2 + 1) (by omega),
          pc_step base (idx2 + 2) (by omega), pc_step base (idx2 + 3) (by omega)]
    have hmem : (exec tail[3] (exec tail[2] (exec tail[1] (exec tail[0] s2)))).mem = s2.mem := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_addImm_SP_mem,
        ex_op_mem, ex_ldr64_SP_mem]
    have h := step_at (exec tail[3] (exec tail[2] (exec tail[1] (exec tail[0] s2)))) prog base (idx2 + 4)
      hst hpc' (by omega) (by rw [hmem]; exact hcode)
    rw [hget 4 (by omega)] at h; exact h
  have hrun5 : run 5 s2 = step (step (step (step (step s2)))) := rfl
  rw [hrun5, t5]
  have hadd16 : sp0 - 32 + 16 = sp0 - 16 := sp_sub32_add16 sp0 hsp_lo
  have hsp16_nat : (sp0 - 16).toNat = sp0.toNat - 16 := u64_sub16_toNat (by omega)
  simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [ex_str64_SP_halted, ex_addImm_SP_halted, ex_op_halted, ex_ldr64_SP_halted, hhalted]
  · simp only [ex_str64_SP_pc, ex_addImm_SP_pc, ex_op_pc, ex_ldr64_SP_pc, hpc2]
    rw [pc_step base idx2 (by omega), pc_step base (idx2 + 1) (by omega),
        pc_step base (idx2 + 2) (by omega), pc_step base (idx2 + 3) (by omega),
        pc_step base (idx2 + 4) (by omega)]
  · simp only [ex_str64_SP_sp, ex_addImm_SP_sp, ex_op_sp, ex_ldr64_SP_sp, hsp2,
      show UInt64.ofNat (16#12).toNat <<< (if (0#1 == 1#1) = true then 12 else 0) = 16 from rfl, hadd16]
  · simp only [ex_str64_SP_mem, ex_addImm_SP_sp, ex_addImm_SP_mem, ex_addImm_SP_getReg_X0,
      ex_op_sp, ex_op_mem, ex_op_X0,
      ex_ldr64_SP_sp, ex_ldr64_SP_mem,
      ex_ldr64_SP_getReg_self X0 _ _ (by decide),
      ex_ldr64_SP_getReg_ne X0 X1 _ _ (by decide),
      ex_ldr64_SP_getReg_self X1 _ _ (by decide),
      show UInt64.ofNat ((0#12).toNat * 8) = 0 from rfl,
      show UInt64.ofNat ((2#12).toNat * 8) = 16 from rfl,
      show UInt64.ofNat (16#12).toNat <<< (if (0#1 == 1#1) = true then 12 else 0) = 16 from rfl,
      UInt64.add_zero, hsp2, hadd16, hvb, hva]
    exact readU64_writeU64_self s2.mem (sp0 - 16) (fn va vb) (by rw [hsp16_nat]; omega)
  · intro x hx
    simp only [ex_str64_SP_mem, ex_addImm_SP_sp, ex_addImm_SP_mem, ex_addImm_SP_getReg_X0,
      ex_op_sp, ex_op_mem, ex_op_X0,
      ex_ldr64_SP_sp, ex_ldr64_SP_mem,
      ex_ldr64_SP_getReg_self X0 _ _ (by decide),
      ex_ldr64_SP_getReg_ne X0 X1 _ _ (by decide),
      ex_ldr64_SP_getReg_self X1 _ _ (by decide),
      show UInt64.ofNat ((0#12).toNat * 8) = 0 from rfl,
      show UInt64.ofNat ((2#12).toNat * 8) = 16 from rfl,
      show UInt64.ofNat (16#12).toNat <<< (if (0#1 == 1#1) = true then 12 else 0) = 16 from rfl,
      UInt64.add_zero, hsp2, hadd16, hvb, hva]
    exact writeU64_outside s2.mem (sp0 - 16) _ x (by rw [hsp16_nat]; omega) (by rw [hsp16_nat]; omega)

private theorem compileBin_step
    (base : UInt64) (a b : Expr)
    (iha : ∀ (pre post : List Instr) (s : State),
      s.halted = false → s.pc = base + UInt64.ofNat (4 * pre.length) →
      16 * a.stackSlots ≤ s.sp.toNat → s.sp.toNat + 16 ≤ 2 ^ 64 →
      base.toNat + 4 * (pre ++ compileExpr a ++ post).length ≤ s.sp.toNat - 16 * a.stackSlots →
      CodeLoaded s.mem base (pre ++ compileExpr a ++ post) →
      let s' := run (compileExpr a).length s
      s'.halted = false ∧
      s'.pc = base + UInt64.ofNat (4 * (pre.length + (compileExpr a).length)) ∧
      s'.sp = s.sp - 16 ∧
      readU64 s'.mem (s.sp - 16) = a.eval ∧
      (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * a.stackSlots ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x))
    (ihb : ∀ (pre post : List Instr) (s : State),
      s.halted = false → s.pc = base + UInt64.ofNat (4 * pre.length) →
      16 * b.stackSlots ≤ s.sp.toNat → s.sp.toNat + 16 ≤ 2 ^ 64 →
      base.toNat + 4 * (pre ++ compileExpr b ++ post).length ≤ s.sp.toNat - 16 * b.stackSlots →
      CodeLoaded s.mem base (pre ++ compileExpr b ++ post) →
      let s' := run (compileExpr b).length s
      s'.halted = false ∧
      s'.pc = base + UInt64.ofNat (4 * (pre.length + (compileExpr b).length)) ∧
      s'.sp = s.sp - 16 ∧
      readU64 s'.mem (s.sp - 16) = b.eval ∧
      (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * b.stackSlots ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x))
    (op : Instr) (fn : UInt64 → UInt64 → UInt64)
    (hop : ∀ st : State, exec op st = { (st.setReg X0 (fn (st.getReg X0) (st.getReg X1))) with pc := st.pc + 4 })
    (pre post : List Instr) (s : State)
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * pre.length))
    (hslots : 16 * max a.stackSlots (1 + b.stackSlots) ≤ s.sp.toNat)
    (hsp_hi : s.sp.toNat + 16 ≤ 2 ^ 64)
    (hdisj : base.toNat + 4 * (pre ++ (compileExpr a ++ compileExpr b ++
      [.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, op, .addImm SP SP 16#12 0#1, .str64 X0 SP 0#12]) ++ post).length ≤
      s.sp.toNat - 16 * max a.stackSlots (1 + b.stackSlots))
    (hcode : CodeLoaded s.mem base (pre ++ (compileExpr a ++ compileExpr b ++
      [.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, op, .addImm SP SP 16#12 0#1, .str64 X0 SP 0#12]) ++ post)) :
    let s' := run ((compileExpr a).length + (compileExpr b).length + 5) s
    s'.halted = false ∧
    s'.pc = base + UInt64.ofNat (4 * (pre.length + ((compileExpr a).length + (compileExpr b).length + 5))) ∧
    s'.sp = s.sp - 16 ∧
    readU64 s'.mem (s.sp - 16) = fn a.eval b.eval ∧
    (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * max a.stackSlots (1 + b.stackSlots) ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x) := by
  let tail : List Instr := [.ldr64 X1 SP 0#12, .ldr64 X0 SP 2#12, op, .addImm SP SP 16#12 0#1, .str64 X0 SP 0#12]
  have htail_len : tail.length = 5 := rfl
  have hassoc_a : pre ++ (compileExpr a ++ compileExpr b ++ tail) ++ post =
      pre ++ compileExpr a ++ (compileExpr b ++ tail ++ post) := by
    simp [tail, List.append_assoc]
  rw [hassoc_a] at hdisj hcode
  have ha_slots : 16 * a.stackSlots ≤ s.sp.toNat := by omega
  have ha_disj : base.toNat + 4 * (pre ++ compileExpr a ++ (compileExpr b ++ tail ++ post)).length ≤
      s.sp.toNat - 16 * a.stackSlots := by omega
  have res_a := iha pre (compileExpr b ++ tail ++ post) s hhalted hpc ha_slots hsp_hi ha_disj hcode
  rcases res_a with ⟨ha_halt, ha_pc, ha_sp, ha_val, ha_mem⟩
  let s1 := run (compileExpr a).length s
  change s1.halted = false at ha_halt
  change s1.pc = base + UInt64.ofNat (4 * (pre.length + (compileExpr a).length)) at ha_pc
  change s1.sp = s.sp - 16 at ha_sp
  change readU64 s1.mem (s.sp - 16) = a.eval at ha_val
  change ∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * a.stackSlots ∨ s.sp.toNat ≤ x.toNat) → s1.mem x = s.mem x at ha_mem
  have hsp1_nat : s1.sp.toNat = s.sp.toNat - 16 := by
    rw [ha_sp]
    exact u64_sub16_toNat (by have := Expr.stackSlots_pos a; omega)
  have hprog_bound : base.toNat + 4 * (pre ++ compileExpr a ++ (compileExpr b ++ tail ++ post)).length < 2 ^ 64 := by
    omega
  have hassoc_b : pre ++ compileExpr a ++ (compileExpr b ++ tail ++ post) =
      (pre ++ compileExpr a) ++ compileExpr b ++ (tail ++ post) := by
    simp [List.append_assoc]
  have hcode1 : CodeLoaded s1.mem base ((pre ++ compileExpr a) ++ compileExpr b ++ (tail ++ post)) := by
    rw [← hassoc_b]
    apply CodeLoaded_of_mem_eq hcode (by omega)
    intro x hx
    apply ha_mem
    left
    omega
  have hb_slots : 16 * b.stackSlots ≤ s1.sp.toNat := by
    rw [hsp1_nat]; omega
  have hb_hi : s1.sp.toNat + 16 ≤ 2 ^ 64 := by omega
  have hb_disj : base.toNat + 4 * ((pre ++ compileExpr a) ++ compileExpr b ++ (tail ++ post)).length ≤
      s1.sp.toNat - 16 * b.stackSlots := by
    rw [← hassoc_b, hsp1_nat]
    omega
  have res_b := ihb (pre ++ compileExpr a) (tail ++ post) s1 ha_halt
    (by simpa [List.length_append] using ha_pc) hb_slots hb_hi hb_disj hcode1
  rcases res_b with ⟨hb_halt, hb_pc, hb_sp, hb_val, hb_mem⟩
  let s2 := run (compileExpr b).length s1
  change s2.halted = false at hb_halt
  change s2.pc = base + UInt64.ofNat (4 * ((pre ++ compileExpr a).length + (compileExpr b).length)) at hb_pc
  change s2.sp = s1.sp - 16 at hb_sp
  change readU64 s2.mem (s1.sp - 16) = b.eval at hb_val
  change ∀ x : UInt64, (x.toNat < s1.sp.toNat - 16 * b.stackSlots ∨ s1.sp.toNat ≤ x.toNat) → s2.mem x = s1.mem x at hb_mem
  have hb_pos := Expr.stackSlots_pos b
  have hsp2_eq : s2.sp = s.sp - 32 := by
    rw [hb_sp, ha_sp]
    exact sp_sub32_eq s.sp (by omega)
  have hsp32_nat : (s.sp - 32).toNat = s.sp.toNat - 32 :=
    u64_sub32_toNat (by omega)
  have hsp16_nat : (s.sp - 16).toNat = s.sp.toNat - 16 :=
    u64_sub16_toNat (by omega)
  have hval_b : readU64 s2.mem (s.sp - 32) = b.eval := by
    have h16 : s1.sp - 16 = s.sp - 32 := by
      rw [ha_sp]; exact sp_sub32_eq s.sp (by omega)
    simpa [h16] using hb_val
  have hval_a : readU64 s2.mem (s.sp - 16) = a.eval := by
    rw [← ha_val]
    apply readU64_of_mem_eq (by rw [hsp16_nat]; omega)
    intro x hx1 hx2
    apply hb_mem
    right
    rw [hsp1_nat]
    rw [hsp16_nat] at hx1
    exact hx1
  have hcode2 : CodeLoaded s2.mem base ((pre ++ compileExpr a ++ compileExpr b) ++ (tail ++ post)) := by
    have hb_bound : base.toNat + 4 * ((pre ++ compileExpr a) ++ compileExpr b ++ (tail ++ post)).length ≤ 2 ^ 64 := by
      rw [← hassoc_b]; omega
    have hcode1' : CodeLoaded s1.mem base ((pre ++ compileExpr a ++ compileExpr b) ++ (tail ++ post)) := by
      simpa [List.append_assoc] using hcode1
    apply CodeLoaded_of_mem_eq hcode1' (by simpa [List.append_assoc] using hb_bound)
    intro x hx
    apply hb_mem
    left
    simp only [List.length_append] at hx hdisj hassoc_b ⊢
    omega
  rw [run_add, run_add]
  change let s' := run 5 s2; _
  have hprog_len5 : pre.length + (compileExpr a).length + (compileExpr b).length + 5 ≤
      ((pre ++ compileExpr a ++ compileExpr b) ++ (tail ++ post)).length := by
    simp only [List.length_append, htail_len]; omega
  have hget (j : Nat) (hj : j < 5) :
      ((pre ++ compileExpr a ++ compileExpr b) ++ (tail ++ post))[pre.length + (compileExpr a).length + (compileExpr b).length + j]'(by
        simp only [List.length_append, htail_len]; omega) =
      tail[j]'(by rw [htail_len]; omega) := by
    rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
    have hsub : pre.length + (compileExpr a).length + (compileExpr b).length + j -
        (pre ++ compileExpr a ++ compileExpr b).length = j := by
      simp only [List.length_append]; omega
    simp only [hsub]
    exact List.getElem_append_left (by rw [htail_len]; omega)
  have hidx_bound : base.toNat + 4 * (pre.length + (compileExpr a).length + (compileExpr b).length + 5) < 2 ^ 64 := by
    simp only [List.length_append, htail_len] at hprog_bound
    omega
  have hpc2 : s2.pc = base + UInt64.ofNat (4 * (pre.length + (compileExpr a).length + (compileExpr b).length)) := by
    simpa [List.length_append, Nat.add_assoc] using hb_pc
  have hres5 := compileBin_tail_run base (pre.length + (compileExpr a).length + (compileExpr b).length)
    s2 s.sp a.eval b.eval op fn hop ((pre ++ compileExpr a ++ compileExpr b) ++ (tail ++ post))
    hb_halt hpc2 hsp2_eq (by omega) hsp_hi hval_a hval_b hidx_bound hprog_len5 hcode2 hget
  rcases hres5 with ⟨h5_halt, h5_pc, h5_sp, h5_val, h5_mem⟩
  refine ⟨h5_halt, ?_, h5_sp, h5_val, ?_⟩
  · simpa [Nat.add_assoc] using h5_pc
  · intro x hx
    rw [h5_mem x (by omega)]
    rw [hb_mem x (by rw [hsp1_nat]; omega)]
    exact ha_mem x (by omega)

private theorem compileNeg_tail_run
    (base : UInt64) (idx1 : Nat) (st1 : State) (sp0 va : UInt64)
    (prog : List Instr)
    (h1_halt : st1.halted = false)
    (h1_pc : st1.pc = base + UInt64.ofNat (4 * idx1))
    (h1_sp : st1.sp = sp0 - 16)
    (hsp_lo : 16 ≤ sp0.toNat)
    (hsp_hi : sp0.toNat + 16 ≤ 2 ^ 64)
    (h1_val : readU64 st1.mem (sp0 - 16) = va)
    (hbound : base.toNat + 4 * (idx1 + 4) < 2 ^ 64)
    (hprog : idx1 + 4 ≤ prog.length)
    (h1_code : CodeLoaded st1.mem base prog)
    (hget : ∀ (j : Nat) (hj : j < 4),
      prog[idx1 + j]'(by omega) =
        ([.ldr64 X1 SP 0#12, .movz X0 0#16 0#2, .subReg X0 X0 X1, .str64 X0 SP 0#12] : List Instr)[j]'(by simp; omega)) :
    let st' := run 4 st1
    st'.halted = false ∧
    st'.pc = base + UInt64.ofNat (4 * (idx1 + 4)) ∧
    st'.sp = sp0 - 16 ∧
    readU64 st'.mem (sp0 - 16) = 0 - va ∧
    (∀ x : UInt64, (x.toNat < sp0.toNat - 16 ∨ sp0.toNat ≤ x.toNat) → st'.mem x = st1.mem x) := by
  let tail : List Instr := [.ldr64 X1 SP 0#12, .movz X0 0#16 0#2, .subReg X0 X0 X1, .str64 X0 SP 0#12]
  have htail_len : tail.length = 4 := rfl
  have hsp16 : (sp0 - 16).toNat = sp0.toNat - 16 := u64_sub16_toNat hsp_lo
  have t1 : step st1 = exec tail[0] st1 := by
    have h := step_at st1 prog base idx1 h1_halt h1_pc (by omega) h1_code
    have hg := hget 0 (by omega); simp only [Nat.add_zero] at hg
    rw [hg] at h; exact h
  have t2 : step (step st1) = exec tail[1] (exec tail[0] st1) := by
    rw [t1]
    have hst : (exec tail[0] st1).halted = false := by
      simp only [tail, List.getElem_cons_zero, ex_ldr64_SP_halted, h1_halt]
    have hpc' : (exec tail[0] st1).pc = base + UInt64.ofNat (4 * (idx1 + 1)) := by
      simp only [tail, List.getElem_cons_zero, ex_ldr64_SP_pc, h1_pc]
      exact pc_step base idx1 (by omega)
    have hmem : (exec tail[0] st1).mem = st1.mem := by
      simp only [tail, List.getElem_cons_zero, ex_ldr64_SP_mem]
    have h := step_at (exec tail[0] st1) prog base (idx1 + 1) hst hpc' (by omega) (by rw [hmem]; exact h1_code)
    rw [hget 1 (by omega)] at h; exact h
  have t3 : step (step (step st1)) = exec tail[2] (exec tail[1] (exec tail[0] st1)) := by
    rw [t2]
    have hst : (exec tail[1] (exec tail[0] st1)).halted = false := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_movz_halted, ex_ldr64_SP_halted, h1_halt]
    have hpc' : (exec tail[1] (exec tail[0] st1)).pc = base + UInt64.ofNat (4 * (idx1 + 2)) := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_movz_pc, ex_ldr64_SP_pc, h1_pc]
      rw [pc_step base idx1 (by omega), pc_step base (idx1 + 1) (by omega)]
    have hmem : (exec tail[1] (exec tail[0] st1)).mem = st1.mem := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ, ex_movz_mem, ex_ldr64_SP_mem]
    have h := step_at (exec tail[1] (exec tail[0] st1)) prog base (idx1 + 2) hst hpc' (by omega) (by rw [hmem]; exact h1_code)
    rw [hget 2 (by omega)] at h; exact h
  have t4 : step (step (step (step st1))) = exec tail[3] (exec tail[2] (exec tail[1] (exec tail[0] st1))) := by
    rw [t3]
    have hst : (exec tail[2] (exec tail[1] (exec tail[0] st1))).halted = false := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ,
        ex_subReg_halted, ex_movz_halted, ex_ldr64_SP_halted, h1_halt]
    have hpc' : (exec tail[2] (exec tail[1] (exec tail[0] st1))).pc = base + UInt64.ofNat (4 * (idx1 + 3)) := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ,
        ex_subReg_pc, ex_movz_pc, ex_ldr64_SP_pc, h1_pc]
      rw [pc_step base idx1 (by omega), pc_step base (idx1 + 1) (by omega), pc_step base (idx1 + 2) (by omega)]
    have hmem : (exec tail[2] (exec tail[1] (exec tail[0] st1))).mem = st1.mem := by
      simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ,
        ex_subReg_mem, ex_movz_mem, ex_ldr64_SP_mem]
    have h := step_at (exec tail[2] (exec tail[1] (exec tail[0] st1))) prog base (idx1 + 3) hst hpc' (by omega) (by rw [hmem]; exact h1_code)
    rw [hget 3 (by omega)] at h; exact h
  have hrun4 : run 4 st1 = step (step (step (step st1))) := rfl
  rw [hrun4, t4]
  simp only [tail, List.getElem_cons_zero, List.getElem_cons_succ]
  have ex_movz_getReg_ne : ∀ (rd r : Reg) (imm16 : BitVec 16) (hw : BitVec 2) (st : State),
      rd ≠ r → (exec (.movz rd imm16 hw) st).getReg r = st.getReg r := by
    intro rd r imm16 hw st hne
    dsimp only [exec]; change (st.setReg rd _).getReg r = _; exact getReg_setReg_ne st rd r _ hne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [ex_str64_SP_halted, ex_subReg_halted, ex_movz_halted, ex_ldr64_SP_halted, h1_halt]
  · simp only [ex_str64_SP_pc, ex_subReg_pc, ex_movz_pc, ex_ldr64_SP_pc, h1_pc]
    rw [pc_step base idx1 (by omega), pc_step base (idx1 + 1) (by omega),
        pc_step base (idx1 + 2) (by omega), pc_step base (idx1 + 3) (by omega)]
  · simp only [ex_str64_SP_sp, ex_subReg_sp, ex_movz_sp, ex_ldr64_SP_sp, h1_sp]
  · simp only [ex_str64_SP_mem, ex_subReg_sp, ex_subReg_mem, ex_subReg_getReg_self X0 X0 X1 _ (by decide),
      ex_movz_sp, ex_movz_mem, ex_movz_getReg_X0,
      ex_movz_getReg_ne X0 X1 _ _ _ (by decide),
      ex_ldr64_SP_sp, ex_ldr64_SP_mem, ex_ldr64_SP_getReg_self X1 _ _ (by decide),
      show UInt64.ofNat ((0#12).toNat * 8) = 0 from rfl,
      show UInt64.ofNat (0#16).toNat <<< UInt64.ofNat ((0#2).toNat * 16) = 0 from rfl,
      UInt64.add_zero, h1_sp, h1_val]
    exact readU64_writeU64_self st1.mem (sp0 - 16) (0 - va) (by omega)
  · intro x hx
    simp only [ex_str64_SP_mem, ex_subReg_sp, ex_subReg_mem, ex_subReg_getReg_self X0 X0 X1 _ (by decide),
      ex_movz_sp, ex_movz_mem, ex_movz_getReg_X0,
      ex_movz_getReg_ne X0 X1 _ _ _ (by decide),
      ex_ldr64_SP_sp, ex_ldr64_SP_mem, ex_ldr64_SP_getReg_self X1 _ _ (by decide),
      show UInt64.ofNat ((0#12).toNat * 8) = 0 from rfl,
      show UInt64.ofNat (0#16).toNat <<< UInt64.ofNat ((0#2).toNat * 16) = 0 from rfl,
      UInt64.add_zero, h1_sp, h1_val]
    exact writeU64_outside st1.mem (sp0 - 16) _ x (by rw [hsp16]; omega) (by rw [hsp16]; omega)

theorem compileExpr_correct (e : Expr) (base : UInt64) (pre post : List Instr) (s : State)
    (hhalted : s.halted = false)
    (hpc : s.pc = base + UInt64.ofNat (4 * pre.length))
    (hslots : 16 * e.stackSlots ≤ s.sp.toNat)
    (hsp_hi : s.sp.toNat + 16 ≤ 2 ^ 64)
    (hdisj : base.toNat + 4 * (pre ++ compileExpr e ++ post).length ≤ s.sp.toNat - 16 * e.stackSlots)
    (hcode : CodeLoaded s.mem base (pre ++ compileExpr e ++ post)) :
    let s' := run (compileExpr e).length s
    s'.halted = false ∧
    s'.pc = base + UInt64.ofNat (4 * (pre.length + (compileExpr e).length)) ∧
    s'.sp = s.sp - 16 ∧
    readU64 s'.mem (s.sp - 16) = e.eval ∧
    (∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * e.stackSlots ∨ s.sp.toNat ≤ x.toNat) → s'.mem x = s.mem x) := by
  induction e generalizing pre post s with
  | const n =>
    let body : List Instr :=
      [ .movz X0 (BitVec.ofNat 16 n.toNat) 0#2,
        .movk X0 (BitVec.ofNat 16 (n >>> 16).toNat) 1#2,
        .movk X0 (BitVec.ofNat 16 (n >>> 32).toNat) 2#2,
        .movk X0 (BitVec.ofNat 16 (n >>> 48).toNat) 3#2,
        .subImm SP SP 16#12 0#1,
        .str64 X0 SP 0#12 ]
    have hbody_eq : compileExpr (.const n) = body := rfl
    have hbody_len : body.length = 6 := rfl
    have hdisj' : base.toNat + 4 * (pre ++ body ++ post).length ≤ s.sp.toNat - 16 * (Expr.const n).stackSlots := by
      simpa only [← hbody_eq] using hdisj
    have hcode' : CodeLoaded s.mem base (pre ++ body ++ post) := by
      simpa only [← hbody_eq] using hcode
    have hlen_c : (compileExpr (.const n)).length = 6 := rfl
    rw [hlen_c]
    have hprog_len6 : pre.length + 6 ≤ (pre ++ body ++ post).length := by
      simp only [List.length_append, hbody_len]; omega
    have hprog_bound : base.toNat + 4 * (pre.length + 6 + post.length) < 2 ^ 64 := by
      simp only [List.length_append, hbody_len, Expr.stackSlots] at hdisj'
      omega
    have hsp16 : (s.sp - 16).toNat = s.sp.toNat - 16 :=
      u64_sub16_toNat (by simp [Expr.stackSlots] at hslots; omega)
    have hget (j : Nat) (hj : j < 6) :
        (pre ++ body ++ post)[pre.length + j]'(by simp only [List.length_append, hbody_len]; omega) =
        body[j]'(by rw [hbody_len]; omega) := by
      simp only [List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact List.getElem_append_left (by rw [hbody_len]; omega)
    let progC := pre ++ body ++ post
    have hprogC_len : pre.length + 6 ≤ progC.length := hprog_len6
    have s1_eq : step s = exec body[0] s := by
      have h := step_at s progC base pre.length hhalted hpc (by omega) hcode'
      have hg := hget 0 (by omega); simp only [Nat.add_zero] at hg
      rw [hg] at h
      exact h
    have s2_eq : step (step s) = exec body[1] (exec body[0] s) := by
      rw [s1_eq]
      have hst : (exec body[0] s).halted = false := by
        simp only [body, List.getElem_cons_zero, ex_movz_halted, hhalted]
      have hpc' : (exec body[0] s).pc = base + UInt64.ofNat (4 * (pre.length + 1)) := by
        simp only [body, List.getElem_cons_zero, ex_movz_pc, hpc]
        exact pc_step base pre.length (by omega)
      have hmem : (exec body[0] s).mem = s.mem := by
        simp only [body, List.getElem_cons_zero, ex_movz_mem]
      have h := step_at (exec body[0] s) progC base (pre.length + 1) hst hpc' (by omega) (by rw [hmem]; exact hcode')
      rw [hget 1 (by omega)] at h
      exact h
    have s3_eq : step (step (step s)) = exec body[2] (exec body[1] (exec body[0] s)) := by
      rw [s2_eq]
      have hst : (exec body[1] (exec body[0] s)).halted = false := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_movk_halted, ex_movz_halted, hhalted]
      have hpc' : (exec body[1] (exec body[0] s)).pc = base + UInt64.ofNat (4 * (pre.length + 2)) := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_movk_pc, ex_movz_pc, hpc]
        rw [pc_step base pre.length (by omega), pc_step base (pre.length + 1) (by omega)]
      have hmem : (exec body[1] (exec body[0] s)).mem = s.mem := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_movk_mem, ex_movz_mem]
      have h := step_at (exec body[1] (exec body[0] s)) progC base (pre.length + 2) hst hpc' (by omega) (by rw [hmem]; exact hcode')
      rw [hget 2 (by omega)] at h
      exact h
    have s4_eq : step (step (step (step s))) = exec body[3] (exec body[2] (exec body[1] (exec body[0] s))) := by
      rw [s3_eq]
      have hst : (exec body[2] (exec body[1] (exec body[0] s))).halted = false := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_movk_halted, ex_movz_halted, hhalted]
      have hpc' : (exec body[2] (exec body[1] (exec body[0] s))).pc = base + UInt64.ofNat (4 * (pre.length + 3)) := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_movk_pc, ex_movz_pc, hpc]
        rw [pc_step base pre.length (by omega), pc_step base (pre.length + 1) (by omega),
            pc_step base (pre.length + 2) (by omega)]
      have hmem : (exec body[2] (exec body[1] (exec body[0] s))).mem = s.mem := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_movk_mem, ex_movz_mem]
      have h := step_at (exec body[2] (exec body[1] (exec body[0] s))) progC base (pre.length + 3) hst hpc' (by omega) (by rw [hmem]; exact hcode')
      rw [hget 3 (by omega)] at h
      exact h
    have s5_eq : step (step (step (step (step s)))) =
        exec body[4] (exec body[3] (exec body[2] (exec body[1] (exec body[0] s)))) := by
      rw [s4_eq]
      have hst : (exec body[3] (exec body[2] (exec body[1] (exec body[0] s)))).halted = false := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_movk_halted, ex_movz_halted, hhalted]
      have hpc' : (exec body[3] (exec body[2] (exec body[1] (exec body[0] s)))).pc = base + UInt64.ofNat (4 * (pre.length + 4)) := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_movk_pc, ex_movz_pc, hpc]
        rw [pc_step base pre.length (by omega), pc_step base (pre.length + 1) (by omega),
            pc_step base (pre.length + 2) (by omega), pc_step base (pre.length + 3) (by omega)]
      have hmem : (exec body[3] (exec body[2] (exec body[1] (exec body[0] s)))).mem = s.mem := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_movk_mem, ex_movz_mem]
      have h := step_at (exec body[3] (exec body[2] (exec body[1] (exec body[0] s)))) progC base (pre.length + 4) hst hpc' (by omega) (by rw [hmem]; exact hcode')
      rw [hget 4 (by omega)] at h
      exact h
    have s6_eq : step (step (step (step (step (step s))))) =
        exec body[5] (exec body[4] (exec body[3] (exec body[2] (exec body[1] (exec body[0] s))))) := by
      rw [s5_eq]
      have hst : (exec body[4] (exec body[3] (exec body[2] (exec body[1] (exec body[0] s))))).halted = false := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_subImm_SP_halted,
          ex_movk_halted, ex_movz_halted, hhalted]
      have hpc' : (exec body[4] (exec body[3] (exec body[2] (exec body[1] (exec body[0] s))))).pc = base + UInt64.ofNat (4 * (pre.length + 5)) := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_subImm_SP_pc,
          ex_movk_pc, ex_movz_pc, hpc]
        rw [pc_step base pre.length (by omega), pc_step base (pre.length + 1) (by omega),
            pc_step base (pre.length + 2) (by omega), pc_step base (pre.length + 3) (by omega),
            pc_step base (pre.length + 4) (by omega)]
      have hmem : (exec body[4] (exec body[3] (exec body[2] (exec body[1] (exec body[0] s))))).mem = s.mem := by
        simp only [body, List.getElem_cons_zero, List.getElem_cons_succ, ex_subImm_SP_mem,
          ex_movk_mem, ex_movz_mem]
      have h := step_at (exec body[4] (exec body[3] (exec body[2] (exec body[1] (exec body[0] s))))) progC
        base (pre.length + 5) hst hpc' (by omega) (by rw [hmem]; exact hcode')
      rw [hget 5 (by omega)] at h
      exact h
    have hrun6 : run 6 s = step (step (step (step (step (step s))))) := rfl
    rw [hrun6, s6_eq]
    simp only [body, List.getElem_cons_zero, List.getElem_cons_succ]
    have h_res_halted : (exec (.str64 X0 SP 0#12) (exec (.subImm SP SP 16#12 0#1)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 48).toNat) 3#2)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 32).toNat) 2#2)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 16).toNat) 1#2)
        (exec (.movz X0 (BitVec.ofNat 16 n.toNat) 0#2) s)))))).halted = false := by
      simp only [ex_str64_SP_halted, ex_subImm_SP_halted, ex_movk_halted, ex_movz_halted, hhalted]
    have h_res_pc : (exec (.str64 X0 SP 0#12) (exec (.subImm SP SP 16#12 0#1)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 48).toNat) 3#2)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 32).toNat) 2#2)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 16).toNat) 1#2)
        (exec (.movz X0 (BitVec.ofNat 16 n.toNat) 0#2) s)))))).pc =
        base + UInt64.ofNat (4 * (pre.length + 6)) := by
      simp only [ex_str64_SP_pc, ex_subImm_SP_pc, ex_movk_pc, ex_movz_pc, hpc]
      rw [pc_step base pre.length (by omega), pc_step base (pre.length + 1) (by omega),
          pc_step base (pre.length + 2) (by omega), pc_step base (pre.length + 3) (by omega),
          pc_step base (pre.length + 4) (by omega), pc_step base (pre.length + 5) (by omega)]
    have h_res_sp : (exec (.str64 X0 SP 0#12) (exec (.subImm SP SP 16#12 0#1)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 48).toNat) 3#2)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 32).toNat) 2#2)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 16).toNat) 1#2)
        (exec (.movz X0 (BitVec.ofNat 16 n.toNat) 0#2) s)))))).sp = s.sp - 16 := by
      simp only [ex_str64_SP_sp, ex_subImm_SP_sp, ex_movk_sp, ex_movz_sp,
        show UInt64.ofNat (16#12).toNat <<< (if (0#1 == 1#1) = true then 12 else 0) = 16 from rfl]
    have h_res_mem : (exec (.str64 X0 SP 0#12) (exec (.subImm SP SP 16#12 0#1)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 48).toNat) 3#2)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 32).toNat) 2#2)
        (exec (.movk X0 (BitVec.ofNat 16 (n >>> 16).toNat) 1#2)
        (exec (.movz X0 (BitVec.ofNat 16 n.toNat) 0#2) s)))))).mem = writeU64 s.mem (s.sp - 16) n := by
      simp only [ex_str64_SP_mem, ex_subImm_SP_sp, ex_subImm_SP_mem,
        ex_subImm_SP_getReg_X0,
        ex_movk_sp, ex_movk_mem, ex_movk_getReg_X0,
        ex_movz_sp, ex_movz_mem, ex_movz_getReg_X0,
        show UInt64.ofNat ((0#12).toNat * 8) = 0 from rfl,
        show UInt64.ofNat (16#12).toNat <<< (if (0#1 == 1#1) = true then 12 else 0) = 16 from rfl,
        UInt64.add_zero]
      rw [movk_reassemble n]
    refine ⟨h_res_halted, h_res_pc, h_res_sp, ?_, ?_⟩
    · rw [h_res_mem]
      exact readU64_writeU64_self s.mem (s.sp - 16) n (by omega)
    · intro x hx
      rw [h_res_mem]
      apply writeU64_outside s.mem (s.sp - 16) n x (by omega)
      simp only [Expr.stackSlots] at hx
      omega
  | neg a ih =>
    let tail : List Instr := [.ldr64 X1 SP 0#12, .movz X0 0#16 0#2, .subReg X0 X0 X1, .str64 X0 SP 0#12]
    have hassoc : pre ++ compileExpr (.neg a) ++ post = pre ++ compileExpr a ++ (tail ++ post) := by
      simp [compileExpr, tail, List.append_assoc]
    rw [hassoc] at hdisj hcode
    have iha := ih pre (tail ++ post) s hhalted hpc (by simpa [Expr.stackSlots] using hslots) hsp_hi
      (by simpa [Expr.stackSlots] using hdisj) hcode
    rcases iha with ⟨ha_halt, ha_pc, ha_sp, ha_val, ha_mem⟩
    let s1 := run (compileExpr a).length s
    change s1.halted = false at ha_halt
    change s1.pc = base + UInt64.ofNat (4 * (pre.length + (compileExpr a).length)) at ha_pc
    change s1.sp = s.sp - 16 at ha_sp
    change readU64 s1.mem (s.sp - 16) = a.eval at ha_val
    change ∀ x : UInt64, (x.toNat < s.sp.toNat - 16 * a.stackSlots ∨ s.sp.toNat ≤ x.toNat) → s1.mem x = s.mem x at ha_mem
    have hlen_neg : (compileExpr (.neg a)).length = (compileExpr a).length + 4 := by
      simp [compileExpr]
    rw [hlen_neg, run_add]
    change let s' := run 4 s1; _
    have hprog_bound : base.toNat + 4 * (pre ++ compileExpr a ++ (tail ++ post)).length < 2 ^ 64 := by
      simp only [Expr.stackSlots] at hdisj
      omega
    have hcode1 : CodeLoaded s1.mem base (pre ++ compileExpr a ++ (tail ++ post)) := by
      apply CodeLoaded_of_mem_eq hcode (by omega)
      intro x hx
      apply ha_mem
      left
      simp only [Expr.stackSlots] at hdisj
      omega
    have hslots' : 16 * a.stackSlots ≤ s.sp.toNat := by simpa [Expr.stackSlots] using hslots
    have ha_pos := Expr.stackSlots_pos a
    have hsp16 : (s.sp - 16).toNat = s.sp.toNat - 16 := u64_sub16_toNat (by omega)
    have htail_len : tail.length = 4 := rfl
    have hprog_len4 : pre.length + (compileExpr a).length + 4 ≤ (pre ++ compileExpr a ++ (tail ++ post)).length := by
      simp only [List.length_append, htail_len]; omega
    have hget (j : Nat) (hj : j < 4) :
        (pre ++ compileExpr a ++ (tail ++ post))[pre.length + (compileExpr a).length + j]'(by
          simp only [List.length_append, htail_len]; omega) =
        tail[j]'(by rw [htail_len]; omega) := by
      simp only [List.append_assoc]
      rw [List.getElem_append_right (by omega)]
      have hsub : pre.length + (compileExpr a).length + j - pre.length = (compileExpr a).length + j := by omega
      simp only [hsub]
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact List.getElem_append_left (by rw [htail_len]; omega)
    have hidx1_bound : base.toNat + 4 * (pre.length + (compileExpr a).length + 4) < 2 ^ 64 := by
      simp only [List.length_append, htail_len] at hprog_bound; omega
    have hres4 := compileNeg_tail_run base (pre.length + (compileExpr a).length) s1 s.sp a.eval
      (pre ++ compileExpr a ++ (tail ++ post)) ha_halt ha_pc ha_sp (by omega) hsp_hi ha_val
      hidx1_bound hprog_len4 hcode1 hget
    rcases hres4 with ⟨hn_halt, hn_pc, hn_sp, hn_val, hn_mem⟩
    refine ⟨hn_halt, by simpa [Nat.add_assoc] using hn_pc, hn_sp, hn_val, ?_⟩
    intro x hx
    rw [hn_mem x (by simp only [Expr.stackSlots] at hx; omega)]
    exact ha_mem x (by simpa [Expr.stackSlots] using hx)
  | add a b iha ihb =>
    have hlen_bin : (compileExpr (.add a b)).length = (compileExpr a).length + (compileExpr b).length + 5 := by
      simp [compileExpr, List.length_append, Nat.add_assoc]
    simp only [hlen_bin, compileExpr, Expr.stackSlots, Expr.eval] at *
    exact compileBin_step base a b iha ihb (.addReg X0 X0 X1) (· + ·) (fun _ => rfl) pre post s
      hhalted hpc hslots hsp_hi hdisj hcode
  | sub a b iha ihb =>
    have hlen_bin : (compileExpr (.sub a b)).length = (compileExpr a).length + (compileExpr b).length + 5 := by
      simp [compileExpr, List.length_append, Nat.add_assoc]
    simp only [hlen_bin, compileExpr, Expr.stackSlots, Expr.eval] at *
    exact compileBin_step base a b iha ihb (.subReg X0 X0 X1) (· - ·) (fun _ => rfl) pre post s
      hhalted hpc hslots hsp_hi hdisj hcode
  | mul a b iha ihb =>
    have hlen_bin : (compileExpr (.mul a b)).length = (compileExpr a).length + (compileExpr b).length + 5 := by
      simp [compileExpr, List.length_append, Nat.add_assoc]
    simp only [hlen_bin, compileExpr, Expr.stackSlots, Expr.eval] at *
    exact compileBin_step base a b iha ihb (.mul X0 X0 X1) (· * ·) (fun _ => rfl) pre post s
      hhalted hpc hslots hsp_hi hdisj hcode

/-- End-to-end correctness theorem over encoded 32-bit machine code bytes in memory. -/
theorem compile_correct (e : Expr) (baseMem : UInt64 → UInt8) (hfits : e.fits) :
    let s' := run (compileSteps e) (initialState e baseMem)
    s'.halted = true ∧ s'.exitCode = (e.eval).toUInt8 := by
  have hsp_nat : INIT_SP.toNat = 0x7fff0000 := rfl
  have hentry_nat : ENTRY_VADDR.toNat = 0x400080 := rfl
  have hbound : ENTRY_VADDR.toNat + 4 * (compile e).length ≤ 2 ^ 64 := by
    have := hfits.2
    omega
  have hcode : CodeLoaded (initialState e baseMem).mem ENTRY_VADDR (compile e) := by
    intro k hk
    exact readU32_loadBytes_encodeInstrs baseMem ENTRY_VADDR (compile e) k hk hbound
  have hmain : ([] ++ compileExpr e ++ epilogue) = compile e := by
    simp [compile]
  have hpc0 : (initialState e baseMem).pc = ENTRY_VADDR + UInt64.ofNat (4 * ([] : List Instr).length) := by
    simp [initialState]
  have hres := compileExpr_correct e ENTRY_VADDR [] epilogue (initialState e baseMem)
    rfl hpc0 hfits.1 (by simp [initialState, hsp_nat])
    (by have := hfits.2; rw [hmain]; exact this) (by rw [hmain]; exact hcode)
  rcases hres with ⟨h_halt, h_pc, h_sp, h_val, h_mem⟩
  let s1 := run (compileExpr e).length (initialState e baseMem)
  change s1.halted = false at h_halt
  change s1.pc = ENTRY_VADDR + UInt64.ofNat (4 * (([] : List Instr).length + (compileExpr e).length)) at h_pc
  change s1.sp = (initialState e baseMem).sp - 16 at h_sp
  change readU64 s1.mem ((initialState e baseMem).sp - 16) = e.eval at h_val
  change ∀ x : UInt64, (x.toNat < (initialState e baseMem).sp.toNat - 16 * e.stackSlots ∨
      (initialState e baseMem).sp.toNat ≤ x.toNat) → s1.mem x = (initialState e baseMem).mem x at h_mem
  have hcode1 : CodeLoaded s1.mem ENTRY_VADDR (compile e) := by
    apply CodeLoaded_of_mem_eq hcode hbound
    intro x hx
    apply h_mem
    left
    have := hfits.2
    simpa [initialState] using Nat.lt_of_lt_of_le hx this
  have hlen : (compile e).length = (compileExpr e).length + 4 := by
    simp [compile, epilogue]
  have hprog_bound : ENTRY_VADDR.toNat + 4 * ((compileExpr e).length + 4) < 2 ^ 64 := by
    have := hfits.2
    rw [hlen] at this
    omega
  have hpc1 : s1.pc = ENTRY_VADDR + UInt64.ofNat (4 * (compileExpr e).length) := by
    simpa using h_pc
  have hget (j : Nat) (hj : j < 4) :
      (compile e)[(compileExpr e).length + j]'(by rw [hlen]; omega) = epilogue[j]'(by simp [epilogue]; omega) := by
    simp only [compile]
    rw [List.getElem_append_right (by omega)]
    simp
  have e1 : step s1 = exec epilogue[0] s1 := by
    have h := step_at s1 (compile e) ENTRY_VADDR (compileExpr e).length h_halt hpc1 (by rw [hlen]; omega) hcode1
    have hg := hget 0 (by omega); simp only [Nat.add_zero] at hg
    rw [hg] at h
    exact h
  have e2 : step (step s1) = exec epilogue[1] (exec epilogue[0] s1) := by
    rw [e1]
    have hst : (exec epilogue[0] s1).halted = false := by
      simp only [epilogue, List.getElem_cons_zero, exec, halted_setReg, h_halt]
    have hpc' : (exec epilogue[0] s1).pc = ENTRY_VADDR + UInt64.ofNat (4 * ((compileExpr e).length + 1)) := by
      simp only [epilogue, List.getElem_cons_zero, exec, hpc1]
      exact pc_step ENTRY_VADDR (compileExpr e).length (by omega)
    have hmem : (exec epilogue[0] s1).mem = s1.mem := by
      simp only [epilogue, List.getElem_cons_zero, exec, mem_setReg]
    have h := step_at (exec epilogue[0] s1) (compile e) ENTRY_VADDR ((compileExpr e).length + 1)
      hst hpc' (by rw [hlen]; omega) (by rw [hmem]; exact hcode1)
    rw [hget 1 (by omega)] at h
    exact h
  have e3 : step (step (step s1)) = exec epilogue[2] (exec epilogue[1] (exec epilogue[0] s1)) := by
    rw [e2]
    have hst : (exec epilogue[1] (exec epilogue[0] s1)).halted = false := by
      simp only [epilogue, List.getElem_cons_zero, List.getElem_cons_succ, exec,
        halted_setRegSP, halted_setReg, h_halt]
    have hpc' : (exec epilogue[1] (exec epilogue[0] s1)).pc =
        ENTRY_VADDR + UInt64.ofNat (4 * ((compileExpr e).length + 2)) := by
      simp only [epilogue, List.getElem_cons_zero, List.getElem_cons_succ, exec, hpc1]
      rw [pc_step ENTRY_VADDR (compileExpr e).length (by omega),
          pc_step ENTRY_VADDR ((compileExpr e).length + 1) (by omega)]
    have hmem : (exec epilogue[1] (exec epilogue[0] s1)).mem = s1.mem := by
      simp only [epilogue, List.getElem_cons_zero, List.getElem_cons_succ, exec,
        mem_setRegSP, mem_setReg]
    have h := step_at (exec epilogue[1] (exec epilogue[0] s1)) (compile e) ENTRY_VADDR ((compileExpr e).length + 2)
      hst hpc' (by rw [hlen]; omega) (by rw [hmem]; exact hcode1)
    rw [hget 2 (by omega)] at h
    exact h
  have e4 : step (step (step (step s1))) =
      exec epilogue[3] (exec epilogue[2] (exec epilogue[1] (exec epilogue[0] s1))) := by
    rw [e3]
    have hst : (exec epilogue[2] (exec epilogue[1] (exec epilogue[0] s1))).halted = false := by
      simp only [epilogue, List.getElem_cons_zero, List.getElem_cons_succ, exec,
        halted_setReg, halted_setRegSP, h_halt]
    have hpc' : (exec epilogue[2] (exec epilogue[1] (exec epilogue[0] s1))).pc =
        ENTRY_VADDR + UInt64.ofNat (4 * ((compileExpr e).length + 3)) := by
      simp only [epilogue, List.getElem_cons_zero, List.getElem_cons_succ, exec, hpc1]
      rw [pc_step ENTRY_VADDR (compileExpr e).length (by omega),
          pc_step ENTRY_VADDR ((compileExpr e).length + 1) (by omega),
          pc_step ENTRY_VADDR ((compileExpr e).length + 2) (by omega)]
    have hmem : (exec epilogue[2] (exec epilogue[1] (exec epilogue[0] s1))).mem = s1.mem := by
      simp only [epilogue, List.getElem_cons_zero, List.getElem_cons_succ, exec,
        mem_setReg, mem_setRegSP]
    have h := step_at (exec epilogue[2] (exec epilogue[1] (exec epilogue[0] s1))) (compile e) ENTRY_VADDR
      ((compileExpr e).length + 3) hst hpc' (by rw [hlen]; omega) (by rw [hmem]; exact hcode1)
    rw [hget 3 (by omega)] at h
    exact h
  simp only [compileSteps, run_add]
  have hrun4 : run 4 s1 = step (step (step (step s1))) := rfl
  rw [hrun4, e4]
  simp only [epilogue, List.getElem_cons_zero, List.getElem_cons_succ, exec, execSvc,
    getReg_setPc, getRegSP_SP,
    show UInt64.ofNat ((0#12).toNat * 8) = 0 from rfl,
    show (0#16 != 0#16) = false from rfl,
    show UInt64.ofNat (94#16).toNat <<< UInt64.ofNat ((0#2).toNat * 16) = 94 from rfl,
    show ((94 : UInt64) == 94) = true from rfl,
    UInt64.add_zero, h_sp, h_val, Bool.false_eq_true, ↓reduceIte,
    getReg_setReg_same _ X8 _ (by decide),
    getReg_setReg_ne _ X8 X0 _ (by decide),
    getReg_setRegSP_SP _ X0 _ (by decide),
    getReg_setReg_same _ X0 _ (by decide)]
  exact ⟨trivial, trivial⟩

#print axioms compile_correct

end Arm64.Demo
