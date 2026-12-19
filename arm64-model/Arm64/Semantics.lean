-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

import Arm64.Isa

namespace Arm64

/-- User-mode AArch64 machine state. -/
structure State where
  regs : Fin 31 → UInt64
  sp : UInt64
  pc : UInt64
  flagN : Bool := false
  flagZ : Bool := false
  flagC : Bool := false
  flagV : Bool := false
  mem : UInt64 → UInt8
  halted : Bool := false
  exitCode : UInt8 := 0
  stdout : List UInt8 := []

def State.getReg (s : State) (r : Reg) : UInt64 :=
  if h : r.toNat < 31 then s.regs ⟨r.toNat, h⟩ else 0

def State.setReg (s : State) (r : Reg) (v : UInt64) : State :=
  if h : r.toNat < 31 then
    { s with regs := fun i => if i = ⟨r.toNat, h⟩ then v else s.regs i }
  else
    s

def State.getRegSP (s : State) (r : Reg) : UInt64 :=
  if r.toNat = 31 then s.sp else s.getReg r

def State.setRegSP (s : State) (r : Reg) (v : UInt64) : State :=
  if r.toNat = 31 then { s with sp := v } else s.setReg r v

@[simp]
theorem getReg_setReg_same (s : State) (r : Reg) (v : UInt64) (_hr : r.toNat < 31) :
    (s.setReg r v).getReg r = v := by
  simp [State.setReg, State.getReg, _hr]

@[simp]
theorem getReg_setReg_ne (s : State) (r r' : Reg) (v : UInt64) (hne : r ≠ r') :
    (s.setReg r v).getReg r' = s.getReg r' := by
  simp only [State.setReg, State.getReg]
  split
  · next h =>
    split
    · next h' =>
      have hnat : r.toNat ≠ r'.toNat := fun heq => hne (BitVec.eq_of_toNat_eq heq)
      simp [Fin.ext_iff, Ne.symm hnat]
    · rfl
  · rfl

@[simp]
theorem getReg_setRegSP_31 (s : State) (r : Reg) (v : UInt64) (_hr : r.toNat < 31) :
    (s.setRegSP 31#5 v).getReg r = s.getReg r := by
  simp [State.setRegSP, State.getReg]

@[simp]
theorem sp_setReg (s : State) (r : Reg) (v : UInt64) :
    (s.setReg r v).sp = s.sp := by
  simp only [State.setReg]
  split <;> rfl

@[simp]
theorem pc_setReg (s : State) (r : Reg) (v : UInt64) :
    (s.setReg r v).pc = s.pc := by
  simp only [State.setReg]
  split <;> rfl

@[simp]
theorem mem_setReg (s : State) (r : Reg) (v : UInt64) :
    (s.setReg r v).mem = s.mem := by
  simp only [State.setReg]
  split <;> rfl

@[simp]
theorem halted_setReg (s : State) (r : Reg) (v : UInt64) :
    (s.setReg r v).halted = s.halted := by
  simp only [State.setReg]
  split <;> rfl

@[simp]
theorem getReg_setRegSP_same_lt (s : State) (r : Reg) (v : UInt64) (hr : r.toNat < 31) :
    (s.setRegSP r v).getReg r = v := by
  have hne : r.toNat ≠ 31 := by omega
  simp [State.setRegSP, hne, hr]

/-- Writes one byte into memory. -/
def writeByte (mem : UInt64 → UInt8) (addr : UInt64) (b : UInt8) : UInt64 → UInt8 :=
  fun x => if x = addr then b else mem x

def u32ToBytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8,
    (w >>> 8).toUInt8,
    (w >>> 16).toUInt8,
    (w >>> 24).toUInt8 ]

def u64ToBytesLE (w : UInt64) : List UInt8 :=
  [ w.toUInt8,
    (w >>> 8).toUInt8,
    (w >>> 16).toUInt8,
    (w >>> 24).toUInt8,
    (w >>> 32).toUInt8,
    (w >>> 40).toUInt8,
    (w >>> 48).toUInt8,
    (w >>> 56).toUInt8 ]

def readU32 (mem : UInt64 → UInt8) (a : UInt64) : UInt32 :=
  (mem a).toUInt32 |||
  ((mem (a + 1)).toUInt32 <<< 8) |||
  ((mem (a + 2)).toUInt32 <<< 16) |||
  ((mem (a + 3)).toUInt32 <<< 24)

def readU64 (mem : UInt64 → UInt8) (a : UInt64) : UInt64 :=
  (mem a).toUInt64 |||
  ((mem (a + 1)).toUInt64 <<< 8) |||
  ((mem (a + 2)).toUInt64 <<< 16) |||
  ((mem (a + 3)).toUInt64 <<< 24) |||
  ((mem (a + 4)).toUInt64 <<< 32) |||
  ((mem (a + 5)).toUInt64 <<< 40) |||
  ((mem (a + 6)).toUInt64 <<< 48) |||
  ((mem (a + 7)).toUInt64 <<< 56)

def writeU32 (mem : UInt64 → UInt8) (a : UInt64) (v : UInt32) : UInt64 → UInt8 :=
  let m0 := writeByte mem a v.toUInt8
  let m1 := writeByte m0 (a + 1) (v >>> 8).toUInt8
  let m2 := writeByte m1 (a + 2) (v >>> 16).toUInt8
  writeByte m2 (a + 3) (v >>> 24).toUInt8

def writeU64 (mem : UInt64 → UInt8) (a v : UInt64) : UInt64 → UInt8 :=
  let m0 := writeByte mem a v.toUInt8
  let m1 := writeByte m0 (a + 1) (v >>> 8).toUInt8
  let m2 := writeByte m1 (a + 2) (v >>> 16).toUInt8
  let m3 := writeByte m2 (a + 3) (v >>> 24).toUInt8
  let m4 := writeByte m3 (a + 4) (v >>> 32).toUInt8
  let m5 := writeByte m4 (a + 5) (v >>> 40).toUInt8
  let m6 := writeByte m5 (a + 6) (v >>> 48).toUInt8
  writeByte m6 (a + 7) (v >>> 56).toUInt8

def loadBytes (mem : UInt64 → UInt8) (base : UInt64) : List UInt8 → (UInt64 → UInt8)
  | [] => mem
  | b :: rest => loadBytes (writeByte mem base b) (base + 1) rest

def encodeInstrs (instrs : List Instr) : List UInt8 :=
  instrs.flatMap (fun i => u32ToBytesLE (encode i))

private theorem mod256_32 (x : BitVec 32) : x % 256#32 = (x.setWidth 8).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (show x.toNat % 256 < 2 ^ 32 by omega)]

private theorem mod256_64 (x : BitVec 64) : x % 256#64 = (x.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt (show x.toNat % 256 < 2 ^ 64 by omega)]

theorem u32_reassemble (w : UInt32) :
    w.toUInt8.toUInt32 |||
    ((w >>> 8).toUInt8.toUInt32 <<< 8) |||
    ((w >>> 16).toUInt8.toUInt32 <<< 16) |||
    ((w >>> 24).toUInt8.toUInt32 <<< 24) = w := by
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toUInt32_toUInt8,
             UInt32.toBitVec_mod, UInt32.toBitVec_shiftRight, UInt32.toBitVec_ofNat,
             mod256_32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals first | omega | simp

theorem u64_reassemble (v : UInt64) :
    v.toUInt8.toUInt64 |||
    ((v >>> 8).toUInt8.toUInt64 <<< 8) |||
    ((v >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((v >>> 24).toUInt8.toUInt64 <<< 24) |||
    ((v >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((v >>> 40).toUInt8.toUInt64 <<< 40) |||
    ((v >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((v >>> 56).toUInt8.toUInt64 <<< 56) = v := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toUInt64_toUInt8,
             UInt64.toBitVec_mod, UInt64.toBitVec_shiftRight, UInt64.toBitVec_ofNat,
             mod256_64]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  all_goals first | omega | simp

theorem u64_add_ne {a : UInt64} {i j : Nat}
    (_ha : a.toNat + 8 < 2 ^ 64) (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    a + UInt64.ofNat i ≠ a + UInt64.ofNat j := by
  intro h
  have hnat := congrArg UInt64.toNat h
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] at hnat
  omega

private theorem ofNat_0 : UInt64.ofNat 0 = 0 := rfl
private theorem ofNat_1 : UInt64.ofNat 1 = 1 := rfl
private theorem ofNat_2 : UInt64.ofNat 2 = 2 := rfl
private theorem ofNat_3 : UInt64.ofNat 3 = 3 := rfl
private theorem ofNat_4 : UInt64.ofNat 4 = 4 := rfl
private theorem ofNat_5 : UInt64.ofNat 5 = 5 := rfl
private theorem ofNat_6 : UInt64.ofNat 6 = 6 := rfl
private theorem ofNat_7 : UInt64.ofNat 7 = 7 := rfl

theorem readU64_writeU64_self (mem : UInt64 → UInt8) (a v : UInt64)
    (ha : a.toNat + 8 < 2 ^ 64) :
    readU64 (writeU64 mem a v) a = v := by
  have h1 := u64_add_ne ha (i := 0) (j := 1) (by omega) (by omega) (by omega)
  rw [ofNat_0, UInt64.add_zero, ofNat_1] at h1
  have h02 := u64_add_ne ha (i := 0) (j := 2) (by omega) (by omega) (by omega)
  have h03 := u64_add_ne ha (i := 0) (j := 3) (by omega) (by omega) (by omega)
  have h04 := u64_add_ne ha (i := 0) (j := 4) (by omega) (by omega) (by omega)
  have h05 := u64_add_ne ha (i := 0) (j := 5) (by omega) (by omega) (by omega)
  have h06 := u64_add_ne ha (i := 0) (j := 6) (by omega) (by omega) (by omega)
  have h07 := u64_add_ne ha (i := 0) (j := 7) (by omega) (by omega) (by omega)
  have h12 := u64_add_ne ha (i := 1) (j := 2) (by omega) (by omega) (by omega)
  have h13 := u64_add_ne ha (i := 1) (j := 3) (by omega) (by omega) (by omega)
  have h14 := u64_add_ne ha (i := 1) (j := 4) (by omega) (by omega) (by omega)
  have h15 := u64_add_ne ha (i := 1) (j := 5) (by omega) (by omega) (by omega)
  have h16 := u64_add_ne ha (i := 1) (j := 6) (by omega) (by omega) (by omega)
  have h17 := u64_add_ne ha (i := 1) (j := 7) (by omega) (by omega) (by omega)
  have h23 := u64_add_ne ha (i := 2) (j := 3) (by omega) (by omega) (by omega)
  have h24 := u64_add_ne ha (i := 2) (j := 4) (by omega) (by omega) (by omega)
  have h25 := u64_add_ne ha (i := 2) (j := 5) (by omega) (by omega) (by omega)
  have h26 := u64_add_ne ha (i := 2) (j := 6) (by omega) (by omega) (by omega)
  have h27 := u64_add_ne ha (i := 2) (j := 7) (by omega) (by omega) (by omega)
  have h34 := u64_add_ne ha (i := 3) (j := 4) (by omega) (by omega) (by omega)
  have h35 := u64_add_ne ha (i := 3) (j := 5) (by omega) (by omega) (by omega)
  have h36 := u64_add_ne ha (i := 3) (j := 6) (by omega) (by omega) (by omega)
  have h37 := u64_add_ne ha (i := 3) (j := 7) (by omega) (by omega) (by omega)
  have h45 := u64_add_ne ha (i := 4) (j := 5) (by omega) (by omega) (by omega)
  have h46 := u64_add_ne ha (i := 4) (j := 6) (by omega) (by omega) (by omega)
  have h47 := u64_add_ne ha (i := 4) (j := 7) (by omega) (by omega) (by omega)
  have h56 := u64_add_ne ha (i := 5) (j := 6) (by omega) (by omega) (by omega)
  have h57 := u64_add_ne ha (i := 5) (j := 7) (by omega) (by omega) (by omega)
  have h67 := u64_add_ne ha (i := 6) (j := 7) (by omega) (by omega) (by omega)
  simp only [ofNat_0, ofNat_1, ofNat_2, ofNat_3, ofNat_4, ofNat_5, ofNat_6, ofNat_7, UInt64.add_zero] at h02 h03 h04 h05 h06 h07 h12 h13 h14 h15 h16 h17 h23 h24 h25 h26 h27 h34 h35 h36 h37 h45 h46 h47 h56 h57 h67
  simp only [readU64, writeU64, writeByte,
    h1, h02, h03, h04, h05, h06, h07,
    h12, h13, h14, h15, h16, h17,
    h23, h24, h25, h26, h27,
    h34, h35, h36, h37,
    h45, h46, h47,
    h56, h57,
    h67,
    ↓reduceIte]
  exact u64_reassemble v

theorem writeU64_outside (mem : UInt64 → UInt8) (a v x : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hout : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    writeU64 mem a v x = mem x := by
  have hne : ∀ k : Nat, k < 8 → x ≠ a + UInt64.ofNat k := by
    intro k hk heq
    have hnat := congrArg UInt64.toNat heq
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat'] at hnat
    omega
  have h0 := hne 0 (by omega); simp only [ofNat_0, UInt64.add_zero] at h0
  have h1 := hne 1 (by omega); rw [ofNat_1] at h1
  have h2 := hne 2 (by omega); rw [ofNat_2] at h2
  have h3 := hne 3 (by omega); rw [ofNat_3] at h3
  have h4 := hne 4 (by omega); rw [ofNat_4] at h4
  have h5 := hne 5 (by omega); rw [ofNat_5] at h5
  have h6 := hne 6 (by omega); rw [ofNat_6] at h6
  have h7 := hne 7 (by omega); rw [ofNat_7] at h7
  simp [writeU64, writeByte, h0, h1, h2, h3, h4, h5, h6, h7]

theorem readU64_writeU64_disjoint (mem : UInt64 → UInt8) (a v b : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (hdisj : b.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ b.toNat) :
    readU64 (writeU64 mem a v) b = readU64 mem b := by
  have hk : ∀ k : Nat, k < 8 → writeU64 mem a v (b + UInt64.ofNat k) = mem (b + UInt64.ofNat k) := by
    intro k hk
    apply writeU64_outside mem a v (b + UInt64.ofNat k) ha
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have k0 := hk 0 (by omega); simp only [ofNat_0, UInt64.add_zero] at k0
  have k1 := hk 1 (by omega); rw [ofNat_1] at k1
  have k2 := hk 2 (by omega); rw [ofNat_2] at k2
  have k3 := hk 3 (by omega); rw [ofNat_3] at k3
  have k4 := hk 4 (by omega); rw [ofNat_4] at k4
  have k5 := hk 5 (by omega); rw [ofNat_5] at k5
  have k6 := hk 6 (by omega); rw [ofNat_6] at k6
  have k7 := hk 7 (by omega); rw [ofNat_7] at k7
  simp [readU64, k0, k1, k2, k3, k4, k5, k6, k7]

theorem readU32_writeU64_disjoint (mem : UInt64 → UInt8) (a v pc : UInt64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hpc : pc.toNat + 4 ≤ 2 ^ 64)
    (hdisj : pc.toNat + 4 ≤ a.toNat ∨ a.toNat + 8 ≤ pc.toNat) :
    readU32 (writeU64 mem a v) pc = readU32 mem pc := by
  have hk : ∀ k : Nat, k < 4 → writeU64 mem a v (pc + UInt64.ofNat k) = mem (pc + UInt64.ofNat k) := by
    intro k hk
    apply writeU64_outside mem a v (pc + UInt64.ofNat k) ha
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have k0 := hk 0 (by omega); simp only [ofNat_0, UInt64.add_zero] at k0
  have k1 := hk 1 (by omega); rw [ofNat_1] at k1
  have k2 := hk 2 (by omega); rw [ofNat_2] at k2
  have k3 := hk 3 (by omega); rw [ofNat_3] at k3
  simp [readU32, k0, k1, k2, k3]

theorem loadBytes_outside (mem : UInt64 → UInt8) (base : UInt64) (bs : List UInt8) (x : UInt64)
    (hbase : base.toNat + bs.length ≤ 2 ^ 64)
    (hout : x.toNat < base.toNat ∨ base.toNat + bs.length ≤ x.toNat) :
    loadBytes mem base bs x = mem x := by
  induction bs generalizing mem base with
  | nil => rfl
  | cons b rest ih =>
    simp only [loadBytes]
    have hne : x ≠ base := by
      intro heq
      have hnat := congrArg UInt64.toNat heq
      simp only [List.length_cons] at hout
      omega
    cases rest with
    | nil =>
      simp [loadBytes, writeByte, hne]
    | cons b2 rest2 =>
      have hnext : (base + 1).toNat = base.toNat + 1 := by
        simp only [UInt64.toNat_add, UInt64.toNat_one]
        simp only [List.length_cons] at hbase
        omega
      have hrest : (base + 1).toNat + (b2 :: rest2).length ≤ 2 ^ 64 := by
        simp only [List.length_cons] at *
        omega
      have hout' : x.toNat < (base + 1).toNat ∨ (base + 1).toNat + (b2 :: rest2).length ≤ x.toNat := by
        simp only [List.length_cons] at *
        omega
      rw [ih (writeByte mem base b) (base + 1) hrest hout']
      simp [writeByte, hne]

theorem loadBytes_at (mem : UInt64 → UInt8) (base : UInt64) (bs : List UInt8) (i : Nat)
    (hi : i < bs.length) (hbase : base.toNat + bs.length ≤ 2 ^ 64) :
    loadBytes mem base bs (base + UInt64.ofNat i) = bs[i] := by
  induction bs generalizing mem base i with
  | nil => contradiction
  | cons b rest ih =>
    cases i with
    | zero =>
      simp only [ofNat_0, UInt64.add_zero, loadBytes, List.getElem_cons_zero]
      cases rest with
      | nil => simp [loadBytes, writeByte]
      | cons b2 rest2 =>
        have hnext : (base + 1).toNat = base.toNat + 1 := by
          simp only [UInt64.toNat_add, UInt64.toNat_one]
          simp only [List.length_cons] at hbase
          omega
        have hrest : (base + 1).toNat + (b2 :: rest2).length ≤ 2 ^ 64 := by
          simp only [List.length_cons] at *
          omega
        rw [loadBytes_outside (writeByte mem base b) (base + 1) (b2 :: rest2) base hrest (by omega)]
        simp [writeByte]
    | succ i' =>
      simp only [loadBytes, List.getElem_cons_succ]
      have hlen : rest.length ≥ 1 := by
        simp only [List.length_cons] at hi
        omega
      have hnext : (base + 1).toNat = base.toNat + 1 := by
        simp only [UInt64.toNat_add, UInt64.toNat_one]
        simp only [List.length_cons] at hbase
        omega
      have hrest : (base + 1).toNat + rest.length ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hbase
        omega
      have haddr : base + UInt64.ofNat (i' + 1) = (base + 1) + UInt64.ofNat i' := by
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_one]
        simp only [List.length_cons] at hbase hi
        omega
      rw [haddr]
      exact ih (writeByte mem base b) (base + 1) i' (by simpa using hi) hrest

theorem loadBytes_append (mem : UInt64 → UInt8) (base : UInt64) (xs ys : List UInt8) :
    loadBytes mem base (xs ++ ys) =
      loadBytes (loadBytes mem base xs) (base + UInt64.ofNat xs.length) ys := by
  induction xs generalizing mem base with
  | nil => simp [loadBytes]
  | cons x rest ih =>
    simp only [List.cons_append, loadBytes, List.length_cons]
    rw [ih (writeByte mem base x) (base + 1)]
    have haddr : (base + 1) + UInt64.ofNat rest.length = base + UInt64.ofNat (rest.length + 1) := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_one]
      omega
    rw [haddr]

theorem encodeInstrs_length (instrs : List Instr) :
    (encodeInstrs instrs).length = 4 * instrs.length := by
  induction instrs with
  | nil => rfl
  | cons i rest ih =>
    change (u32ToBytesLE (encode i) ++ encodeInstrs rest).length = 4 * (rest.length + 1)
    rw [List.length_append, ih]
    simp [u32ToBytesLE]
    omega

theorem encodeInstrs_append (xs ys : List Instr) :
    encodeInstrs (xs ++ ys) = encodeInstrs xs ++ encodeInstrs ys := by
  simp [encodeInstrs, List.flatMap_append]

theorem readU32_u32ToBytesLE (mem : UInt64 → UInt8) (base : UInt64) (w : UInt32)
    (hbase : base.toNat + 4 ≤ 2 ^ 64) :
    readU32 (loadBytes mem base (u32ToBytesLE w)) base = w := by
  have h0 := loadBytes_at mem base (u32ToBytesLE w) 0 (by simp [u32ToBytesLE]) (by simpa [u32ToBytesLE] using hbase)
  have h1 := loadBytes_at mem base (u32ToBytesLE w) 1 (by simp [u32ToBytesLE]) (by simpa [u32ToBytesLE] using hbase)
  have h2 := loadBytes_at mem base (u32ToBytesLE w) 2 (by simp [u32ToBytesLE]) (by simpa [u32ToBytesLE] using hbase)
  have h3 := loadBytes_at mem base (u32ToBytesLE w) 3 (by simp [u32ToBytesLE]) (by simpa [u32ToBytesLE] using hbase)
  rw [ofNat_0, UInt64.add_zero] at h0
  rw [ofNat_1] at h1
  rw [ofNat_2] at h2
  rw [ofNat_3] at h3
  rw [readU32, h0, h1, h2, h3]
  simp only [u32ToBytesLE, List.getElem_cons_zero, List.getElem_cons_succ]
  exact u32_reassemble w

theorem readU32_loadBytes_encodeInstrs (mem : UInt64 → UInt8) (base : UInt64)
    (instrs : List Instr) (k : Nat) (hk : k < instrs.length)
    (hbase : base.toNat + 4 * instrs.length ≤ 2 ^ 64) :
    readU32 (loadBytes mem base (encodeInstrs instrs)) (base + UInt64.ofNat (4 * k)) =
      encode instrs[k] := by
  induction instrs generalizing mem base k with
  | nil => contradiction
  | cons hd tl ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, ofNat_0, UInt64.add_zero, List.getElem_cons_zero]
      have hsplit : encodeInstrs (hd :: tl) = u32ToBytesLE (encode hd) ++ encodeInstrs tl := rfl
      rw [hsplit, loadBytes_append]
      have hlen_tl : (encodeInstrs tl).length = 4 * tl.length := encodeInstrs_length tl
      have hlen_hd : (u32ToBytesLE (encode hd)).length = 4 := rfl
      rw [hlen_hd]
      cases tl with
      | nil =>
        simp only [encodeInstrs, List.flatMap_nil, loadBytes]
        exact readU32_u32ToBytesLE mem base (encode hd) (by simp at hbase; omega)
      | cons hd2 tl2 =>
        have hnext : (base + UInt64.ofNat 4).toNat = base.toNat + 4 := by
          rw [UInt64.toNat_add, UInt64.toNat_ofNat']
          simp only [List.length_cons] at hbase
          omega
        have htl_bound : (base + UInt64.ofNat 4).toNat + (encodeInstrs (hd2 :: tl2)).length ≤ 2 ^ 64 := by
          rw [encodeInstrs_length]
          simp only [List.length_cons] at *
          omega
        have hdisj : ∀ j : Nat, j < 4 →
            loadBytes (loadBytes mem base (u32ToBytesLE (encode hd)))
              (base + UInt64.ofNat 4) (encodeInstrs (hd2 :: tl2)) (base + UInt64.ofNat j) =
            loadBytes mem base (u32ToBytesLE (encode hd)) (base + UInt64.ofNat j) := by
          intro j hj
          apply loadBytes_outside
          · exact htl_bound
          · simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
            omega
        have j0 := hdisj 0 (by omega); rw [ofNat_0, UInt64.add_zero] at j0
        have j1 := hdisj 1 (by omega); rw [ofNat_1] at j1
        have j2 := hdisj 2 (by omega); rw [ofNat_2] at j2
        have j3 := hdisj 3 (by omega); rw [ofNat_3] at j3
        rw [readU32, j0, j1, j2, j3]
        exact readU32_u32ToBytesLE mem base (encode hd) (by simp at hbase; omega)
    | succ k' =>
      have hsplit : encodeInstrs (hd :: tl) = u32ToBytesLE (encode hd) ++ encodeInstrs tl := rfl
      rw [hsplit, loadBytes_append]
      have hlen_hd : (u32ToBytesLE (encode hd)).length = 4 := rfl
      rw [hlen_hd]
      have hlen_tl : tl.length ≥ 1 := by
        simp only [List.length_cons] at hk
        omega
      have hnext : (base + UInt64.ofNat 4).toNat = base.toNat + 4 := by
        rw [UInt64.toNat_add, UInt64.toNat_ofNat']
        simp only [List.length_cons] at hbase
        omega
      have htl_bound : (base + UInt64.ofNat 4).toNat + 4 * tl.length ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hbase
        omega
      have haddr : base + UInt64.ofNat (4 * (k' + 1)) =
          (base + UInt64.ofNat 4) + UInt64.ofNat (4 * k') := by
        apply UInt64.toNat_inj.mp
        simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
        simp only [List.length_cons] at hbase hk
        omega
      rw [haddr]
      exact ih (loadBytes mem base (u32ToBytesLE (encode hd)))
        (base + UInt64.ofNat 4) k' (by simpa using hk) htl_bound

def evalCond (cond : Cond) (s : State) : Bool :=
  match cond.toNat with
  | 0  => s.flagZ
  | 1  => !s.flagZ
  | 2  => s.flagC
  | 3  => !s.flagC
  | 4  => s.flagN
  | 5  => !s.flagN
  | 6  => s.flagV
  | 7  => !s.flagV
  | 8  => s.flagC && !s.flagZ
  | 9  => !(s.flagC && !s.flagZ)
  | 10 => s.flagN == s.flagV
  | 11 => s.flagN != s.flagV
  | 12 => !s.flagZ && (s.flagN == s.flagV)
  | 13 => !(!s.flagZ && (s.flagN == s.flagV))
  | _  => true

def readBytes (mem : UInt64 → UInt8) (addr : UInt64) : Nat → List UInt8
  | 0 => []
  | n + 1 => mem addr :: readBytes mem (addr + 1) n

def execSvc (imm16 : BitVec 16) (s : State) : State :=
  if imm16 != 0#16 then
    { s with halted := true, exitCode := 1 }
  else
    let nr := s.getReg X8
    if nr == 94 then
      { s with halted := true, exitCode := (s.getReg X0).toUInt8 }
    else if nr == 64 then
      let fd := s.getReg X0
      let buf := s.getReg X1
      let len := s.getReg X2
      if fd == 1 then
        let out := s.stdout ++ readBytes s.mem buf len.toNat
        { (s.setReg X0 len) with stdout := out, pc := s.pc + 4 }
      else
        { (s.setReg X0 (0 - 1)) with pc := s.pc + 4 }
    else
      { s with halted := true, exitCode := 1 }

def exec (i : Instr) (s : State) : State :=
  match i with
  | .movz rd imm16 hw =>
    let val := UInt64.ofNat imm16.toNat <<< UInt64.ofNat (hw.toNat * 16)
    { (s.setReg rd val) with pc := s.pc + 4 }
  | .movk rd imm16 hw =>
    let shift := UInt64.ofNat (hw.toNat * 16)
    let mask := ~~~((0xffff : UInt64) <<< shift)
    let old := s.getReg rd
    let val := (old &&& mask) ||| (UInt64.ofNat imm16.toNat <<< shift)
    { (s.setReg rd val) with pc := s.pc + 4 }
  | .addImm rd rn imm12 sh =>
    let imm := UInt64.ofNat imm12.toNat <<< (if sh == 1#1 then 12 else 0)
    let res := s.getRegSP rn + imm
    { (s.setRegSP rd res) with pc := s.pc + 4 }
  | .subImm rd rn imm12 sh =>
    let imm := UInt64.ofNat imm12.toNat <<< (if sh == 1#1 then 12 else 0)
    let res := s.getRegSP rn - imm
    { (s.setRegSP rd res) with pc := s.pc + 4 }
  | .subsImm rd rn imm12 sh =>
    let a := s.getRegSP rn
    let b := UInt64.ofNat imm12.toNat <<< (if sh == 1#1 then 12 else 0)
    let res := a - b
    let n := (res >>> 63) == 1
    let z := res == 0
    let c := a >= b
    let aNeg := (a >>> 63) == 1
    let bNeg := (b >>> 63) == 1
    let v := (aNeg != bNeg) && (n != aNeg)
    { (s.setReg rd res) with flagN := n, flagZ := z, flagC := c, flagV := v, pc := s.pc + 4 }
  | .addReg rd rn rm =>
    let res := s.getReg rn + s.getReg rm
    { (s.setReg rd res) with pc := s.pc + 4 }
  | .subReg rd rn rm =>
    let res := s.getReg rn - s.getReg rm
    { (s.setReg rd res) with pc := s.pc + 4 }
  | .mul rd rn rm =>
    let res := s.getReg rn * s.getReg rm
    { (s.setReg rd res) with pc := s.pc + 4 }
  | .andReg rd rn rm =>
    { (s.setReg rd (s.getReg rn &&& s.getReg rm)) with pc := s.pc + 4 }
  | .orrReg rd rn rm =>
    { (s.setReg rd (s.getReg rn ||| s.getReg rm)) with pc := s.pc + 4 }
  | .eorReg rd rn rm =>
    { (s.setReg rd (s.getReg rn ^^^ s.getReg rm)) with pc := s.pc + 4 }
  | .lslReg rd rn rm =>
    let sh := s.getReg rm &&& 63
    { (s.setReg rd (s.getReg rn <<< sh)) with pc := s.pc + 4 }
  | .lsrReg rd rn rm =>
    let sh := s.getReg rm &&& 63
    { (s.setReg rd (s.getReg rn >>> sh)) with pc := s.pc + 4 }
  | .udiv rd rn rm =>
    let d := s.getReg rm
    let res := if d == 0 then 0 else s.getReg rn / d
    { (s.setReg rd res) with pc := s.pc + 4 }
  | .cmpReg rn rm =>
    let a := s.getReg rn
    let b := s.getReg rm
    let res := a - b
    let n := (res >>> 63) == 1
    let z := res == 0
    let c := a >= b
    let aNeg := (a >>> 63) == 1
    let bNeg := (b >>> 63) == 1
    let v := (aNeg != bNeg) && (n != aNeg)
    { s with flagN := n, flagZ := z, flagC := c, flagV := v, pc := s.pc + 4 }
  | .ldr64 rt rn imm12 =>
    let addr := s.getRegSP rn + UInt64.ofNat (imm12.toNat * 8)
    { (s.setReg rt (readU64 s.mem addr)) with pc := s.pc + 4 }
  | .str64 rt rn imm12 =>
    let addr := s.getRegSP rn + UInt64.ofNat (imm12.toNat * 8)
    { s with mem := writeU64 s.mem addr (s.getReg rt), pc := s.pc + 4 }
  | .str32 rt rn imm12 =>
    let addr := s.getRegSP rn + UInt64.ofNat (imm12.toNat * 4)
    { s with mem := writeU32 s.mem addr (s.getReg rt).toUInt32, pc := s.pc + 4 }
  | .b imm26 =>
    let off := UInt64.ofBitVec ((imm26 ++ 0#2).signExtend 64)
    { s with pc := s.pc + off }
  | .bl imm26 =>
    let off := UInt64.ofBitVec ((imm26 ++ 0#2).signExtend 64)
    { (s.setReg X30 (s.pc + 4)) with pc := s.pc + off }
  | .bCond cond imm19 =>
    if evalCond cond s then
      let off := UInt64.ofBitVec ((imm19 ++ 0#2).signExtend 64)
      { s with pc := s.pc + off }
    else
      { s with pc := s.pc + 4 }
  | .svc imm16 => execSvc imm16 s
  | .hvc imm16 =>
    if imm16 == 0#16 && s.getReg X0 == 0x84000008 then
      { s with halted := true, exitCode := 0 }
    else
      { s with halted := true, exitCode := 1 }
  | .ret rn => { s with pc := s.getReg rn }

def step (s : State) : State :=
  if s.halted then s
  else
    match decode (readU32 s.mem s.pc) with
    | some instr => exec instr s
    | none => { s with halted := true, exitCode := 255 }

def run : Nat → State → State
  | 0, s => s
  | n + 1, s => run n (step s)

theorem run_add (m n : Nat) (s : State) :
    run (m + n) s = run n (run m s) := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (step s)

end Arm64
