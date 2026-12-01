/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmTrip
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue

@[expose] public section

set_option autoImplicit false

/-!
# `mpn_mul_basecase_am` computes the schoolbook product

The decoded program `MpnMulAmShipped.amDec` is run on the address machine `aMachine`. One
inner trip (`MpnMulAmShipped.amInner`, one `addmul_1` position) performs
`MpnMulBasecaseFrontEmit.bcStep` on the words of the output array (`mul_trip`); the inner
loop performs the row `bcRow`, the outer loop the fold `bcFold`.

## The state of the loops

At the head of an inner trip the registers hold the frame base `%rsp = SP`, `%rdi = un`,
`%r10 = t` (the inner index), `%r11` the inner count and `%r8` the outer count; the frame
words hold the pointers (`rp` at `104`, `up` at `96`, `vp` at `-8`), `vn` at `24`, the row
index `jd` at `0` and the callee-saved registers at `48`–`88` (`MulMem.saved`); the words of
`up` and `vp` are unchanged; the `un + vn + 1` words of `rp` hold the accumulator. An inner
trip writes the frame words `-128`, `8` and `16` only.

Elaboration takes about 1 s: the trip is one declaration over six segment lemmas.

## Main results

* `mul_trip`: one inner trip is `bcStep` on the accumulator words.
* `inner_loop`, `outer_loop`: the row `bcRow` and the fold `bcFold`.
* `pre_run`, `post_run`: the prologue and the epilogue.
* `mul_halts`: the program halts with `bcFold` of the entry words in `rp`, `%rsp` and the
  callee-saved registers restored, the memory kept outside the frame and `rp`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmTrip
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr memGetDyn_arr mulx_hi masked_limb ix_ofNat_add cnt_dec cnt_dec1 ofNat_eq_zero_iff
   eA_lea_self rd_at wordsOf calleeSavedL InOutB head_run)
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect (memGetDyn memSetDyn memGetDyn_memSetDyn)
open CatCrypt.Crypto.SecureCompilation.FieldReduceIdioms (bSltu)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (mulHiW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseFrontEmit
  (bcStep bcLimb mulAddLimb bcPartial bcRow bcFold bcPartial_succ bcFold_succ)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

/-! ## 1. The frame -/

/-- The frame words of the callee-saved registers. -/
def savedOffs : List Int := [48, 56, 64, 72, 80, 88]

/-- The frame words an inner trip does not write, by offset from the frame base. -/
def keepOffs : List Int := [-24, -16, -8, 0, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104]

/-- The frame words an inner trip writes. -/
def tripOffs : List Int := [-128, 8, 16]

/-- All frame words of the function. -/
def slotOffs : List Int := keepOffs ++ tripOffs

theorem keep_trip_far : ∀ a ∈ keepOffs, ∀ b ∈ tripOffs,
    8 ≤ (b - a).natAbs ∧ (b - a).natAbs ≤ 2 ^ 64 - 8 := by decide

theorem saved_keep : ∀ a ∈ savedOffs, a ∈ keepOffs := by decide

theorem keep_jd_far : ∀ a ∈ keepOffs, a ≠ 0 →
    8 ≤ (0 - a).natAbs ∧ (0 - a).natAbs ≤ 2 ^ 64 - 8 := by decide

/-- The `240` bytes of the frame: from `SP - 128` (the lowest word the function writes) to
    `SP + 112` (the entry stack pointer). -/
def InFrB (SP x : BitVec 64) : Prop := (x - at' SP (-128)).toNat < 240

/-- **Word-level separation.** The words of `rp` (`un + vn + 1` of them) are pairwise
    disjoint and disjoint from the frame words and from the words of `up` and `vp`, which are
    disjoint from the frame words. -/
structure MulSep (SP RP UP VP : BitVec 64) (un vn : Nat) : Prop where
  rr : ∀ i j, i ≤ un + vn → j ≤ un + vn → i ≠ j →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix RP (BitVec.ofNat 64 j))
  rs : ∀ i, i ≤ un + vn → ∀ o ∈ slotOffs, Disjoint8 (ix RP (BitVec.ofNat 64 i)) (at' SP o)
  ru : ∀ i j, i ≤ un + vn → j < un →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix UP (BitVec.ofNat 64 j))
  rv : ∀ i j, i ≤ un + vn → j < vn →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix VP (BitVec.ofNat 64 j))
  us : ∀ j, j < un → ∀ o ∈ slotOffs, Disjoint8 (ix UP (BitVec.ofNat 64 j)) (at' SP o)
  vs : ∀ j, j < vn → ∀ o ∈ slotOffs, Disjoint8 (ix VP (BitVec.ofNat 64 j)) (at' SP o)
  bound : un + vn + 1 < 2 ^ 64
  fr : ∀ o ∈ slotOffs, ∀ x, InRange8 (at' SP o) x → InFrB SP x

/-- **The memory invariant of the loops.** The pointer, count and row-index words of the
    frame, the words `saved` (at offsets in `savedOffs`), the words `U` of `up`, `V` of `vp`,
    and the accumulator `R` in the `un + vn + 1` words of `rp`. -/
structure MulMem (SP RP UP VP : BitVec 64) (un vn : Nat) (JD : BitVec 64) (U V R : Nat → BitVec 64)
    (saved : List (Int × BitVec 64)) (m : AMem) : Prop where
  rp : read64 m (at' SP 104) = RP
  up : read64 m (at' SP 96) = UP
  vp : read64 m (at' SP (-8)) = VP
  vnw : read64 m (at' SP 24) = BitVec.ofNat 64 vn
  jdw : read64 m (at' SP 0) = JD
  saved : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2
  upw : ∀ j, j < un → read64 m (ix UP (BitVec.ofNat 64 j)) = U j
  vpw : ∀ j, j < vn → read64 m (ix VP (BitVec.ofNat 64 j)) = V j
  rpw : ∀ i, i ≤ un + vn → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

section Inv

variable {SP RP UP VP JD : BitVec 64} {un vn : Nat} {U V R : Nat → BitVec 64}
  {saved : List (Int × BitVec 64)}

/-- A store to a frame word of the trip keeps the invariant. -/
theorem MulMem.slot (hS : MulSep SP RP UP VP un vn) (hsv : ∀ e ∈ saved, e.1 ∈ savedOffs)
    {m : AMem} (h : MulMem SP RP UP VP un vn JD U V R saved m) (o : Int) (ho : o ∈ tripOffs)
    (v : BitVec 64) : MulMem SP RP UP VP un vn JD U V R saved (write64 m (at' SP o) v) := by
  have far : ∀ a ∈ keepOffs, read64 (write64 m (at' SP o) v) (at' SP a) = read64 m (at' SP a) :=
    fun a ha => rd_at_ne m SP v o a (keep_trip_far a ha o ho).1 (keep_trip_far a ha o ho).2
  have hso : o ∈ slotOffs := List.mem_append_right _ ho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 104 (by decide)]; exact h.rp
  · rw [far 96 (by decide)]; exact h.up
  · rw [far (-8) (by decide)]; exact h.vp
  · rw [far 24 (by decide)]; exact h.vnw
  · rw [far 0 (by decide)]; exact h.jdw
  · intro e he; rw [far e.1 (saved_keep _ (hsv e he))]; exact h.saved e he
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj o hso).symm]; exact h.upw j hj
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.vs j hj o hso).symm]; exact h.vpw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o hso).symm]; exact h.rpw i hi

/-- A store to the row-index word sets the row index of the invariant. -/
theorem MulMem.setJd (hS : MulSep SP RP UP VP un vn) (hsv : ∀ e ∈ saved, e.1 ∈ savedOffs)
    {m : AMem} (h : MulMem SP RP UP VP un vn JD U V R saved m) (v : BitVec 64) :
    MulMem SP RP UP VP un vn v U V R saved (write64 m (at' SP 0) v) := by
  have far : ∀ a ∈ keepOffs, a ≠ 0 →
      read64 (write64 m (at' SP 0) v) (at' SP a) = read64 m (at' SP a) :=
    fun a ha h0 => rd_at_ne m SP v 0 a (keep_jd_far a ha h0).1 (keep_jd_far a ha h0).2
  have hso : (0 : Int) ∈ slotOffs := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 104 (by decide) (by decide)]; exact h.rp
  · rw [far 96 (by decide) (by decide)]; exact h.up
  · rw [far (-8) (by decide) (by decide)]; exact h.vp
  · rw [far 24 (by decide) (by decide)]; exact h.vnw
  · exact rd_at_same m SP v 0
  · intro e he
    have hs := hsv e he
    have h0 : e.1 ≠ 0 := by
      intro h0; rw [h0] at hs; exact absurd hs (by decide)
    rw [far e.1 (saved_keep _ hs) h0]; exact h.saved e he
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj 0 hso).symm]; exact h.upw j hj
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.vs j hj 0 hso).symm]; exact h.vpw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 0 hso).symm]; exact h.rpw i hi

/-- A store to word `p` of `rp` keeps the invariant with the accumulator updated at `p`. -/
theorem MulMem.out (hS : MulSep SP RP UP VP un vn) (hsv : ∀ e ∈ saved, e.1 ∈ savedOffs)
    {m : AMem} (h : MulMem SP RP UP VP un vn JD U V R saved m) (p : Nat) (hp : p ≤ un + vn)
    (v : BitVec 64) :
    MulMem SP RP UP VP un vn JD U V (fun i => if i = p then v else R i) saved
      (write64 m (ix RP (BitVec.ofNat 64 p)) v) := by
  have hk : ∀ a ∈ keepOffs, a ∈ slotOffs := fun a ha => List.mem_append_left _ ha
  have far : ∀ a ∈ keepOffs, read64 (write64 m (ix RP (BitVec.ofNat 64 p)) v) (at' SP a)
      = read64 m (at' SP a) :=
    fun a ha => read64_write64_of_disjoint _ _ _ _ (hS.rs p hp a (hk a ha))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 104 (by decide)]; exact h.rp
  · rw [far 96 (by decide)]; exact h.up
  · rw [far (-8) (by decide)]; exact h.vp
  · rw [far 24 (by decide)]; exact h.vnw
  · rw [far 0 (by decide)]; exact h.jdw
  · intro e he; rw [far e.1 (saved_keep _ (hsv e he))]; exact h.saved e he
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.ru p j hp hj)]; exact h.upw j hj
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rv p j hp hj)]; exact h.vpw j hj
  · intro i hi
    by_cases hip : i = p
    · subst hip; simp [read64_write64_same]
    · rw [read64_write64_of_disjoint _ _ _ _ (hS.rr p i hp hi (Ne.symm hip))]
      simp [hip, h.rpw i hi]

/-- The invariant depends on the accumulator only at the `un + vn + 1` words. -/
theorem MulMem.congr {m : AMem} {R' : Nat → BitVec 64}
    (h : MulMem SP RP UP VP un vn JD U V R saved m) (hR : ∀ i, i ≤ un + vn → R i = R' i) :
    MulMem SP RP UP VP un vn JD U V R' saved m :=
  ⟨h.rp, h.up, h.vp, h.vnw, h.jdw, h.saved, h.upw, h.vpw, fun i hi => (h.rpw i hi).trans (hR i hi)⟩

end Inv

/-- The memory `m'` agrees with `m` outside the frame bytes and the first `n` words of `rp`. -/
def Keeps (SP RP : BitVec 64) (n : Nat) (m m' : AMem) : Prop :=
  ∀ x, ¬ InFrB SP x → ¬ InOutB RP n x → m' x = m x

theorem Keeps.refl {SP RP : BitVec 64} {n : Nat} (m : AMem) : Keeps SP RP n m m :=
  fun _ _ _ => rfl

theorem Keeps.trans {SP RP : BitVec 64} {n : Nat} {m m' m'' : AMem} (h : Keeps SP RP n m m')
    (h' : Keeps SP RP n m' m'') : Keeps SP RP n m m'' :=
  fun x a b => (h' x a b).trans (h x a b)

theorem Keeps.slot {SP RP UP VP : BitVec 64} {un vn : Nat} (hS : MulSep SP RP UP VP un vn)
    {m m' : AMem} (o : Int) (ho : o ∈ slotOffs) (v : BitVec 64)
    (h : Keeps SP RP (un + vn + 1) m m') :
    Keeps SP RP (un + vn + 1) m (write64 m' (at' SP o) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => a (hS.fr o ho x hr))]; exact h x a b

theorem Keeps.out {SP RP : BitVec 64} {n : Nat} {m m' : AMem} (p : Nat) (hp : p < n)
    (v : BitVec 64) (h : Keeps SP RP n m m') :
    Keeps SP RP n m (write64 m' (ix RP (BitVec.ofNat 64 p)) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => b ⟨p, hp, hr⟩)]; exact h x a b

/-! ## 2. One inner trip -/

/-- The registers an inner trip writes. -/
def tripRegs : List String :=
  ["%r9", "%r12", "%r13", "%rsi", "%r14", "%r15", "%rcx", "%rbp", "%rax", "%r10", "%r11"]

/-- **One inner trip is `bcStep`.** From a state at the head of the inner trip `k ≤ un` of
    row `jd < vn`, with the accumulator `acc` in the words of `rp`, `runBlockA` of the trip
    leaves `bcStep` of `acc` in the words of `rp`, keeps the rest of the invariant, steps the
    index and the count, writes no register outside `tripRegs`, and sets the zero flag
    exactly when the decremented count is zero. -/
theorem mul_trip {SP RP UP VP : BitVec 64} {un vn : Nat} {U V : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : MulSep SP RP UP VP un vn)
    (hsv : ∀ e ∈ saved, e.1 ∈ savedOffs) (jd k : Nat) (hjd : jd < vn) (hk : k ≤ un)
    (acc : Fin (un + vn + 1) → BitVec 64) (sa : AState)
    (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = BitVec.ofNat 64 un)
    (hr10 : sa.regs "%r10" = BitVec.ofNat 64 k)
    (hM : MulMem SP RP UP VP un vn (BitVec.ofNat 64 jd) U V (memGetDyn acc) saved sa.mem) :
    MulMem SP RP UP VP un vn (BitVec.ofNat 64 jd) U V
        (memGetDyn (bcStep (arr un U) (arr vn V) un (un + vn) jd acc k)) saved
        (runBlockA sa amInner).mem
    ∧ (runBlockA sa amInner).regs "%r10" = BitVec.ofNat 64 (k + 1)
    ∧ (runBlockA sa amInner).regs "%r11" = sa.regs "%r11" - 1
    ∧ (∀ r, r ∉ tripRegs → (runBlockA sa amInner).regs r = sa.regs r)
    ∧ (runBlockA sa amInner).view.flagB (·.zf) = decide (sa.regs "%r11" - 1 = 0)
    ∧ Keeps SP RP (un + vn + 1) sa.mem (runBlockA sa amInner).mem := by
  have hb := hS.bound
  have hun : un < 2 ^ 64 := by omega
  have hk64 : k < 2 ^ 64 := by omega
  have hjk : jd + k ≤ un + vn := by omega
  rw [amInner_eq]
  simp only [runBlockA_append]
  -- segment 1: the flush mask
  obtain ⟨e1si, e1r12, f1, m1⟩ := tS1_run sa
  generalize hs1 : runBlockA sa tS1 = s1 at e1si e1r12 f1 m1
  rw [hr10, hrdi] at e1si e1r12
  have e1rsp : s1.regs "%rsp" = SP :=
    (f1 _ (by decide) (by decide) (by decide) (by decide)).trans hrsp
  -- segment 2: the masked limb, the row scalar, the product
  obtain ⟨e2si, e2r13, f2, m2⟩ := aS2_run s1 UP VP (BitVec.ofNat 64 jd)
    (by rw [e1rsp, m1]; exact hM.up) (by rw [e1rsp, m1]; exact hM.vp)
    (by rw [e1rsp, m1]; exact hM.jdw)
  generalize hs2 : runBlockA s1 aS2 = s2 at e2si e2r13 f2 m2
  simp only [e1r12, e1si, m1, e1rsp] at e2si e2r13 m2
  rw [masked_limb U UP sa.mem un k hun hk64 hM.upw] at e2si e2r13 m2
  rw [hM.vpw jd hjd] at e2r13 m2
  rw [MpnMulBytesValue.mulx_hi] at m2
  have fr2 : ∀ r, r ≠ "%r9" → r ≠ "%r12" → r ≠ "%r13" → r ≠ "%rsi" → r ≠ "%r14" →
      r ≠ "%r15" → s2.regs r = sa.regs r := fun r a b c d e g =>
    (f2 r a b c d e g).trans (f1 r a b c d)
  have e2rsp : s2.regs "%rsp" = SP := (fr2 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hrsp
  have e2rdi : s2.regs "%rdi" = BitVec.ofNat 64 un := (fr2 _ (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hrdi
  have M2 : MulMem SP RP UP VP un vn (BitVec.ofNat 64 jd) U V (memGetDyn acc) saved s2.mem := by
    rw [m2]; exact (hM.slot hS hsv (-128) (by decide) _).slot hS hsv 16 (by decide) _
  -- segment 3: the carry cell
  obtain ⟨e3r9, e3r12, f3, m3⟩ := aS3_run s2 (BitVec.ofNat 64 vn) RP
    (by rw [e2rsp]; exact M2.vnw) (by rw [e2rsp]; exact M2.rp)
  generalize hs3 : runBlockA s2 aS3 = s3 at e3r9 e3r12 f3 m3
  rw [e2rdi, ix_ofNat_add, M2.rpw (un + vn) (Nat.le_refl _)] at e3r9
  rw [e2rdi] at e3r12
  have fr3 : ∀ r, r ≠ "%r9" → r ≠ "%r12" → r ≠ "%r13" → r ≠ "%rsi" → r ≠ "%r14" →
      r ≠ "%r15" → s3.regs r = sa.regs r := fun r a b c d e g =>
    (f3 r a b e g).trans (fr2 r a b c d e g)
  have e3r13 : s3.regs "%r13" = bcLimb (arr un U) un k * V jd :=
    (f3 _ (by decide) (by decide) (by decide) (by decide)).trans e2r13
  have e3rsp : s3.regs "%rsp" = SP := (fr3 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans hrsp
  -- segment 4: chain A
  obtain ⟨e4rbp, e4r9, f4, m4⟩ := aS4_run s3
  generalize hs4 : runBlockA s3 aS4 = s4 at e4rbp e4r9 f4 m4
  rw [e3r13, e3r9] at e4rbp e4r9
  have fr4 : ∀ r, r ≠ "%r9" → r ≠ "%r12" → r ≠ "%r13" → r ≠ "%rsi" → r ≠ "%r14" →
      r ≠ "%r15" → r ≠ "%rcx" → r ≠ "%rbp" → s4.regs r = sa.regs r := fun r a b c d e g h i =>
    (f4 r a h i).trans (fr3 r a b c d e g)
  have e4rsp : s4.regs "%rsp" = SP := (fr4 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hrsp
  have e4r10 : s4.regs "%r10" = BitVec.ofNat 64 k := (fr4 _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr10
  have e4r12 : s4.regs "%r12" = BitVec.ofNat 64 un + BitVec.ofNat 64 vn :=
    (f4 _ (by decide) (by decide) (by decide)).trans e3r12
  have M4 : MulMem SP RP UP VP un vn (BitVec.ofNat 64 jd) U V (memGetDyn acc) saved s4.mem := by
    rw [m4, m3]; exact M2
  -- segment 5: chain B
  obtain ⟨e5si, e5rbp, f5, m5⟩ := aS5_run s4 (BitVec.ofNat 64 jd) RP
    (by rw [e4rsp]; exact M4.jdw) (by rw [e4rsp]; exact M4.rp)
  generalize hs5 : runBlockA s4 aS5 = s5 at e5si e5rbp f5 m5
  rw [e4r10, ix_ofNat_add, M4.rpw (jd + k) hjk, e4rbp] at e5rbp
  rw [e4rsp, e4r10, ix_ofNat_add, M4.rpw (jd + k) hjk, e4rbp] at m5
  rw [e4r10] at e5si
  have M5 : MulMem SP RP UP VP un vn (BitVec.ofNat 64 jd) U V (memGetDyn acc) saved s5.mem := by
    rw [m5]; exact (M4.slot hS hsv (-128) (by decide) _).slot hS hsv 8 (by decide) _
  have fr5 : ∀ r, r ≠ "%r9" → r ≠ "%r12" → r ≠ "%r13" → r ≠ "%rsi" → r ≠ "%r14" →
      r ≠ "%r15" → r ≠ "%rcx" → r ≠ "%rbp" → s5.regs r = sa.regs r := fun r a b c d e g h i =>
    (f5 r d h c e i).trans (fr4 r a b c d e g h i)
  have e5rsp : s5.regs "%rsp" = SP := (fr5 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hrsp
  have e5r10 : s5.regs "%r10" = BitVec.ofNat 64 k := (fr5 _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr10
  have e5r11 : s5.regs "%r11" = sa.regs "%r11" := fr5 _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have e5r12 : s5.regs "%r12" = BitVec.ofNat 64 un + BitVec.ofNat 64 vn :=
    (f5 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e4r12
  have e5r9 := (f5 "%r9" (by decide) (by decide) (by decide) (by decide) (by decide)).trans e4r9
  -- segment 6: the carry limb and the stores
  obtain ⟨e6r10, e6r11, f6, m6, z6⟩ := aS6_run s5
    (mulHiW (bcLimb (arr un U) un k) (V jd)) RP
    (bcLimb (arr un U) un k * V jd + memGetDyn acc (un + vn) + memGetDyn acc (jd + k))
    (by rw [e5rsp, m5, rd_at_ne _ _ _ 8 16 (by decide) (by decide),
      rd_at_ne _ _ _ (-128) 16 (by decide) (by decide), m4, m3, m2, rd_at_same])
    (by rw [e5rsp]; exact M5.rp)
    (by rw [e5rsp, m5, rd_at_same])
    (by rw [e5rsp, e5si, ix_ofNat_add]; exact hS.rs (jd + k) hjk 104 (by decide))
  generalize hs6 : runBlockA s5 aS6 = s6 at e6r10 e6r11 f6 m6 z6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m6, e5si, e5r12, ix_ofNat_add, ix_ofNat_add, e5r9, e5rbp]
    refine ((M5.out hS hsv (jd + k) hjk _).out hS hsv (un + vn) (Nat.le_refl _) _).congr ?_
    intro i hi
    have hn : un + vn < un + vn + 1 := Nat.lt_succ_self _
    have hjn : jd + k < un + vn + 1 := by omega
    simp only [bcStep, mulAddLimb, memGetDyn_memSetDyn _ hn (Nat.lt_succ_of_le hi),
      memGetDyn_memSetDyn _ hjn (Nat.lt_succ_of_le hi), memGetDyn_arr vn V jd hjd]
  · rw [e6r10, e5r10]; simp [BitVec.ofNat_add]
  · rw [e6r11, e5r11]
  · intro r hr
    simp only [tripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a, b, c, d, e, g, h, i, j, l, n⟩ := hr
    rw [f6 r j h e g l n]
    exact fr5 r a b c d e g h i
  · rw [z6, e5r11]
  · rw [m6, e5si, e5r12, ix_ofNat_add, ix_ofNat_add, m5, m4, m3, m2]
    refine Keeps.out (un + vn) (by omega) _ (Keeps.out (jd + k) (by omega) _ ?_)
    iterate 4 refine Keeps.slot hS _ (by decide) _ ?_
    exact Keeps.refl _

/-! ## 3. The inner loop -/

/-- The decoded program around the inner trip. -/
theorem amDec_inner : amDec = (amPre.map RInstr.op ++ [RInstr.jcc 4 139] ++ amOHead.map RInstr.op
      ++ [RInstr.jcc 4 129]) ++ amInner.map RInstr.op
      ++ ([RInstr.jcc 5 34] ++ amOTail.map RInstr.op ++ [RInstr.jcc 5 26]
        ++ amPost.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amDec, List.append_assoc]

/-- The prologue has `25` instructions. -/
theorem amPre_length : amPre.length = 25 := by simp [amPre]

/-- The outer head has `7` instructions. -/
theorem amOHead_length : amOHead.length = 7 := by simp [amOHead]

/-- The inner trip has `94` instructions. -/
theorem amInner_length : amInner.length = 94 := by simp [amInner]

/-- The outer tail has `9` instructions. -/
theorem amOTail_length : amOTail.length = 9 := by simp [amOTail]

/-- From index `34`, the inner trip runs as `runBlockA` to the back edge at `128`. -/
theorem reach_inner (s : AState) : Reaches aMachine amDec 34 s 128 (runBlockA s amInner) := by
  have h := reaches_ops aMachine (amPre.map RInstr.op ++ [RInstr.jcc 4 139]
      ++ amOHead.map RInstr.op ++ [RInstr.jcc 4 129]) amInner
    ([RInstr.jcc 5 34] ++ amOTail.map RInstr.op ++ [RInstr.jcc 5 26]
      ++ amPost.map RInstr.op ++ [RInstr.ret]) s
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    amPre_length, amOHead_length, amInner_length] at h
  rw [aMachine_runBlock, ← amDec_inner] at h
  exact h

theorem amDec_128 : amDec[128]? = some (.jcc 5 34) := rfl

/-- **The inner loop is the row `bcRow`.** From index `34` with the inner index `0` and
    the count `un + 1`, the machine reaches index `129` with `bcRow` of the accumulator in the
    words of `rp`, the invariant kept, and no register outside `tripRegs` written. -/
theorem inner_loop {SP RP UP VP : BitVec 64} {un vn : Nat} {U V : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : MulSep SP RP UP VP un vn)
    (hsv : ∀ e ∈ saved, e.1 ∈ savedOffs) (jd : Nat) (hjd : jd < vn)
    (acc : Fin (un + vn + 1) → BitVec 64) (s0 : AState)
    (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = BitVec.ofNat 64 un)
    (hr10 : s0.regs "%r10" = BitVec.ofNat 64 0)
    (hr11 : s0.regs "%r11" = BitVec.ofNat 64 (un + 1))
    (hM : MulMem SP RP UP VP un vn (BitVec.ofNat 64 jd) U V (memGetDyn acc) saved s0.mem) :
    ∃ s', Reaches aMachine amDec 34 s0 129 s'
      ∧ (∀ r, r ∉ tripRegs → s'.regs r = s0.regs r)
      ∧ MulMem SP RP UP VP un vn (BitVec.ofNat 64 jd) U V
          (memGetDyn (bcRow (arr un U) (arr vn V) un (un + vn) jd acc)) saved s'.mem
      ∧ Keeps SP RP (un + vn + 1) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun k s =>
    (∀ r, r ∉ tripRegs → s.regs r = s0.regs r) ∧ s.regs "%r10" = BitVec.ofNat 64 k
      ∧ s.regs "%r11" = BitVec.ofNat 64 (un + 1 - k)
      ∧ MulMem SP RP UP VP un vn (BitVec.ofNat 64 jd) U V
          (memGetDyn (bcPartial (arr un U) (arr vn V) un (un + vn) jd acc k)) saved s.mem
      ∧ Keeps SP RP (un + vn + 1) s0.mem s.mem
  have hbody : ∀ k s, k < un + 1 → Inv k s → ∃ s', Reaches aMachine amDec 34 s 128 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (k + 1 = un + 1) ∧ Inv (k + 1) s' := by
    intro k s hk ⟨hf, h10, h11, hm, hkp⟩
    obtain ⟨M', e10, e11, f', z', kp'⟩ := mul_trip hS hsv jd k hjd (by omega) _ s
      ((hf _ (by simp [tripRegs])).trans hrsp) ((hf _ (by simp [tripRegs])).trans hrdi) h10 hm
    have h11' : s.regs "%r11" = BitVec.ofNat 64 (un - k + 1) := by
      rw [h11]; grind
    refine ⟨runBlockA s amInner, reach_inner s, ?_, ?_, e10, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s amInner).view.flagB (·.zf) = _
      rw [z', h11', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [e11, h11', cnt_dec]; grind
    · rw [bcPartial_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, hr10, by simpa using hr11, by simpa [bcPartial] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, -, hm, hkp⟩ :=
    reaches_doWhile aMachine amDec 34 128 amDec_128 Inv (un + 1) hbody 0 s0 (by omega) h0
  exact ⟨s', hr, hf, hm, hkp⟩

/-! ## 4. The outer loop -/

theorem amDec_head : amDec = (amPre.map RInstr.op ++ [RInstr.jcc 4 139]) ++ amOHead.map RInstr.op
      ++ ([RInstr.jcc 4 129] ++ amInner.map RInstr.op ++ [RInstr.jcc 5 34]
        ++ amOTail.map RInstr.op ++ [RInstr.jcc 5 26] ++ amPost.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amDec, List.append_assoc]

theorem amDec_tail : amDec = (amPre.map RInstr.op ++ [RInstr.jcc 4 139] ++ amOHead.map RInstr.op
      ++ [RInstr.jcc 4 129] ++ amInner.map RInstr.op ++ [RInstr.jcc 5 34]) ++ amOTail.map RInstr.op
      ++ ([RInstr.jcc 5 26] ++ amPost.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amDec, List.append_assoc]

theorem amDec_pre : amDec = ([] : List RInstr) ++ amPre.map RInstr.op
      ++ ([RInstr.jcc 4 139] ++ amOHead.map RInstr.op ++ [RInstr.jcc 4 129] ++ amInner.map RInstr.op
        ++ [RInstr.jcc 5 34] ++ amOTail.map RInstr.op ++ [RInstr.jcc 5 26] ++ amPost.map RInstr.op
        ++ [RInstr.ret]) := by
  simp only [amDec, List.append_assoc, List.nil_append]

theorem amDec_post : amDec = (amPre.map RInstr.op ++ [RInstr.jcc 4 139] ++ amOHead.map RInstr.op
      ++ [RInstr.jcc 4 129] ++ amInner.map RInstr.op ++ [RInstr.jcc 5 34] ++ amOTail.map RInstr.op
      ++ [RInstr.jcc 5 26]) ++ amPost.map RInstr.op ++ [RInstr.ret] := by
  simp only [amDec, List.append_assoc]

theorem reach_head (s : AState) : Reaches aMachine amDec 26 s 33 (runBlockA s amOHead) := by
  have h := reaches_ops aMachine (amPre.map RInstr.op ++ [RInstr.jcc 4 139]) amOHead
    ([RInstr.jcc 4 129] ++ amInner.map RInstr.op ++ [RInstr.jcc 5 34]
        ++ amOTail.map RInstr.op ++ [RInstr.jcc 5 26] ++ amPost.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← amDec_head] at h
  exact h

theorem reach_tail (s : AState) : Reaches aMachine amDec 129 s 138 (runBlockA s amOTail) := by
  have h := reaches_ops aMachine (amPre.map RInstr.op ++ [RInstr.jcc 4 139] ++ amOHead.map RInstr.op
      ++ [RInstr.jcc 4 129] ++ amInner.map RInstr.op ++ [RInstr.jcc 5 34]) amOTail
    ([RInstr.jcc 5 26] ++ amPost.map RInstr.op ++ [RInstr.ret]) s
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    amPre_length, amOHead_length, amInner_length, amOTail_length] at h
  rw [aMachine_runBlock, ← amDec_tail] at h
  exact h

theorem reach_pre (s : AState) : Reaches aMachine amDec 0 s 25 (runBlockA s amPre) := by
  have h := reaches_ops aMachine [] amPre
    ([RInstr.jcc 4 139] ++ amOHead.map RInstr.op ++ [RInstr.jcc 4 129] ++ amInner.map RInstr.op
        ++ [RInstr.jcc 5 34] ++ amOTail.map RInstr.op ++ [RInstr.jcc 5 26] ++ amPost.map RInstr.op
        ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← amDec_pre] at h
  exact h

theorem reach_post (s : AState) : Reaches aMachine amDec 139 s 146 (runBlockA s amPost) := by
  have h := reaches_ops aMachine (amPre.map RInstr.op ++ [RInstr.jcc 4 139] ++ amOHead.map RInstr.op
      ++ [RInstr.jcc 4 129] ++ amInner.map RInstr.op ++ [RInstr.jcc 5 34] ++ amOTail.map RInstr.op
      ++ [RInstr.jcc 5 26]) amPost [RInstr.ret] s
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    amPre_length, amOHead_length, amInner_length, amOTail_length] at h
  rw [aMachine_runBlock, ← amDec_post] at h
  exact h

theorem amDec_25 : amDec[25]? = some (.jcc 4 139) := rfl
theorem amDec_33 : amDec[33]? = some (.jcc 4 129) := rfl
theorem amDec_138 : amDec[138]? = some (.jcc 5 26) := rfl
theorem amDec_146 : amDec[146]? = some .ret := rfl

/-- The outer head is the plain-route basecase's. -/
theorem amOHead_eq : amOHead = MpnMulShipped.mulOHead := rfl

/-- The tail of an outer trip: the row index in the frame word `0` and the outer count
    stepped. -/
theorem tail_run (s : AState) :
    (runBlockA s amOTail).regs "%r8" = s.regs "%r8" - BitVec.ofNat 64 1
    ∧ (∀ r, r ≠ "%r15" → r ≠ "%r8" → (runBlockA s amOTail).regs r = s.regs r)
    ∧ (runBlockA s amOTail).mem = write64 s.mem (at' (s.regs "%rsp") 0)
        (read64 s.mem (at' (s.regs "%rsp") 0) + BitVec.ofNat 64 1)
    ∧ (runBlockA s amOTail).view.flagB (·.zf) = decide (s.regs "%r8" - BitVec.ofNat 64 1 = 0) := by
  have hsplit : amOTail = amOTail.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, amOTail, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_add_imm,
    eA_storeMem, eA_sub_imm, eA_cmp, eA_cmpMem, upd_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · intro r h1 h2; simp [h1, h2]
  · simp
  · simp

/-- **The outer loop is the fold `bcFold`.** From index `26`, with the row index `0` in the
    frame word `0` and the outer count `vn > 0`, the machine reaches index `139` with `bcFold`
    of the accumulator in the words of `rp`, the frame base and the invariant kept. -/
theorem outer_loop {SP RP UP VP : BitVec 64} {un vn : Nat} {U V : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : MulSep SP RP UP VP un vn)
    (hsv : ∀ e ∈ saved, e.1 ∈ savedOffs) (hvn : 0 < vn)
    (acc : Fin (un + vn + 1) → BitVec 64) (s0 : AState)
    (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = BitVec.ofNat 64 un)
    (hr8 : s0.regs "%r8" = BitVec.ofNat 64 vn)
    (hM : MulMem SP RP UP VP un vn (BitVec.ofNat 64 0) U V (memGetDyn acc) saved s0.mem) :
    ∃ s', Reaches aMachine amDec 26 s0 139 s'
      ∧ s'.regs "%rsp" = SP
      ∧ MulMem SP RP UP VP un vn (BitVec.ofNat 64 vn) U V
          (memGetDyn (bcFold (arr un U) (arr vn V) un (un + vn) vn acc)) saved s'.mem
      ∧ Keeps SP RP (un + vn + 1) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun j s =>
    s.regs "%rsp" = SP ∧ s.regs "%rdi" = BitVec.ofNat 64 un
      ∧ s.regs "%r8" = BitVec.ofNat 64 (vn - j)
      ∧ MulMem SP RP UP VP un vn (BitVec.ofNat 64 j) U V
          (memGetDyn (bcFold (arr un U) (arr vn V) un (un + vn) j acc)) saved s.mem
      ∧ Keeps SP RP (un + vn + 1) s0.mem s.mem
  have hbody : ∀ j s, j < vn → Inv j s → ∃ s', Reaches aMachine amDec 26 s 138 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (j + 1 = vn) ∧ Inv (j + 1) s' := by
    intro j s hj ⟨hsp, hdi, h8, hm, hkp⟩
    obtain ⟨e10, e11, fh, mh, zh⟩ := amOHead_eq ▸ head_run s
    have hguard : RInstrSemantics.step aMachine amDec 33 (runBlockA s amOHead)
        = some (.go 34 (runBlockA s amOHead)) := by
      rw [step_je aMachine amDec 33 129 _ amDec_33]
      show some (if (runBlockA s amOHead).view.flagB (·.zf) = true then _ else _) = _
      rw [zh, hdi, ← BitVec.ofNat_add]
      have hne : ¬ BitVec.ofNat 64 (un + 1) = 0#64 := fun h =>
        absurd ((ofNat_eq_zero_iff (un + 1) (by omega)).mp h) (by omega)
      simp [hne]
    obtain ⟨s2, hr2, f2, m2, k2⟩ := inner_loop hS hsv j hj _ (runBlockA s amOHead)
      ((fh _ (by decide) (by decide) (by decide)).trans hsp)
      ((fh _ (by decide) (by decide) (by decide)).trans hdi) e10
      (by rw [e11, hdi, ← BitVec.ofNat_add]) (by rw [mh]; exact hm)
    have g2 : ∀ r, r ∉ tripRegs → r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r11" → s2.regs r = s.regs r :=
      fun r hr a b c => (f2 r hr).trans (fh r a b c)
    obtain ⟨t2, ft, mt, zt⟩ := tail_run s2
    have e2rsp : s2.regs "%rsp" = SP :=
      (g2 _ (by simp [tripRegs]) (by decide) (by decide) (by decide)).trans hsp
    have e2r8 : s2.regs "%r8" = BitVec.ofNat 64 (vn - j - 1 + 1) := by
      rw [g2 _ (by simp [tripRegs]) (by decide) (by decide) (by decide), h8]; congr 1; omega
    refine ⟨runBlockA s2 amOTail,
      ((reach_head s).trans (.next hguard hr2)).trans (reach_tail s2), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (runBlockA s2 amOTail).view.flagB (·.zf) = _
      rw [zt, e2r8, cnt_dec1]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · rw [ft _ (by decide) (by decide), e2rsp]
    · rw [ft _ (by decide) (by decide), g2 _ (by simp [tripRegs]) (by decide) (by decide)
        (by decide), hdi]
    · rw [t2, e2r8, cnt_dec1, Nat.sub_sub]
    · rw [mt, e2rsp, m2.jdw, ← BitVec.ofNat_add, bcFold_succ]
      exact m2.setJd hS hsv _
    · rw [mt, e2rsp]; rw [mh] at k2
      exact Keeps.slot hS 0 (by decide) _ (hkp.trans k2)
  have h0 : Inv 0 s0 :=
    ⟨hrsp, hrdi, by simpa using hr8, by simpa [bcFold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hsp, -, -, hm, hkp⟩ :=
    reaches_doWhile aMachine amDec 26 138 amDec_138 Inv vn hbody 0 s0 hvn h0
  exact ⟨s', hr, hsp, hm, hkp⟩

/-! ## 5. Prologue and epilogue -/

theorem eA_storeMem_imm (sa : AState) (b : String) (o : Int) (v : Nat) :
    evalInstrA sa (.storeMem b o (.imm v))
      = ⟨sa.regs, sa.flags, write64 sa.mem (at' (sa.regs b) o) (BitVec.ofNat 64 v)⟩ := rfl

/-- The array part of the memory invariant. -/
structure ArrOK (RP UP VP : BitVec 64) (un vn : Nat) (U V R : Nat → BitVec 64) (m : AMem) :
    Prop where
  upw : ∀ j, j < un → read64 m (ix UP (BitVec.ofNat 64 j)) = U j
  vpw : ∀ j, j < vn → read64 m (ix VP (BitVec.ofNat 64 j)) = V j
  rpw : ∀ i, i ≤ un + vn → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

theorem ArrOK.slot {SP RP UP VP : BitVec 64} {un vn : Nat} {U V R : Nat → BitVec 64} {m : AMem}
    (hS : MulSep SP RP UP VP un vn) (o : Int) (ho : o ∈ slotOffs) (v : BitVec 64)
    (h : ArrOK RP UP VP un vn U V R m) :
    ArrOK RP UP VP un vn U V R (write64 m (at' SP o) v) where
  upw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj o ho).symm]; exact h.upw j hj
  vpw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.vs j hj o ho).symm]; exact h.vpw j hj
  rpw i hi := by rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o ho).symm]; exact h.rpw i hi

theorem MulMem.of_parts {SP RP UP VP JD : BitVec 64} {un vn : Nat} {U V R : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} {m : AMem}
    (h1 : read64 m (at' SP 104) = RP) (h2 : read64 m (at' SP 96) = UP)
    (h3 : read64 m (at' SP (-8)) = VP) (h4 : read64 m (at' SP 24) = BitVec.ofNat 64 vn)
    (h0 : read64 m (at' SP 0) = JD)
    (h5 : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2) (h6 : ArrOK RP UP VP un vn U V R m) :
    MulMem SP RP UP VP un vn JD U V R saved m :=
  ⟨h1, h2, h3, h4, h0, h5, h6.upw, h6.vpw, h6.rpw⟩

/-- The callee-saved words the prologue stores. -/
def savedOf (s0 : AState) : List (Int × BitVec 64) :=
  [(88, s0.regs "%rbx"), (80, s0.regs "%rbp"), (72, s0.regs "%r12"), (64, s0.regs "%r13"),
    (56, s0.regs "%r14"), (48, s0.regs "%r15")]

theorem savedOf_offs (s0 : AState) : ∀ e ∈ savedOf s0, e.1 ∈ savedOffs := by
  intro e he
  simp only [savedOf, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [savedOffs]

/-- **The prologue.** From the entry state, the frame base is `%rsp - 112`, `%rdi` holds
    `un`, `%r8` holds `vn`, the row index word is `0`, the invariant holds with the entry
    words of `up`, `vp`, `rp` and the callee-saved registers saved, and the zero flag says
    whether `vn = 0`. -/
theorem pre_run (s0 : AState) (un vn : Nat)
    (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 un) (hr8 : s0.regs "%r8" = BitVec.ofNat 64 vn)
    (hS : MulSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      un vn) :
    (runBlockA s0 amPre).regs "%rsp" = at' (s0.regs "%rsp") (-112)
    ∧ (runBlockA s0 amPre).regs "%rdi" = BitVec.ofNat 64 un
    ∧ (runBlockA s0 amPre).regs "%r8" = BitVec.ofNat 64 vn
    ∧ MulMem (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") un vn
        (BitVec.ofNat 64 0) (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
        (wordsOf s0.mem (s0.regs "%rdi")) (savedOf s0) (runBlockA s0 amPre).mem
    ∧ (runBlockA s0 amPre).view.flagB (·.zf) = decide (BitVec.ofNat 64 vn = 0)
    ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (un + vn + 1) s0.mem
        (runBlockA s0 amPre).mem := by
  have hsplit : amPre = amPre.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, amPre, runBlockA_cons, runBlockA_nil, eA_mov_reg,
    eA_lea_self, eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply, String.reduceEq,
    ↓reduceIte]
  generalize at' (s0.regs "%rsp") (-112) = SP at hS ⊢
  simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte, true_and]
  refine ⟨hrcx, hr8, MulMem.of_parts ?_ ?_ ?_ ?_ ?_ ?_ ?_, by rw [hr8], ?_⟩
  · simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte]
  · simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte]
  · simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte]
  · simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte, hr8]
  · simp (disch := decide) only [rd_at, Int.reduceNeg, ↓reduceIte]
  · intro e he
    simp only [savedOf, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte]
  · iterate 15 refine ArrOK.slot hS _ (by decide) _ ?_
    exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · iterate 15 refine Keeps.slot hS _ (by decide) _ ?_
    exact Keeps.refl _

/-- **The epilogue.** The callee-saved registers are reloaded from their frame words and the
    frame is released. -/
theorem post_run (s0 s : AState) (SP : BitVec 64) (hrsp : s.regs "%rsp" = SP)
    (hsv : ∀ e ∈ savedOf s0, read64 s.mem (at' SP e.1) = e.2) :
    (runBlockA s amPost).regs "%rsp" = at' SP 112
    ∧ (∀ R ∈ calleeSavedL, (runBlockA s amPost).regs R = s0.regs R)
    ∧ (runBlockA s amPost).mem = s.mem := by
  simp only [amPost, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_lea_self, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨by rw [hrsp], ?_, trivial⟩
  intro R hR
  simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
  have h := fun o v (h : (o, v) ∈ savedOf s0) => hsv (o, v) h
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [String.reduceEq, ↓reduceIte] <;>
    rw [hrsp] <;> exact h _ _ (by simp [savedOf])

theorem at'_at' (E : BitVec 64) : at' (at' E (-112)) 112 = E := by
  simp only [at']
  rw [BitVec.add_assoc, ← BitVec.ofInt_add]
  simp

/-- **`mpn_mul_basecase_am` halts with the schoolbook fold in `rp`.** From an entry state with
    `rp`, `up`, `vp`, `un`, `vn` in `%rdi`, `%rsi`, `%rdx`, `%rcx`, `%r8` and the words separated
    (`MulSep`, frame base `%rsp - 112`), the machine runs the decoded program to its `ret` with
    the `un + vn + 1` words of `rp` holding `bcFold` of the entry words, `%rsp` and the
    callee-saved registers as at the entry. -/
theorem mul_halts (s0 : AState) (un vn : Nat)
    (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 un) (hr8 : s0.regs "%r8" = BitVec.ofNat 64 vn)
    (hS : MulSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      un vn) :
    ∃ s', Halts aMachine amDec 0 s0 s'
      ∧ (∀ i, i ≤ un + vn → wordsOf s'.mem (s0.regs "%rdi") i
          = memGetDyn (bcFold (arr un (wordsOf s0.mem (s0.regs "%rsi")))
              (arr vn (wordsOf s0.mem (s0.regs "%rdx"))) un (un + vn) vn
              (arr (un + vn + 1) (wordsOf s0.mem (s0.regs "%rdi")))) i)
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (un + vn + 1) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p2, p4, pM, pz, pk⟩ := pre_run s0 un vn hrcx hr8 hS
  generalize hs1 : runBlockA s0 amPre = s1 at p1 p2 p4 pM pz pk
  have hr1 : Reaches aMachine amDec 0 s0 25 s1 := hs1 ▸ reach_pre s0
  have pM' := pM.congr (R' := memGetDyn (arr (un + vn + 1) (wordsOf s0.mem (s0.regs "%rdi"))))
    (fun i hi => (memGetDyn_arr _ _ i (by omega)).symm)
  -- the state at index 139 and its invariant
  obtain ⟨s2, hr2, e2, JD, M2, K2⟩ : ∃ s2, Reaches aMachine amDec 0 s0 139 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-112)
      ∧ ∃ JD, MulMem (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi")
          (s0.regs "%rdx") un vn JD (wordsOf s0.mem (s0.regs "%rsi"))
          (wordsOf s0.mem (s0.regs "%rdx"))
          (memGetDyn (bcFold (arr un (wordsOf s0.mem (s0.regs "%rsi")))
              (arr vn (wordsOf s0.mem (s0.regs "%rdx"))) un (un + vn) vn
              (arr (un + vn + 1) (wordsOf s0.mem (s0.regs "%rdi"))))) (savedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (un + vn + 1) s0.mem s2.mem := by
    by_cases hv : vn = 0
    · subst hv
      refine ⟨s1, hr1.trans (.single ?_), p1, _, by simpa [bcFold] using pM', pk⟩
      rw [step_je aMachine amDec 25 139 s1 amDec_25]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine amDec 25 s1 = some (.go 26 s1) := by
        rw [step_je aMachine amDec 25 139 s1 amDec_25]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 vn = 0#64 := fun h =>
          hv ((ofNat_eq_zero_iff vn (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, e2, M2, K2⟩ := outer_loop hS (savedOf_offs s0) (Nat.pos_of_ne_zero hv) _ s1
        p1 p2 p4 pM'
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, _, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3⟩ := post_run s0 s2 _ e2 M2.saved
  refine ⟨runBlockA s2 amPost, halts_of_reaches (hr2.trans (reach_post s2)) amDec_146, ?_,
    by rw [q1, at'_at'], q2, by rw [q3]; exact K2⟩
  intro i hi
  rw [wordsOf, q3]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesValue
