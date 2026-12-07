/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FBytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb `sub_n` without the `ADC` rewrite on the address machine

The decoded program `MpnSubU2FShipped.subU2FDec` has run 1's prologue and epilogue and a trip that
differs from run 1's (`MpnSubU2BytesValue`) only where `adcOfFused` had rewritten a fused carry-in: there the
trip has `adcx` in place of `adc` (`sWF`). `adcx` and `adc` give the same
word and carry flag (`x86_ADCX_eq`, `adcx_zero`), so the segments meet run 1's statements, and the
trip, the loop and the run are run 1's proofs over the new program, with run 1's invariant,
prologue and epilogue.

## Main results

* `sWF_run`: the segments with `adcx`.
* `s2F_trip`, `s2F_loop`, `s2F_halts`: the trip, the loop and the run of the program.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw eA_bt0 eA_adcx eA_adc flA_adc_cf carryB cw_toNat adc_limb seed_cf cw_decide adc_zero
   uI uI_run uA uA_run)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_xor eA_add eA_add_imm eA_sub eA_sub_imm
   eA_imul eA_cmp eA_cmpMem xor_allOnes eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx
   cmp0_zf rd_at_ne rd_at_same)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr memGetDyn_arr cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect (memGetDyn memSetDyn memGetDyn_memSetDyn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubFrontDenote
  (addLimbW subLimbW subStep subFold subFold_succ)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2Shipped (subU2Pre subU2Post)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2BytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FBytesValue (uAF uAF_run)

/-! ## 1. The segments with `adcx` -/

/-- `adcx` of two zero words at carry-in `b` is the carry word `cw b`. -/
theorem adcx_zero (b : Bool) : (x86_ADCX (0#64) (0#64) b).2 = cw b := by
  cases b <;> rfl

def sWF : List (JInstr 64) :=
  [ .mov "%rax" (.imm 0), .mov "%r10" (.reg "%rax"), .adcx "%r10" (.reg "%rax")
  , .mov "%rax" (.imm 1), .mov "%r9" (.reg "%rax"), .sub "%r9" (.reg "%r10")
  , .mov "%rax" (.reg "%r9") ]

theorem subU2BodyF_eq :
    subU2FBody = uI ++ sL ++ sN ++ sB ++ sS ++ uAF "%rdx" "%r9" "%r10" ++ uAF "%rcx" "%r11" "%rax"
      ++ sWF ++ sT := rfl

theorem sWF_run (sa : AState) :
    (runBlockA sa sWF).regs "%rax" = BitVec.ofNat 64 1 - cw (cfOf sa)
    ∧ (∀ r, r ≠ "%rax" → r ≠ "%r10" → r ≠ "%r9" → (runBlockA sa sWF).regs r = sa.regs r)
    ∧ (runBlockA sa sWF).mem = sa.mem := by
  simp only [sWF, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_adcx, eA_sub,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    rfl
  · intro r h1 h2 h3
    simp [h1, h2, h3]


/-! ## 2. One trip -/

/-- **One trip is two sub steps.** From a state at the head of trip `t` with `2t + 2 ≤ n`,
    the accumulator `acc` in the words of `rp` and the borrow `bw ≤ 1` in the frame word `24`,
    `runBlockA` of the trip leaves the first component of the sub steps at limbs `2t` and
    `2t + 1` in the words of `rp` and the second in the frame word `24`, moves the invariant to
    limb `2t + 2`, steps the trip index and the count, writes no register outside
    `s2TripRegs`, and sets the zero flag exactly when the decremented count is zero. -/
theorem s2F_trip {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : S2Sep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ s2Offs ∧ e.1 ≠ 24) (t : Nat) (ht : 2 * t + 2 ≤ n)
    (acc : Fin n → BitVec 64) (bw : BitVec 64) (hbw : bw.toNat ≤ 1) (sa : AState)
    (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = BitVec.ofNat 64 t)
    (hM : S2Mem SP RP AP BP n (2 * t) A B (memGetDyn acc) bw saved sa.mem) :
    S2Mem SP RP AP BP n (2 * t + 2) A B
        (memGetDyn (subStep (arr n A) (arr n B)
          (subStep (arr n A) (arr n B) (acc, bw) (2 * t)) (2 * t + 1)).1)
        (subStep (arr n A) (arr n B) (subStep (arr n A) (arr n B) (acc, bw) (2 * t)) (2 * t + 1)).2
        saved (runBlockA sa subU2FBody).mem
    ∧ (runBlockA sa subU2FBody).regs "%rdi" = BitVec.ofNat 64 (t + 1)
    ∧ (runBlockA sa subU2FBody).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ∉ s2TripRegs → (runBlockA sa subU2FBody).regs r = sa.regs r)
    ∧ (runBlockA sa subU2FBody).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa subU2FBody).mem := by
  have h0 : 2 * t < n := by omega
  have h1 : 2 * t + 1 < n := by omega
  have hsv' : ∀ e ∈ saved, e.1 ∈ s2Offs := fun e he => (hsv e he).1
  rw [subU2BodyF_eq]
  simp only [runBlockA_append]
  obtain ⟨i6, i8, fI, mI⟩ := uI_run sa t hrdi
  generalize hs1 : runBlockA sa uI = s1 at i6 i8 fI mI
  have e1sp : s1.regs "%rsp" = SP := (fI _ (by decide) (by decide) (by decide)).trans hrsp
  obtain ⟨l9, l10, l11, l12, fL, mL⟩ := sL_run s1 AP BP (by rw [e1sp, mI]; exact hM.ap)
    (by rw [e1sp, mI]; exact hM.bp)
  generalize hs2 : runBlockA s1 sL = s2 at l9 l10 l11 l12 fL mL
  rw [i6, mI, hM.apw (2 * t) le_rfl h0] at l9
  rw [i6, mI, hM.bpw (2 * t) le_rfl h0] at l10
  rw [i8, mI, hM.apw (2 * t + 1) (by omega) h1] at l11
  rw [i8, mI, hM.bpw (2 * t + 1) (by omega) h1] at l12
  obtain ⟨n10, nax, fN, mN⟩ := sN_run s2
  generalize hs3 : runBlockA s2 sN = s3 at n10 nax fN mN
  rw [l10] at n10
  rw [l12] at nax
  have e3sp : s3.regs "%rsp" = SP :=
    (fN _ (by decide) (by decide) (by decide)).trans
      ((fL _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e1sp)
  have m3 : s3.mem = sa.mem := by rw [mN, mL, mI]
  obtain ⟨b12, fB, mB⟩ := sB_run s3 bw (by rw [e3sp, m3]; exact hM.bw)
  generalize hs4 : runBlockA s3 sB = s4 at b12 fB mB
  rw [one_sub_eq_xor bw hbw] at b12
  obtain ⟨sCf, fS, mS⟩ := sS_run s4 (bw ^^^ 1#64) (xor_one_le bw hbw) b12
  generalize hs5 : runBlockA s4 sS = s5 at sCf fS mS
  obtain ⟨a0, aCf0, fA0, mA0⟩ := uAF_run s5 "%rdx" "%r9" "%r10" (by decide)
  generalize hs6 : runBlockA s5 (uAF "%rdx" "%r9" "%r10") = s6 at a0 aCf0 fA0 mA0
  have e5r9 : s5.regs "%r9" = A (2 * t) := by
    rw [fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide), l9]
  have e5r10 : s5.regs "%r10" = ~~~ B (2 * t) := by
    rw [fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide), n10]
  rw [e5r9, e5r10, sCf] at a0 aCf0
  obtain ⟨a1, aCf1, fA1, mA1⟩ := uAF_run s6 "%rcx" "%r11" "%rax" (by decide)
  generalize hs7 : runBlockA s6 (uAF "%rcx" "%r11" "%rax") = s7 at a1 aCf1 fA1 mA1
  have e6r11 : s6.regs "%r11" = A (2 * t + 1) := by
    rw [fA0 _ (by decide), fS _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide), fN _ (by decide) (by decide) (by decide), l11]
  have e6rax : s6.regs "%rax" = ~~~ B (2 * t + 1) := by
    rw [fA0 _ (by decide), fS _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide), nax]
  rw [e6r11, e6rax, aCf0] at a1 aCf1
  obtain ⟨wax, fW, mW⟩ := sWF_run s7
  generalize hs8 : runBlockA s7 sWF = s8 at wax fW mW
  rw [aCf1] at wax
  obtain ⟨v0, v1, v2⟩ := sub_pair (A (2 * t)) (B (2 * t)) (A (2 * t + 1)) (B (2 * t + 1)) bw hbw
  rw [v0] at a0
  rw [v1] at a1
  rw [v2] at wax
  -- registers into the tail
  have f8 : ∀ r, r ∉ s2TripRegs → s8.regs r = sa.regs r := by
    intro r hr
    simp only [s2TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, -, -⟩ := hr
    rw [fW r q10 q4 q3, fA1 r q11, fA0 r q12, fS r q7 q12 q11, fB r q6 q7 q9, fN r q7 q10 q4,
      fL r q8 q3 q4 q5 q6, fI r q1 q2 q3]
  have e8sp : s8.regs "%rsp" = SP := (f8 _ (by decide)).trans hrsp
  have e8si : s8.regs "%rsi" = BitVec.ofNat 64 (2 * t) := by
    rw [fW _ (by decide) (by decide) (by decide), fA1 _ (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide), i6]
  have e8r8 : s8.regs "%r8" = BitVec.ofNat 64 (2 * t + 1) := by
    rw [fW _ (by decide) (by decide) (by decide), fA1 _ (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide), i8]
  have e8dx : s8.regs "%rdx" = (subLimbW (A (2 * t)) (B (2 * t)) bw).1 := by
    rw [fW _ (by decide) (by decide) (by decide), fA1 _ (by decide), a0]
  have e8cx : s8.regs "%rcx"
      = (subLimbW (A (2 * t + 1)) (B (2 * t + 1)) (subLimbW (A (2 * t)) (B (2 * t)) bw).2).1 := by
    rw [fW _ (by decide) (by decide) (by decide), a1]
  have e8di : s8.regs "%rdi" = BitVec.ofNat 64 t := by
    rw [fW _ (by decide) (by decide) (by decide), fA1 _ (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fI _ (by decide) (by decide) (by decide), hrdi]
  have e8bp : s8.regs "%rbp" = sa.regs "%rbp" := by
    rw [fW _ (by decide) (by decide) (by decide), fA1 _ (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fI _ (by decide) (by decide) (by decide)]
  have m8 : s8.mem = sa.mem := by rw [mW, mA1, mA0, mS, mB, m3]
  have hrp1 : read64 s8.mem (at' (s8.regs "%rsp") 88) = RP := by rw [e8sp, m8]; exact hM.rp
  have hrp2 : read64 (write64 s8.mem (ix RP (s8.regs "%rsi")) (s8.regs "%rdx"))
      (at' (s8.regs "%rsp") 88) = RP := by
    rw [e8sp, m8, e8si, read64_write64_of_disjoint _ _ _ _ (hS.rs (2 * t) h0 88 (by decide))]
    exact hM.rp
  obtain ⟨tm, tdi, tbp, fT, tz⟩ := sT_run s8 RP hrp1 hrp2
  generalize hs9 : runBlockA s8 sT = s9 at tm tdi tbp fT tz
  rw [e8si, e8dx, e8r8, e8cx, m8, e8sp, wax] at tm
  have hM1 := hM.out hS hsv' h0 (subLimbW (A (2 * t)) (B (2 * t)) bw).1
  have hM2 := hM1.out hS hsv' h1
    (subLimbW (A (2 * t + 1)) (B (2 * t + 1)) (subLimbW (A (2 * t)) (B (2 * t)) bw).2).1
  have hM3 := hM2.setBw hS hsv
    (subLimbW (A (2 * t + 1)) (B (2 * t + 1)) (subLimbW (A (2 * t)) (B (2 * t)) bw).2).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tm]
    have hst : (subStep (arr n A) (arr n B) (subStep (arr n A) (arr n B) (acc, bw) (2 * t))
        (2 * t + 1)).2
        = (subLimbW (A (2 * t + 1)) (B (2 * t + 1)) (subLimbW (A (2 * t)) (B (2 * t)) bw).2).2 := by
      simp only [subStep, memGetDyn_arr n A _ h0, memGetDyn_arr n B _ h0,
        memGetDyn_arr n A _ h1, memGetDyn_arr n B _ h1]
    rw [hst]
    refine hM3.congr ?_
    intro i hi
    simp only [subStep, memGetDyn_memSetDyn _ h1 hi, memGetDyn_memSetDyn _ h0 hi,
      memGetDyn_arr n A _ h0, memGetDyn_arr n B _ h0, memGetDyn_arr n A _ h1,
      memGetDyn_arr n B _ h1]
  · rw [tdi, e8di]; simp [BitVec.ofNat_add]
  · rw [tbp, e8bp]
  · intro r hr
    have hr' := hr
    simp only [s2TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨-, -, -, -, -, -, -, q8, -, -, -, -, q13, q14⟩ := hr'
    rw [fT r q8 q13 q14]
    exact f8 r hr
  · rw [tz, e8bp]
  · rw [tm]
    exact Keeps.slot hS 24 (by decide) _
      (Keeps.out _ h1 _ (Keeps.out _ h0 _ (Keeps.refl _)))


/-! ## 3. The loop -/

theorem subU2FDec_body : subU2FDec = (subU2Pre.map RInstr.op ++ [RInstr.jcc 4 80])
      ++ subU2FBody.map RInstr.op ++ ([RInstr.jcc 5 23] ++ subU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [subU2FDec, List.append_assoc]

theorem subU2FDec_pre : subU2FDec = ([] : List RInstr) ++ subU2Pre.map RInstr.op
      ++ ([RInstr.jcc 4 80] ++ subU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]
        ++ subU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [subU2FDec, List.append_assoc, List.nil_append]

theorem subU2FDec_post : subU2FDec = (subU2Pre.map RInstr.op ++ [RInstr.jcc 4 80]
      ++ subU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]) ++ subU2Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [subU2FDec, List.append_assoc]

theorem reachF_body (s : AState) : Reaches aMachine subU2FDec 23 s 79 (runBlockA s subU2FBody) := by
  have h := reaches_ops aMachine (subU2Pre.map RInstr.op ++ [RInstr.jcc 4 80]) subU2FBody
    ([RInstr.jcc 5 23] ++ subU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← subU2FDec_body] at h
  exact h

theorem reachF_pre (s : AState) : Reaches aMachine subU2FDec 0 s 22 (runBlockA s subU2Pre) := by
  have h := reaches_ops aMachine [] subU2Pre
    ([RInstr.jcc 4 80] ++ subU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]
      ++ subU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← subU2FDec_pre] at h
  exact h

theorem reachF_post (s : AState) : Reaches aMachine subU2FDec 80 s 88 (runBlockA s subU2Post) := by
  have h := reaches_ops aMachine (subU2Pre.map RInstr.op ++ [RInstr.jcc 4 80]
      ++ subU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]) subU2Post [RInstr.ret] s
  rw [aMachine_runBlock, ← subU2FDec_post] at h
  exact h

theorem subU2FDec_22 : subU2FDec[22]? = some (.jcc 4 80) := rfl
theorem subU2FDec_79 : subU2FDec[79]? = some (.jcc 5 23) := rfl
theorem subU2FDec_88 : subU2FDec[88]? = some .ret := rfl

/-- The borrow of the sub fold is at most `1`. -/
theorem subFold_snd_le {NA NB NR : Nat} (ap : Fin NA → BitVec 64) (bp : Fin NB → BitVec 64)
    (o : Fin NR → BitVec 64) (j : Nat) (hj : j ≤ NR) : (subFold ap bp j (o, 0#64)).2.toNat ≤ 1 :=
  (MpnCarryIdiomsHand.subFold_val_hand ap bp o 0#64 (by decide) j hj).2

/-- **The loop is the fold `subFold` over `2k` limbs.** From index `23` with the trip index
    `0`, the count `k > 0` and the borrow `0` in the frame word `24`, the machine reaches index
    `80` with the first component of `subFold (acc, 0) (2k)` in the words of `rp` and its
    borrow in the frame word `24`. -/
theorem s2F_loop {SP RP AP BP : BitVec 64} {k : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : S2Sep SP RP AP BP (2 * k))
    (hsv : ∀ e ∈ saved, e.1 ∈ s2Offs ∧ e.1 ≠ 24) (hk : 0 < k) (acc : Fin (2 * k) → BitVec 64)
    (s0 : AState) (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = BitVec.ofNat 64 0)
    (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 k)
    (hM : S2Mem SP RP AP BP (2 * k) 0 A B (memGetDyn acc) 0#64 saved s0.mem) :
    ∃ s', Reaches aMachine subU2FDec 23 s0 80 s'
      ∧ (∀ r, r ∉ s2TripRegs → s'.regs r = s0.regs r)
      ∧ S2Mem SP RP AP BP (2 * k) (2 * k) A B
          (memGetDyn (subFold (arr (2 * k) A) (arr (2 * k) B) (2 * k) (acc, 0#64)).1)
          (subFold (arr (2 * k) A) (arr (2 * k) B) (2 * k) (acc, 0#64)).2 saved s'.mem
      ∧ Keeps SP RP (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ s2TripRegs → s.regs r = s0.regs r) ∧ s.regs "%rdi" = BitVec.ofNat 64 t
      ∧ s.regs "%rbp" = BitVec.ofNat 64 (k - t)
      ∧ S2Mem SP RP AP BP (2 * k) (2 * t) A B
          (memGetDyn (subFold (arr (2 * k) A) (arr (2 * k) B) (2 * t) (acc, 0#64)).1)
          (subFold (arr (2 * k) A) (arr (2 * k) B) (2 * t) (acc, 0#64)).2 saved s.mem
      ∧ Keeps SP RP (2 * k) s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine subU2FDec 23 s 79 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, hdi, hbp, hm, hkp⟩
    have hc := subFold_snd_le (arr (2 * k) A) (arr (2 * k) B) acc (2 * t) (by omega)
    obtain ⟨M', edi, ebp, f', z', kp'⟩ := s2F_trip hS hsv t (by omega) _ _ hc s
      ((hf _ (by simp [s2TripRegs])).trans hrsp) hdi hm
    have h2 : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
    have hbp' : s.regs "%rbp" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [hbp]; congr 1; omega
    refine ⟨runBlockA s subU2FBody, reachF_body s, ?_, ?_, edi, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s subU2FBody).view.flagB (·.zf) = _
      rw [z', hbp', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [ebp, hbp', cnt_dec]; congr 1
    · rw [h2, subFold_succ, subFold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, hrdi, by simpa using hrbp, by simpa [subFold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, -, hm, hkp⟩ :=
    reaches_doWhile aMachine subU2FDec 23 79 subU2FDec_79 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hm, hkp⟩

/-! ## 4. The run of the program -/

/-- **`mpn_sub_n_u2_loop_owned` halts with the sub fold in `rp` and its borrow in `%rax`.**
    From an entry state with `rp`, `ap`, `bp` and the block count `k` in `%rdi`, `%rsi`,
    `%rdx`, `%rcx` and the `2k` words separated (`S2Sep`, frame base `%rsp - 96`), the machine
    runs the decoded program to its `ret` with the `2k` words of `rp` holding the first
    component of `subFold` of the entry words from borrow `0`, `%rax` its borrow, `%rsp` and
    the callee-saved registers as at the entry, and the memory outside the frame bytes and the
    `2k` words of `rp` as at the entry. -/
theorem s2F_halts (s0 : AState) (k : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hS : S2Sep (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      (2 * k)) :
    ∃ s', Halts aMachine subU2FDec 0 s0 s'
      ∧ (∀ i, i < 2 * k → wordsOf s'.mem (s0.regs "%rdi") i
          = memGetDyn (subFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).1 i)
      ∧ s'.regs "%rax" = (subFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p2, p4, pM, pz, pk⟩ := pre_run s0 (2 * k) k hrcx hS
  generalize hs1 : runBlockA s0 subU2Pre = s1 at p1 p2 p4 pM pz pk
  have hr1 : Reaches aMachine subU2FDec 0 s0 22 s1 := hs1 ▸ reachF_pre s0
  have pM' := pM.congr (R' := memGetDyn (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi"))))
    (fun i hi => (memGetDyn_arr _ _ i hi).symm)
  obtain ⟨s2, hr2, e2, M2, K2⟩ : ∃ s2, Reaches aMachine subU2FDec 0 s0 80 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-96)
      ∧ S2Mem (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
          (2 * k) (2 * k) (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
          (memGetDyn (subFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).1)
          (subFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).2 (s2SavedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (2 * k) s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, ?_, pk⟩
      · rw [step_je aMachine subU2FDec 22 80 s1 subU2FDec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        rw [pz]; simp
      · exact ⟨pM'.rp, pM'.ap, pM'.bp, by simpa [subFold] using pM'.bw, pM'.saved,
          fun j _ hj => absurd hj (by omega), fun j _ hj => absurd hj (by omega),
          fun i hi => absurd hi (by omega)⟩
    · have hstep : RInstrSemantics.step aMachine subU2FDec 22 s1 = some (.go 23 s1) := by
        rw [step_je aMachine subU2FDec 22 80 s1 subU2FDec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, M2, K2⟩ := s2F_loop hS (s2SavedOf_offs s0)
        (Nat.pos_of_ne_zero hk) _ s1 p1 p2 p4 pM'
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-96) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := post_run s0 s2 _ e2 M2.saved
  refine ⟨runBlockA s2 subU2Post, halts_of_reaches (hr2.trans (reachF_post s2)) subU2FDec_88, ?_,
    by rw [q3]; exact M2.bw, by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FBytesValue
