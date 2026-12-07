/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb `addmul_1` without the `ADC` rewrite on the address machine

The decoded program `MpnAddmulU2FShipped.amU2FDec` has run 1's prologue and epilogue and a trip that
differs from run 1's (`MpnAddmulU2BytesValue`) only where `adcOfFused` had rewritten a fused carry-in: there the
trip has `adcx` in place of `adc` (`mAF`, `mBF`). `adcx` and `adc` give the same
word and carry flag (`x86_ADCX_eq`, `adcx_zero`), so the segments meet run 1's statements, and the
trip, the loop and the run are run 1's proofs over the new program, with run 1's invariant,
prologue and epilogue.

## Main results

* `mAF_run`, `mBF_run`: the segments with `adcx`.
* `amF_trip`, `amF_loop`, `amF_halts`: the trip, the loop and the run of the program.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx eA_adc flA_adc_cf adc_zero two_mul_ofNat)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_add eA_add_imm eA_sub_imm eA_imul eA_mulx
   eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf rd_at_ne
   rd_at_same)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL mulx_hi)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (mulHiW)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal bignumVal_snoc)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2Shipped (amU2Pre amU2Post)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue

/-! ## 1. The segments with `adcx` -/

/-- `adcx` of two zero words at carry-in `b` is the carry word `cw b`. -/
theorem adcx_zero (b : Bool) : (x86_ADCX (0#64) (0#64) b).2 = cw b := by
  cases b <;> rfl

def mAF : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r9" (.reg "%rbp"), .bt "%rcx" (.imm 0), .adcxMem "%r9" "%rsp" 24
  , .mov "%rcx" (.reg "%rax"), .adcx "%rcx" (.reg "%r10"), .mov "%rax" (.imm 0)
  , .mov "%rdi" (.reg "%rax"), .adcx "%rdi" (.reg "%rax"), .mov "%rax" (.reg "%r12")
  , .add "%rax" (.reg "%rdi"), .mov "%rdi" (.reg "%rax") ]

def mBF : List (JInstr 64) :=
  [ .mov "%rax" (.imm 0), .mov "%rbp" (.reg "%r11"), .bt "%rax" (.imm 0), .adcx "%rbp" (.reg "%r9")
  , .mov "%rax" (.reg "%r13"), .adcx "%rax" (.reg "%rcx"), .mov "%rcx" (.imm 0)
  , .mov "%r10" (.reg "%rcx"), .adcx "%r10" (.reg "%rcx"), .mov "%rcx" (.reg "%rdi")
  , .add "%rcx" (.reg "%r10"), .mov "%rdi" (.reg "%rcx") ]

theorem amU2BodyF_eq : amU2FBody = mI ++ mL ++ mP "%r10" "%rbp" ++ mP "%r12" "%rax" ++ mAF ++ mBF ++ mT :=
  rfl

theorem mAF_run (sa : AState) (C : BitVec 64)
    (h24 : read64 sa.mem (at' (sa.regs "%rsp") 24) = C) :
    (runBlockA sa mAF).regs "%r9" = (waddcarry (sa.regs "%rbp") C false).2
    ∧ (runBlockA sa mAF).regs "%rcx"
        = (waddcarry (sa.regs "%rax") (sa.regs "%r10") (waddcarry (sa.regs "%rbp") C false).1).2
    ∧ (runBlockA sa mAF).regs "%rdi" = sa.regs "%r12"
        + cw (waddcarry (sa.regs "%rax") (sa.regs "%r10") (waddcarry (sa.regs "%rbp") C false).1).1
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r9" → r ≠ "%rax" → r ≠ "%rdi" → (runBlockA sa mAF).regs r = sa.regs r)
    ∧ (runBlockA sa mAF).mem = sa.mem := by
  simp only [mAF, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcxMem,
    eA_adcx, eA_add, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · simp only [cfOf, h24, x86_ADCX_eq]
    rfl
  · simp only [cfOf, h24, x86_ADCX_eq, x86_ADCX_eq]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    simp only [cfOf, h24, x86_ADCX_eq,
      Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]

theorem mBF_run (sa : AState) :
    (runBlockA sa mBF).regs "%rbp" = (waddcarry (sa.regs "%r11") (sa.regs "%r9") false).2
    ∧ (runBlockA sa mBF).regs "%rax"
        = (waddcarry (sa.regs "%r13") (sa.regs "%rcx") (waddcarry (sa.regs "%r11") (sa.regs "%r9") false).1).2
    ∧ (runBlockA sa mBF).regs "%rdi" = sa.regs "%rdi"
        + cw (waddcarry (sa.regs "%r13") (sa.regs "%rcx") (waddcarry (sa.regs "%r11") (sa.regs "%r9") false).1).1
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%rbp" → r ≠ "%rax" → r ≠ "%rdi" → r ≠ "%r10" →
        (runBlockA sa mBF).regs r = sa.regs r)
    ∧ (runBlockA sa mBF).mem = sa.mem := by
  simp only [mBF, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_add, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · simp only [cfOf, x86_ADCX_eq, x86_ADCX_eq]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    simp only [cfOf, x86_ADCX_eq,
      Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]


/-! ## 2. One trip -/

/-- **One trip is `amTrip` on the two limbs.** From a state at the head of trip `t` with
    `2t + 2 ≤ n`, the accumulator `R` in the words of `rp`, the carry limb `C` in the frame word
    `24` and the trip index `t` in the frame word `32`, `runBlockA` of the trip writes the two
    limbs of `amTrip` at `2t` and `2t + 1`, its carry limb at `24` and `t + 1` at `32`, steps
    the count, writes no register outside `amTripRegs`, and sets the zero flag exactly when the
    decremented count is zero. -/
theorem amF_trip {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) (t : Nat)
    (ht : 2 * t + 2 ≤ n) (sa : AState) (hrsp : sa.regs "%rsp" = SP)
    (hM : AMMem SP RP UP V n R U C (BitVec.ofNat 64 t) saved sa.mem) :
    AMMem SP RP UP V n
        (upd2 R t (amTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).1
          (amTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).2.1) U
        (amTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).2.2
        (BitVec.ofNat 64 (t + 1)) saved (runBlockA sa amU2FBody).mem
    ∧ (runBlockA sa amU2FBody).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ∉ amTripRegs → (runBlockA sa amU2FBody).regs r = sa.regs r)
    ∧ (runBlockA sa amU2FBody).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa amU2FBody).mem := by
  have h0 : 2 * t < n := by omega
  have h1 : 2 * t + 1 < n := by omega
  rw [amU2BodyF_eq]
  simp only [runBlockA_append]
  -- indices
  obtain ⟨i6, iM, fI⟩ := mI_run sa t (by rw [hrsp]; exact hM.ti)
  generalize hs1 : runBlockA sa mI = s1 at i6 iM fI
  rw [hrsp] at iM
  have e1sp : s1.regs "%rsp" = SP := (fI _ (by decide) (by decide) (by decide) (by decide)).trans hrsp
  have M1 := hM.scratch hS hsv 16 (.inl rfl) (BitVec.ofNat 64 (2 * t + 1))
  rw [← iM] at M1
  have h16a : read64 s1.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by rw [iM, rd_at_same]
  -- loads
  obtain ⟨l10, l11, l12, l13, fL, mL'⟩ := mL_run s1 UP RP (BitVec.ofNat 64 (2 * t + 1))
    (by rw [e1sp]; exact M1.up) (by rw [e1sp]; exact M1.rp) (by rw [e1sp]; exact h16a)
  generalize hs2 : runBlockA s1 mL = s2 at l10 l11 l12 l13 fL mL'
  rw [i6, M1.upw _ h0] at l10
  rw [i6, M1.rpw _ h0] at l11
  rw [M1.upw _ h1] at l12
  rw [M1.rpw _ h1] at l13
  have e2sp : s2.regs "%rsp" = SP :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e1sp
  have e2si : s2.regs "%rsi" = BitVec.ofNat 64 (2 * t) :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans i6
  rw [← mL'] at M1 h16a
  -- products
  obtain ⟨p0lo, p0hi, fP0, mP0'⟩ := mP0_run s2 V (by rw [e2sp]; exact M1.v)
  generalize hs3 : runBlockA s2 (mP "%r10" "%rbp") = s3 at p0lo p0hi fP0 mP0'
  rw [l10] at p0lo p0hi
  rw [e2sp] at mP0'
  have M2 := M1.scratch hS hsv (-128) (.inr rfl) (s2.regs "%rsi")
  rw [← mP0'] at M2
  have h16b : read64 s3.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [mP0', rd_at _ _ _ (-128) 16 (by decide)]; simpa using h16a
  have e3sp : s3.regs "%rsp" = SP :=
    (fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e2sp
  obtain ⟨p1lo, p1hi, fP1, mP1'⟩ := mP1_run s3 V (by rw [e3sp]; exact M2.v)
  generalize hs4 : runBlockA s3 (mP "%r12" "%rax") = s4 at p1lo p1hi fP1 mP1'
  rw [fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide), l12] at p1lo p1hi
  rw [e3sp] at mP1'
  have M3 := M2.scratch hS hsv (-128) (.inr rfl) (s3.regs "%rsi")
  rw [← mP1'] at M3
  have h16c : read64 s4.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [mP1', rd_at _ _ _ (-128) 16 (by decide)]; simpa using h16b
  have e4sp : s4.regs "%rsp" = SP :=
    (fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e3sp
  -- chain A
  obtain ⟨a9, aCx, aDi, fA, mAF'⟩ := mAF_run s4 C (by rw [e4sp]; exact M3.cy)
  generalize hs5 : runBlockA s4 mAF = s5 at a9 aCx aDi fA mAF'
  have e4bp : s4.regs "%rbp" = U (2 * t) * V :=
    (fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans p0lo
  have e4r10 : s4.regs "%r10" = mulHiW (U (2 * t)) V :=
    (fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans p0hi
  rw [e4bp] at a9 aCx aDi
  rw [p1lo, e4r10] at aCx aDi
  rw [p1hi] at aDi
  -- chain B
  obtain ⟨bBp, bAx, bDi, fB, mBF'⟩ := mBF_run s5
  generalize hs6 : runBlockA s5 mBF = s6 at bBp bAx bDi fB mBF'
  have e5r11 : s5.regs "%r11" = R (2 * t) := by
    rw [fA _ (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide), l11]
  have e5r13 : s5.regs "%r13" = R (2 * t + 1) := by
    rw [fA _ (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide), l13]
  rw [e5r11, a9] at bBp bAx bDi
  rw [e5r13, aCx] at bAx bDi
  rw [aDi] at bDi
  -- registers into the tail
  have f6 : ∀ r, r ∉ amTripRegs → s6.regs r = sa.regs r := by
    intro r hr
    simp only [amTripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, -⟩ := hr
    rw [fB r q9 q10 q11 q12 q3, fA r q9 q2 q11 q12, fP1 r q9 q8 q7 q11 q5,
      fP0 r q9 q8 q7 q10 q3, fL r q7 q8 q3 q4 q5 q6, fI r q1 q2 q3 q8]
  have e6sp : s6.regs "%rsp" = SP := (f6 _ (by decide)).trans hrsp
  have e6si : s6.regs "%rsi" = BitVec.ofNat 64 (2 * t) := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide), e2si]
  have e6r8 : s6.regs "%r8" = sa.regs "%r8" := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fI _ (by decide) (by decide) (by decide) (by decide)]
  have m6 : s6.mem = s4.mem := by rw [mBF', mAF']
  rw [← m6] at M3 h16c
  -- the trip values
  have hq : amTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C
      = (s6.regs "%rbp", s6.regs "%rax", s6.regs "%rdi") := by
    rw [bBp, bAx, bDi]; rfl
  rw [hq]
  -- tail
  have d0 := hS.rs (2 * t) h0
  have d1 := hS.rs (2 * t + 1) h1
  have T1 : read64 (write64 s6.mem (ix RP (s6.regs "%rsi")) (s6.regs "%rbp"))
      (at' (s6.regs "%rsp") 104) = RP := by
    rw [e6sp, e6si, read64_write64_of_disjoint _ _ _ _ (d0 104 (by decide))]; exact M3.rp
  have T2 : read64 (write64 s6.mem (ix RP (s6.regs "%rsi")) (s6.regs "%rbp"))
      (at' (s6.regs "%rsp") 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [e6sp, e6si, read64_write64_of_disjoint _ _ _ _ (d0 16 (by decide))]; exact h16c
  have T3 : read64 (write64 (write64 (write64 s6.mem (ix RP (s6.regs "%rsi")) (s6.regs "%rbp"))
      (ix RP (BitVec.ofNat 64 (2 * t + 1))) (s6.regs "%rax")) (at' (s6.regs "%rsp") 24)
        (s6.regs "%rdi")) (at' (s6.regs "%rsp") 32) = BitVec.ofNat 64 t := by
    rw [e6sp, rd_at _ _ _ 24 32 (by decide)]
    simp only [show ¬ (24 : Int) = 32 from by decide, ite_false]
    rw [read64_write64_of_disjoint _ _ _ _ (d1 32 (by decide)), e6si,
      read64_write64_of_disjoint _ _ _ _ (d0 32 (by decide))]
    exact M3.ti
  obtain ⟨tm, t8, fT, tz⟩ := mT_run s6 RP (BitVec.ofNat 64 (2 * t + 1)) (BitVec.ofNat 64 t)
    (by rw [e6sp]; exact M3.rp) T1 T2 T3
  generalize hs7 : runBlockA s6 mT = s7 at tm t8 fT tz
  rw [e6si, e6sp] at tm
  have K6 : Keeps SP RP n sa.mem s6.mem := by
    rw [m6, mP1', mP0', mL', iM]
    exact Keeps.slot hS (-128) (by decide) _ (Keeps.slot hS (-128) (by decide) _
      (Keeps.slot hS 16 (by decide) _ (Keeps.refl _)))
  have e1 : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by simp [BitVec.ofNat_add]
  refine ⟨?_, by rw [t8, e6r8], ?_, by rw [tz, e6r8], ?_⟩
  · rw [tm, e1]
    have N := (((M3.out hS hsv h0 (s6.regs "%rbp")).out hS hsv h1 (s6.regs "%rax")).setC hS hsv
      (s6.regs "%rdi")).setT hS hsv (BitVec.ofNat 64 t + 1)
    rw [e1] at N
    refine N.congr ?_
    intro i hi
    simp only [upd2]
  · intro r hr
    have hr' := hr
    simp only [amTripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨-, -, -, -, -, -, q7, q8, -, -, -, -, q13⟩ := hr'
    rw [fT r q7 q8 q13]
    exact f6 r hr
  · rw [tm]
    exact Keeps.slot hS 32 (by decide) _ (Keeps.slot hS 24 (by decide) _
      (Keeps.out _ h1 _ (Keeps.out _ h0 _ K6)))


/-! ## 3. The loop -/

theorem amU2FDec_body : amU2FDec = (amU2Pre.map RInstr.op ++ [RInstr.jcc 4 105])
      ++ amU2FBody.map RInstr.op ++ ([RInstr.jcc 5 23] ++ amU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amU2FDec, List.append_assoc]

theorem amU2FDec_pre : amU2FDec = ([] : List RInstr) ++ amU2Pre.map RInstr.op
      ++ ([RInstr.jcc 4 105] ++ amU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]
        ++ amU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amU2FDec, List.append_assoc, List.nil_append]

theorem amU2FDec_post : amU2FDec = (amU2Pre.map RInstr.op ++ [RInstr.jcc 4 105]
      ++ amU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]) ++ amU2Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [amU2FDec, List.append_assoc]

theorem reachF_body (s : AState) : Reaches aMachine amU2FDec 23 s 104 (runBlockA s amU2FBody) := by
  have h := reaches_ops aMachine (amU2Pre.map RInstr.op ++ [RInstr.jcc 4 105]) amU2FBody
    ([RInstr.jcc 5 23] ++ amU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← amU2FDec_body] at h
  exact h

theorem reachF_pre (s : AState) : Reaches aMachine amU2FDec 0 s 22 (runBlockA s amU2Pre) := by
  have h := reaches_ops aMachine [] amU2Pre
    ([RInstr.jcc 4 105] ++ amU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]
      ++ amU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← amU2FDec_pre] at h
  exact h

theorem reachF_post (s : AState) : Reaches aMachine amU2FDec 105 s 113 (runBlockA s amU2Post) := by
  have h := reaches_ops aMachine (amU2Pre.map RInstr.op ++ [RInstr.jcc 4 105]
      ++ amU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]) amU2Post [RInstr.ret] s
  rw [aMachine_runBlock, ← amU2FDec_post] at h
  exact h

theorem amU2FDec_22 : amU2FDec[22]? = some (.jcc 4 105) := rfl
theorem amU2FDec_104 : amU2FDec[104]? = some (.jcc 5 23) := rfl
theorem amU2FDec_113 : amU2FDec[113]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips.** From index `23` with the count `k > 0`, the
    carry `0` and the trip index `0` in the frame, the machine reaches index `105` with
    `amFold` of the entry accumulator in the words of `rp` and its carry limb at `24`. -/
theorem amF_loop {SP RP UP V : BitVec 64} {k : Nat} {R0 U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP (2 * k)) (hsv : SavedOK saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP)
    (hr8 : s0.regs "%r8" = BitVec.ofNat 64 k)
    (hM : AMMem SP RP UP V (2 * k) R0 U 0#64 (BitVec.ofNat 64 0) saved s0.mem) :
    ∃ s', Reaches aMachine amU2FDec 23 s0 105 s'
      ∧ (∀ r, r ∉ amTripRegs → s'.regs r = s0.regs r)
      ∧ AMMem SP RP UP V (2 * k) (amFold U V k (R0, 0#64)).1 U (amFold U V k (R0, 0#64)).2
          (BitVec.ofNat 64 k) saved s'.mem
      ∧ Keeps SP RP (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ amTripRegs → s.regs r = s0.regs r) ∧ s.regs "%r8" = BitVec.ofNat 64 (k - t)
      ∧ AMMem SP RP UP V (2 * k) (amFold U V t (R0, 0#64)).1 U (amFold U V t (R0, 0#64)).2
          (BitVec.ofNat 64 t) saved s.mem
      ∧ Keeps SP RP (2 * k) s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine amU2FDec 23 s 104 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, h8, hm, hkp⟩
    obtain ⟨M', e8, f', z', kp'⟩ := amF_trip hS hsv t (by omega) s
      ((hf _ (by simp [amTripRegs])).trans hrsp) hm
    have h8' : s.regs "%r8" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [h8]; congr 1; omega
    refine ⟨runBlockA s amU2FBody, reachF_body s, ?_, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s amU2FBody).view.flagB (·.zf) = _
      rw [z', h8', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [e8, h8', cnt_dec]; congr 1
    · rw [amFold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, by simpa using hr8, by simpa [amFold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, hm, hkp⟩ :=
    reaches_doWhile aMachine amU2FDec 23 104 amU2FDec_104 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hm, hkp⟩

/-! ## 4. The run of the program -/

/-- **`mpn_addmul_1_u2_loop_owned` halts with the model fold in `rp` and its carry limb in
    `%rax`.** From an entry state with `rp`, `up`, the block count `k` and `v` in `%rdi`,
    `%rsi`, `%rdx`, `%rcx` and the `2k` words separated (`AMSep`, frame base `%rsp - 112`), the
    machine runs the decoded program to its `ret` with the `2k` words of `rp` holding `amFold`
    of the entry words from carry `0`, `%rax` its carry limb, `%rsp` and the callee-saved
    registers as at the entry, and the memory outside the frame bytes and the `2k` words of
    `rp` as at the entry. -/
theorem amF_halts (s0 : AState) (k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AMSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (2 * k)) :
    ∃ s', Halts aMachine amU2FDec 0 s0 s'
      ∧ (∀ i, i < 2 * k → wordsOf s'.mem (s0.regs "%rdi") i
          = (amFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 i)
      ∧ s'.regs "%rax" = (amFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p8, pM, pz, pk⟩ := pre_run s0 (2 * k) k hrdx hS
  generalize hs1 : runBlockA s0 amU2Pre = s1 at p1 p8 pM pz pk
  have hr1 : Reaches aMachine amU2FDec 0 s0 22 s1 := hs1 ▸ reachF_pre s0
  obtain ⟨s2, hr2, e2, M2, K2⟩ : ∃ s2, Reaches aMachine amU2FDec 0 s0 105 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-112)
      ∧ AMMem (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rcx")
          (2 * k) (amFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 (wordsOf s0.mem (s0.regs "%rsi"))
          (amFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2 (BitVec.ofNat 64 k) (amSavedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [amFold] using pM, pk⟩
      rw [step_je aMachine amU2FDec 22 105 s1 amU2FDec_22]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine amU2FDec 22 s1 = some (.go 23 s1) := by
        rw [step_je aMachine amU2FDec 22 105 s1 amU2FDec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, M2, K2⟩ := amF_loop hS (amSavedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 p8 pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-112) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := post_run s0 s2 _ e2 M2.saved
  refine ⟨runBlockA s2 amU2Post, halts_of_reaches (hr2.trans (reachF_post s2)) amU2FDec_113, ?_,
    by rw [q3]; exact M2.cy, by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FBytesValue
