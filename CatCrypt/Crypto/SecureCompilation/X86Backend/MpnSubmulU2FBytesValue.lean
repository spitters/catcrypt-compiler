/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2BytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb `submul_1` without the `ADC` rewrite on the address machine

The decoded program `MpnSubmulU2FShipped.smU2FDec` has run 1's prologue and epilogue and a trip that
differs from run 1's (`MpnSubmulU2BytesValue`) only where `adcOfFused` had rewritten a fused carry-in: there the
trip has `adcx` in place of `adc` (`sAF`, `sBF`, `sWF`). `adcx` and `adc` give the same
word and carry flag (`x86_ADCX_eq`, `adcx_zero`), so the segments meet run 1's statements, and the
trip, the loop and the run are run 1's proofs over the new program, with run 1's invariant,
prologue and epilogue.

## Main results

* `sAF_run`, `sBF_run`, `sWF_run`: the segments with `adcx`.
* `smF_trip`, `smF_loop`, `smF_halts`: the trip, the loop and the run of the program.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx eA_adc flA_adc_cf adc_zero two_mul_ofNat)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
  (waddcarry_val mul_val mulHiW_le cw_le add_cw_toNat eA_storeMem_imm eA_adcxMem x86_ADCX_eq
   adc_word adc_cf mI mI_run amOffs InFrB InOutB AMSep SavedOK savedOK_mem upd2 Keeps
   Keeps.refl Keeps.trans Keeps.slot Keeps.out bignumVal_range_succ bignumVal_congr amSavedOf
   amSavedOf_ok ArrOK ArrOK.slot at'_at')
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_xor eA_add eA_add_imm eA_sub eA_sub_imm
   eA_imul eA_mulx eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf
   rd_at_ne rd_at_same xor_allOnes)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (mulHiW)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal bignumVal_snoc)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2Shipped (smU2Pre smU2Post)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2BytesValue

/-! ## 1. The segments with `adcx` -/

/-- `adcx` of two zero words at carry-in `b` is the carry word `cw b`. -/
theorem adcx_zero (b : Bool) : (x86_ADCX (0#64) (0#64) b).2 = cw b := by
  cases b <;> rfl

def sAF : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r9" (.reg "%rbp"), .bt "%rcx" (.imm 0), .adcxMem "%r9" "%rsp" 24
  , .mov "%rcx" (.reg "%rax"), .adcx "%rcx" (.reg "%r10"), .mov "%rax" (.imm 0)
  , .mov "%r10" (.reg "%rax"), .adcx "%r10" (.reg "%rax"), .mov "%rax" (.reg "%r12")
  , .add "%rax" (.reg "%r10"), .mov "%rbp" (.reg "%rax") ]

def sBF : List (JInstr 64) :=
  [ .mov "%r9" (.imm 1), .mov "%r10" (.imm 18446744073709551615), .mov "%r12" (.imm 0)
  , .mov "%r13" (.reg "%r9"), .bt "%r12" (.imm 0), .adcx "%r13" (.reg "%r10")
  , .mov "%r9" (.reg "%r11"), .adcx "%r9" (.reg "%rax"), .loadMem "%rax" "%rsp" 8
  , .adcx "%rax" (.reg "%rcx") ]

def sWF : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r10" (.reg "%rcx"), .adcx "%r10" (.reg "%rcx")
  , .mov "%rcx" (.imm 1), .mov "%r11" (.reg "%rcx"), .sub "%r11" (.reg "%r10")
  , .mov "%rcx" (.reg "%r11"), .mov "%r10" (.reg "%rbp"), .add "%r10" (.reg "%rcx")
  , .mov "%rcx" (.reg "%r10") ]

theorem smU2BodyF_eq :
    smU2FBody = mI ++ sL ++ sP "%r10" "%rbp" ++ sP "%r12" "%rax" ++ sAF ++ sN ++ sBF ++ sWF ++ sT := rfl

theorem sAF_run (sa : AState) (C : BitVec 64)
    (h24 : read64 sa.mem (at' (sa.regs "%rsp") 24) = C) :
    (runBlockA sa sAF).regs "%r9" = (waddcarry (sa.regs "%rbp") C false).2
    ∧ (runBlockA sa sAF).regs "%rcx"
        = (waddcarry (sa.regs "%rax") (sa.regs "%r10") (waddcarry (sa.regs "%rbp") C false).1).2
    ∧ (runBlockA sa sAF).regs "%rbp" = sa.regs "%r12"
        + cw (waddcarry (sa.regs "%rax") (sa.regs "%r10") (waddcarry (sa.regs "%rbp") C false).1).1
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r9" → r ≠ "%rax" → r ≠ "%r10" → r ≠ "%rbp" →
        (runBlockA sa sAF).regs r = sa.regs r)
    ∧ (runBlockA sa sAF).mem = sa.mem := by
  simp only [sAF, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcxMem,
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
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem sBF_run (sa : AState) (R1 : BitVec 64)
    (h8 : read64 sa.mem (at' (sa.regs "%rsp") 8) = R1) :
    (runBlockA sa sBF).regs "%r9" = (waddcarry (sa.regs "%r11") (sa.regs "%rax") true).2
    ∧ (runBlockA sa sBF).regs "%rax"
        = (waddcarry R1 (sa.regs "%rcx") (waddcarry (sa.regs "%r11") (sa.regs "%rax") true).1).2
    ∧ cfOf (runBlockA sa sBF)
        = (waddcarry R1 (sa.regs "%rcx") (waddcarry (sa.regs "%r11") (sa.regs "%rax") true).1).1
    ∧ (∀ r, r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r12" → r ≠ "%r13" → r ≠ "%rax" →
        (runBlockA sa sBF).regs r = sa.regs r)
    ∧ (runBlockA sa sBF).mem = sa.mem := by
  simp only [sBF, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_loadMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · simp only [cfOf, x86_ADCX_eq, 
      Option.getD_some, x86_ADCX_eq, h8]
    rfl
  · simp only [cfOf, x86_ADCX_eq, 
      Option.getD_some, h8]
    rfl
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem sWF_run (sa : AState) :
    (runBlockA sa sWF).regs "%rcx" = sa.regs "%rbp" + (BitVec.ofNat 64 1 - cw (cfOf sa))
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r10" → r ≠ "%r11" → (runBlockA sa sWF).regs r = sa.regs r)
    ∧ (runBlockA sa sWF).mem = sa.mem := by
  simp only [sWF, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_adcx, eA_sub, eA_add,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    rfl
  · intro r h1 h2 h3
    simp [h1, h2, h3]


/-! ## 2. One trip -/

/-- **One trip is `smTrip` on the two limbs**, with the multiplier `V` in `%rdi`. -/
theorem smF_trip {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) (t : Nat)
    (ht : 2 * t + 2 ≤ n) (sa : AState) (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = V)
    (hM : SMMem SP RP UP n R U C (BitVec.ofNat 64 t) saved sa.mem) :
    SMMem SP RP UP n
        (upd2 R t (smTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).1
          (smTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).2.1) U
        (smTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).2.2
        (BitVec.ofNat 64 (t + 1)) saved (runBlockA sa smU2FBody).mem
    ∧ (runBlockA sa smU2FBody).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ∉ smTripRegs → (runBlockA sa smU2FBody).regs r = sa.regs r)
    ∧ (runBlockA sa smU2FBody).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa smU2FBody).mem := by
  have h0 : 2 * t < n := by omega
  have h1 : 2 * t + 1 < n := by omega
  rw [smU2BodyF_eq]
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
  obtain ⟨l10, l11, l12, fL, mL'⟩ := sL_run s1 UP RP (BitVec.ofNat 64 (2 * t + 1))
    (by rw [e1sp]; exact M1.up) (by rw [e1sp]; exact M1.rp) (by rw [e1sp]; exact h16a)
  generalize hs2 : runBlockA s1 sL = s2 at l10 l11 l12 fL mL'
  rw [i6, M1.upw _ h0] at l10
  rw [i6, M1.rpw _ h0] at l11
  rw [M1.upw _ h1] at l12
  rw [e1sp, M1.rpw _ h1] at mL'
  have e2sp : s2.regs "%rsp" = SP :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e1sp
  have e2si : s2.regs "%rsi" = BitVec.ofNat 64 (2 * t) :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans i6
  have e2di : s2.regs "%rdi" = V :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((fI _ (by decide) (by decide) (by decide) (by decide)).trans hrdi)
  have M2 := M1.scratch hS hsv 8 (.inr (.inr rfl)) (R (2 * t + 1))
  rw [← mL'] at M2
  have h16b : read64 s2.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [mL', rd_at _ _ _ 8 16 (by decide)]; simpa using h16a
  have h8b : read64 s2.mem (at' SP 8) = R (2 * t + 1) := by rw [mL', rd_at_same]
  -- products
  obtain ⟨p0lo, p0hi, fP0, mP0'⟩ := sP0_run s2
  generalize hs3 : runBlockA s2 (sP "%r10" "%rbp") = s3 at p0lo p0hi fP0 mP0'
  rw [l10, e2di] at p0lo p0hi
  rw [e2sp] at mP0'
  have M3 := M2.scratch hS hsv (-128) (.inr (.inl rfl)) (s2.regs "%rsi")
  rw [← mP0'] at M3
  have h16c : read64 s3.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [mP0', rd_at _ _ _ (-128) 16 (by decide)]; simpa using h16b
  have h8c : read64 s3.mem (at' SP 8) = R (2 * t + 1) := by
    rw [mP0', rd_at _ _ _ (-128) 8 (by decide)]; simpa using h8b
  have e3sp : s3.regs "%rsp" = SP := (fP0 _ (by decide) (by decide) (by decide) (by decide)).trans e2sp
  have e3di : s3.regs "%rdi" = V := (fP0 _ (by decide) (by decide) (by decide) (by decide)).trans e2di
  obtain ⟨p1lo, p1hi, fP1, mP1'⟩ := sP1_run s3
  generalize hs4 : runBlockA s3 (sP "%r12" "%rax") = s4 at p1lo p1hi fP1 mP1'
  rw [fP0 _ (by decide) (by decide) (by decide) (by decide), l12, e3di] at p1lo p1hi
  rw [e3sp] at mP1'
  have M4 := M3.scratch hS hsv (-128) (.inr (.inl rfl)) (s3.regs "%rsi")
  rw [← mP1'] at M4
  have h16d : read64 s4.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [mP1', rd_at _ _ _ (-128) 16 (by decide)]; simpa using h16c
  have h8d : read64 s4.mem (at' SP 8) = R (2 * t + 1) := by
    rw [mP1', rd_at _ _ _ (-128) 8 (by decide)]; simpa using h8c
  have e4sp : s4.regs "%rsp" = SP := (fP1 _ (by decide) (by decide) (by decide) (by decide)).trans e3sp
  have e4bp : s4.regs "%rbp" = U (2 * t) * V :=
    (fP1 _ (by decide) (by decide) (by decide) (by decide)).trans p0lo
  have e4r10 : s4.regs "%r10" = mulHiW (U (2 * t)) V :=
    (fP1 _ (by decide) (by decide) (by decide) (by decide)).trans p0hi
  -- chain A
  obtain ⟨a9, aCx, aBp, fA, mA'⟩ := sAF_run s4 C (by rw [e4sp]; exact M4.cy)
  generalize hs5 : runBlockA s4 sAF = s5 at a9 aCx aBp fA mA'
  rw [e4bp] at a9 aCx aBp
  rw [p1lo, e4r10] at aCx aBp
  rw [p1hi] at aBp
  -- complements
  obtain ⟨nAx, nCx, fN, mN'⟩ := sN_run s5
  generalize hs6 : runBlockA s5 sN = s6 at nAx nCx fN mN'
  rw [a9] at nAx
  rw [aCx] at nCx
  -- chain B
  have e6sp : s6.regs "%rsp" = SP := by
    rw [fN _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide), e4sp]
  have m6 : s6.mem = s4.mem := by rw [mN', mA']
  obtain ⟨b9, bAx, bCf, fB, mB'⟩ := sBF_run s6 (R (2 * t + 1)) (by rw [e6sp, m6]; exact h8d)
  generalize hs7 : runBlockA s6 sBF = s7 at b9 bAx bCf fB mB'
  have e6r11 : s6.regs "%r11" = R (2 * t) := by
    rw [fN _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide), l11]
  rw [e6r11, nAx] at b9 bAx bCf
  rw [nCx] at bAx bCf
  -- the borrow limb
  obtain ⟨wCx, fW, mW'⟩ := sWF_run s7
  generalize hs8 : runBlockA s7 sWF = s8 at wCx fW mW'
  have e7bp : s7.regs "%rbp" = mulHiW (U (2 * t + 1)) V
      + cw (waddcarry (U (2 * t + 1) * V) (mulHiW (U (2 * t)) V)
          (waddcarry (U (2 * t) * V) C false).1).1 := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide) (by decide), aBp]
  rw [e7bp, bCf] at wCx
  -- registers into the tail
  have f8 : ∀ r, r ∉ smTripRegs → s8.regs r = sa.regs r := by
    intro r hr
    simp only [smTripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, -⟩ := hr
    rw [fW r q9 q3 q4, fB r q2 q3 q5 q6 q11, fN r q11 q3 q2 q9, fA r q9 q2 q11 q3 q10,
      fP1 r q9 q8 q11 q5, fP0 r q9 q8 q10 q3, fL r q7 q8 q3 q4 q5, fI r q1 q2 q3 q8]
  have e8sp : s8.regs "%rsp" = SP := (f8 _ (by decide)).trans hrsp
  have e8si : s8.regs "%rsi" = BitVec.ofNat 64 (2 * t) := by
    rw [fW _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide), e2si]
  have e8r8 : s8.regs "%r8" = sa.regs "%r8" := by
    rw [fW _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fI _ (by decide) (by decide) (by decide) (by decide)]
  have e8r9 : s8.regs "%r9" = s7.regs "%r9" := fW _ (by decide) (by decide) (by decide)
  have e8ax : s8.regs "%rax" = s7.regs "%rax" := fW _ (by decide) (by decide) (by decide)
  have m8 : s8.mem = s4.mem := by rw [mW', mB', m6]
  rw [← m8] at M4 h16d
  have hq : smTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C
      = (s8.regs "%r9", s8.regs "%rax", s8.regs "%rcx") := by
    rw [e8r9, e8ax, b9, bAx, wCx]; rfl
  rw [hq]
  have d0 := hS.rs (2 * t) h0
  have d1 := hS.rs (2 * t + 1) h1
  have T1 : read64 (write64 s8.mem (ix RP (s8.regs "%rsi")) (s8.regs "%r9"))
      (at' (s8.regs "%rsp") 104) = RP := by
    rw [e8sp, e8si, read64_write64_of_disjoint _ _ _ _ (d0 104 (by decide))]; exact M4.rp
  have T2 : read64 (write64 s8.mem (ix RP (s8.regs "%rsi")) (s8.regs "%r9"))
      (at' (s8.regs "%rsp") 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [e8sp, e8si, read64_write64_of_disjoint _ _ _ _ (d0 16 (by decide))]; exact h16d
  have T3 : read64 (write64 (write64 (write64 s8.mem (ix RP (s8.regs "%rsi")) (s8.regs "%r9"))
      (ix RP (BitVec.ofNat 64 (2 * t + 1))) (s8.regs "%rax")) (at' (s8.regs "%rsp") 24)
        (s8.regs "%rcx")) (at' (s8.regs "%rsp") 32) = BitVec.ofNat 64 t := by
    rw [e8sp, rd_at _ _ _ 24 32 (by decide)]
    simp only [show ¬ (24 : Int) = 32 from by decide, ite_false]
    rw [read64_write64_of_disjoint _ _ _ _ (d1 32 (by decide)), e8si,
      read64_write64_of_disjoint _ _ _ _ (d0 32 (by decide))]
    exact M4.ti
  obtain ⟨tm, t8, fT, tz⟩ := sT_run s8 RP (BitVec.ofNat 64 (2 * t + 1)) (BitVec.ofNat 64 t)
    (by rw [e8sp]; exact M4.rp) T1 T2 T3
  generalize hs9 : runBlockA s8 sT = s9 at tm t8 fT tz
  rw [e8si, e8sp] at tm
  have K8 : Keeps SP RP n sa.mem s8.mem := by
    rw [m8, mP1', mP0', mL', iM]
    exact Keeps.slot hS (-128) (by decide) _ (Keeps.slot hS (-128) (by decide) _
      (Keeps.slot hS 8 (by decide) _ (Keeps.slot hS 16 (by decide) _ (Keeps.refl _))))
  have e1 : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by simp [BitVec.ofNat_add]
  refine ⟨?_, by rw [t8, e8r8], ?_, by rw [tz, e8r8], ?_⟩
  · rw [tm, e1]
    have N := (((M4.out hS hsv h0 (s8.regs "%r9")).out hS hsv h1 (s8.regs "%rax")).setC hS hsv
      (s8.regs "%rcx")).setT hS hsv (BitVec.ofNat 64 t + 1)
    rw [e1] at N
    refine N.congr ?_
    intro i hi
    simp only [upd2]
  · intro r hr
    have hr' := hr
    simp only [smTripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨-, -, -, -, -, -, q7, q8, -, -, -, q12⟩ := hr'
    rw [fT r q7 q8 q12]
    exact f8 r hr
  · rw [tm]
    exact Keeps.slot hS 32 (by decide) _ (Keeps.slot hS 24 (by decide) _
      (Keeps.out _ h1 _ (Keeps.out _ h0 _ K8)))


/-! ## 3. The loop -/

theorem smU2FDec_body : smU2FDec = (smU2Pre.map RInstr.op ++ [RInstr.jcc 4 117])
      ++ smU2FBody.map RInstr.op ++ ([RInstr.jcc 5 22] ++ smU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [smU2FDec, List.append_assoc]

theorem smU2FDec_pre : smU2FDec = ([] : List RInstr) ++ smU2Pre.map RInstr.op
      ++ ([RInstr.jcc 4 117] ++ smU2FBody.map RInstr.op ++ [RInstr.jcc 5 22]
        ++ smU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [smU2FDec, List.append_assoc, List.nil_append]

theorem smU2FDec_post : smU2FDec = (smU2Pre.map RInstr.op ++ [RInstr.jcc 4 117]
      ++ smU2FBody.map RInstr.op ++ [RInstr.jcc 5 22]) ++ smU2Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [smU2FDec, List.append_assoc]

theorem reachF_body (s : AState) : Reaches aMachine smU2FDec 22 s 116 (runBlockA s smU2FBody) := by
  have h := reaches_ops aMachine (smU2Pre.map RInstr.op ++ [RInstr.jcc 4 117]) smU2FBody
    ([RInstr.jcc 5 22] ++ smU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← smU2FDec_body] at h
  exact h

theorem reachF_pre (s : AState) : Reaches aMachine smU2FDec 0 s 21 (runBlockA s smU2Pre) := by
  have h := reaches_ops aMachine [] smU2Pre
    ([RInstr.jcc 4 117] ++ smU2FBody.map RInstr.op ++ [RInstr.jcc 5 22]
      ++ smU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← smU2FDec_pre] at h
  exact h

theorem reachF_post (s : AState) : Reaches aMachine smU2FDec 117 s 125 (runBlockA s smU2Post) := by
  have h := reaches_ops aMachine (smU2Pre.map RInstr.op ++ [RInstr.jcc 4 117]
      ++ smU2FBody.map RInstr.op ++ [RInstr.jcc 5 22]) smU2Post [RInstr.ret] s
  rw [aMachine_runBlock, ← smU2FDec_post] at h
  exact h

theorem smU2FDec_21 : smU2FDec[21]? = some (.jcc 4 117) := rfl
theorem smU2FDec_116 : smU2FDec[116]? = some (.jcc 5 22) := rfl
theorem smU2FDec_125 : smU2FDec[125]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips.** From index `22` with the count `k > 0` in
    `%r8`, the multiplier in `%rdi`, the borrow `0` and the trip index `0` in the frame, the
    machine reaches index `117` with `smFold` of the entry accumulator in the words of `rp` and
    its borrow limb at `24`. -/
theorem smF_loop {SP RP UP V : BitVec 64} {k : Nat} {R0 U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP (2 * k)) (hsv : SavedOK saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = V)
    (hr8 : s0.regs "%r8" = BitVec.ofNat 64 k)
    (hM : SMMem SP RP UP (2 * k) R0 U 0#64 (BitVec.ofNat 64 0) saved s0.mem) :
    ∃ s', Reaches aMachine smU2FDec 22 s0 117 s'
      ∧ (∀ r, r ∉ smTripRegs → s'.regs r = s0.regs r)
      ∧ SMMem SP RP UP (2 * k) (smFold U V k (R0, 0#64)).1 U (smFold U V k (R0, 0#64)).2
          (BitVec.ofNat 64 k) saved s'.mem
      ∧ Keeps SP RP (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ smTripRegs → s.regs r = s0.regs r) ∧ s.regs "%r8" = BitVec.ofNat 64 (k - t)
      ∧ SMMem SP RP UP (2 * k) (smFold U V t (R0, 0#64)).1 U (smFold U V t (R0, 0#64)).2
          (BitVec.ofNat 64 t) saved s.mem
      ∧ Keeps SP RP (2 * k) s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine smU2FDec 22 s 116 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, h8, hm, hkp⟩
    obtain ⟨M', e8, f', z', kp'⟩ := smF_trip hS hsv t (by omega) s
      ((hf _ (by simp [smTripRegs])).trans hrsp) ((hf _ (by simp [smTripRegs])).trans hrdi) hm
    have h8' : s.regs "%r8" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [h8]; congr 1; omega
    refine ⟨runBlockA s smU2FBody, reachF_body s, ?_, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s smU2FBody).view.flagB (·.zf) = _
      rw [z', h8', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [e8, h8', cnt_dec]; congr 1
    · rw [smFold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, by simpa using hr8, by simpa [smFold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, hm, hkp⟩ :=
    reaches_doWhile aMachine smU2FDec 22 116 smU2FDec_116 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hm, hkp⟩

/-! ## 4. The run of the program -/

/-- **`mpn_submul_1_u2_loop_owned` halts with the model fold in `rp` and its borrow limb in
    `%rax`.** From an entry state with `rp`, `up`, the block count `k` and `v` in `%rdi`,
    `%rsi`, `%rdx`, `%rcx` and the `2k` words separated (`AMSep`, frame base `%rsp - 112`), the
    machine runs the decoded program to its `ret` with the `2k` words of `rp` holding `smFold`
    of the entry words from borrow `0`, `%rax` its borrow limb, `%rsp` and the callee-saved
    registers as at the entry, and the memory outside the frame bytes and the `2k` words of
    `rp` as at the entry. -/
theorem smF_halts (s0 : AState) (k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AMSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (2 * k)) :
    ∃ s', Halts aMachine smU2FDec 0 s0 s'
      ∧ (∀ i, i < 2 * k → wordsOf s'.mem (s0.regs "%rdi") i
          = (smFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 i)
      ∧ s'.regs "%rax" = (smFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p8, pdi, pM, pz, pk⟩ := pre_run s0 (2 * k) k hrdx hS
  generalize hs1 : runBlockA s0 smU2Pre = s1 at p1 p8 pdi pM pz pk
  have hr1 : Reaches aMachine smU2FDec 0 s0 21 s1 := hs1 ▸ reachF_pre s0
  obtain ⟨s2, hr2, e2, M2, K2⟩ : ∃ s2, Reaches aMachine smU2FDec 0 s0 117 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-112)
      ∧ SMMem (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi")
          (2 * k) (smFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 (wordsOf s0.mem (s0.regs "%rsi"))
          (smFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2 (BitVec.ofNat 64 k) (amSavedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [smFold] using pM, pk⟩
      rw [step_je aMachine smU2FDec 21 117 s1 smU2FDec_21]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine smU2FDec 21 s1 = some (.go 22 s1) := by
        rw [step_je aMachine smU2FDec 21 117 s1 smU2FDec_21]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, M2, K2⟩ := smF_loop hS (amSavedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 pdi p8 pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-112) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := MpnAddmulU2BytesValue.post_run s0 s2 _ e2 M2.saved
  rw [← smU2Post_eq] at q1 q2 q3 q4
  refine ⟨runBlockA s2 smU2Post, halts_of_reaches (hr2.trans (reachF_post s2)) smU2FDec_125, ?_,
    by rw [q3]; exact M2.cy, by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2FBytesValue
