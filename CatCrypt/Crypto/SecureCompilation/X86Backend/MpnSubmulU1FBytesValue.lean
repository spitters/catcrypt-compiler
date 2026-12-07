/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1BytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The one-limb `submul_1` without the `ADC` rewrite on the address machine

The decoded program `MpnSubmulU1FShipped.smU1FDec` has run 1's prologue and epilogue and a trip that
differs from run 1's (`MpnSubmulU1BytesValue`) only where `adcOfFused` had rewritten a fused carry-in: there the
trip has `adcx` in place of `adc` (`sA1F`, `sB1F`, `sW1F`). `adcx` and `adc` give the same
word and carry flag (`x86_ADCX_eq`, `adcx_zero`), so the segments meet run 1's statements, and the
trip, the loop and the run are run 1's proofs over the new program, with run 1's invariant,
prologue and epilogue.

## Main results

* `sA1F_run`, `sB1F_run`, `sW1F_run`: the segments with `adcx`.
* `sm1F_trip`, `sm1F_loop`, `sm1F_halts`: the trip, the loop and the run of the program.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx eA_adc flA_adc_cf adc_zero)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
  (waddcarry_val mul_val mulHiW_le cw_le add_cw_toNat x86_ADCX_eq adc_word adc_cf
   bignumVal_range_succ bignumVal_congr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2BytesValue (one_sub_cw_toNat)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue
  (mI1 mL1 mP1 mI1_run mL1_run mP1_run am1Offs InFrB InOutB AM1Sep AM1Mem SavedOK savedOK_mem
   upd1 AM1Mem.out AM1Mem.scratch AM1Mem.congr Keeps Keeps.refl Keeps.trans Keeps.out
   am1TripRegs savedOf_ok at'_at')
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_xor eA_add eA_add_imm eA_sub eA_sub_imm
   eA_imul eA_mulx eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf
   rd_at_same xor_allOnes)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubBytesValue (savedOf)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (mulHiW)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1Shipped (smU1Pre smU1Post)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1BytesValue

/-! ## 1. The segments with `adcx` -/

/-- `adcx` of two zero words at carry-in `b` is the carry word `cw b`. -/
theorem adcx_zero (b : Bool) : (x86_ADCX (0#64) (0#64) b).2 = cw b := by
  cases b <;> rfl

def sA1F : List (JInstr 64) :=
  [ .mov "%r11" (.imm 0), .mov "%r13" (.reg "%r12"), .bt "%r11" (.imm 0), .adcx "%r13" (.reg "%rax")
  , .mov "%r11" (.imm 0), .mov "%r12" (.reg "%r11"), .adcx "%r12" (.reg "%r11")
  , .mov "%rcx" (.reg "%r9"), .add "%rcx" (.reg "%r12"), .mov "%r15" (.reg "%rcx")
  , .storeMem "%rsp" 0 (.reg "%r15") ]

def sB1F : List (JInstr 64) :=
  [ .mov "%r11" (.imm 1), .mov "%r12" (.imm 18446744073709551615), .mov "%r13" (.imm 0)
  , .mov "%r9" (.reg "%r11"), .bt "%r13" (.imm 0), .adcx "%r9" (.reg "%r12")
  , .mov "%r11" (.reg "%r10"), .adcx "%r11" (.reg "%rcx") ]

def sW1F : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r9" (.reg "%rcx"), .adcx "%r9" (.reg "%rcx")
  , .mov "%rcx" (.imm 1), .mov "%r10" (.reg "%rcx"), .sub "%r10" (.reg "%r9")
  , .mov "%rcx" (.reg "%r10"), .loadMem "%r9" "%rsp" 0, .add "%r9" (.reg "%rcx")
  , .mov "%rcx" (.reg "%r9") ]

theorem smU1BodyF_eq : smU1FBody = mI1 ++ mL1 ++ mP1 ++ sA1F ++ sN1 ++ sB1F ++ sW1F ++ sT1 := rfl

theorem sA1F_run (sa : AState) :
    (runBlockA sa sA1F).regs "%r13" = (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).2
    ∧ (runBlockA sa sA1F).regs "%r15" = sa.regs "%r9"
        + cw (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).1
    ∧ (∀ r, r ≠ "%r11" → r ≠ "%r13" → r ≠ "%r12" → r ≠ "%rcx" → r ≠ "%r15" →
        (runBlockA sa sA1F).regs r = sa.regs r)
    ∧ (runBlockA sa sA1F).mem = write64 sa.mem (at' (sa.regs "%rsp") 0)
        (sa.regs "%r9" + cw (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).1) := by
  simp only [sA1F, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_add, eA_storeMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl

theorem sB1F_run (sa : AState) :
    (runBlockA sa sB1F).regs "%r11" = (waddcarry (sa.regs "%r10") (sa.regs "%rcx") true).2
    ∧ cfOf (runBlockA sa sB1F) = (waddcarry (sa.regs "%r10") (sa.regs "%rcx") true).1
    ∧ (∀ r, r ≠ "%r11" → r ≠ "%r12" → r ≠ "%r13" → r ≠ "%r9" →
        (runBlockA sa sB1F).regs r = sa.regs r)
    ∧ (runBlockA sa sB1F).mem = sa.mem := by
  simp only [sB1F, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]

theorem sW1F_run (sa : AState) (H : BitVec 64)
    (h0 : read64 sa.mem (at' (sa.regs "%rsp") 0) = H) :
    (runBlockA sa sW1F).regs "%rcx" = H + (BitVec.ofNat 64 1 - cw (cfOf sa))
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r9" → r ≠ "%r10" → (runBlockA sa sW1F).regs r = sa.regs r)
    ∧ (runBlockA sa sW1F).mem = sa.mem := by
  simp only [sW1F, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_adcx, eA_sub, eA_add,
    eA_loadMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero, h0]
    rfl
  · intro r h1 h2 h3
    simp [h1, h2, h3]


/-! ## 2. One trip -/

/-- **One trip is `sm1Trip` on the limb**, with the multiplier `V` in `%rdi` and the borrow
    limb `C` in `%rax`. -/
theorem sm1F_trip {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : SM1Sep SP RP UP n) (hsv : SavedOK saved) (t : Nat)
    (ht : t < n) (sa : AState) (hrsp : sa.regs "%rsp" = SP)
    (hrbp : sa.regs "%rbp" = BitVec.ofNat 64 t) (hrdi : sa.regs "%rdi" = V)
    (hrax : sa.regs "%rax" = C) (hM : AM1Mem SP RP UP n R U saved sa.mem) :
    AM1Mem SP RP UP n (upd1 R t (sm1Trip (U t) (R t) V C).1) U saved (runBlockA sa smU1FBody).mem
    ∧ (runBlockA sa smU1FBody).regs "%rax" = (sm1Trip (U t) (R t) V C).2
    ∧ (runBlockA sa smU1FBody).regs "%rbp" = BitVec.ofNat 64 (t + 1)
    ∧ (runBlockA sa smU1FBody).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ∉ am1TripRegs → (runBlockA sa smU1FBody).regs r = sa.regs r)
    ∧ (runBlockA sa smU1FBody).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa smU1FBody).mem := by
  rw [smU1BodyF_eq]
  simp only [runBlockA_append]
  -- index
  obtain ⟨i6, fI, mI⟩ := mI1_run sa t hrbp
  generalize hs1 : runBlockA sa mI1 = s1 at i6 fI mI
  have e1sp : s1.regs "%rsp" = SP := (fI _ (by decide) (by decide)).trans hrsp
  -- loads
  obtain ⟨l9, l10, fL, mL⟩ := mL1_run s1 UP RP (by rw [e1sp, mI]; exact hM.up)
    (by rw [e1sp, mI]; exact hM.rp)
  generalize hs2 : runBlockA s1 mL1 = s2 at l9 l10 fL mL
  rw [i6, mI, hM.upw t ht] at l9
  rw [i6, mI, hM.rpw t ht] at l10
  have e2sp : s2.regs "%rsp" = SP := (fL _ (by decide) (by decide) (by decide)).trans e1sp
  have e2di : s2.regs "%rdi" = V :=
    (fL _ (by decide) (by decide) (by decide)).trans ((fI _ (by decide) (by decide)).trans hrdi)
  have e2ax : s2.regs "%rax" = C :=
    (fL _ (by decide) (by decide) (by decide)).trans ((fI _ (by decide) (by decide)).trans hrax)
  -- product
  obtain ⟨p12, p9, fP, mP⟩ := mP1_run s2
  generalize hs3 : runBlockA s2 mP1 = s3 at p12 p9 fP mP
  rw [l9, e2di] at p12 p9
  rw [e2sp] at mP
  have e3ax : s3.regs "%rax" = C :=
    (fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e2ax
  have e3sp : s3.regs "%rsp" = SP :=
    (fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e2sp
  -- chain A
  obtain ⟨a13, a15, fA, mA⟩ := sA1F_run s3
  generalize hs4 : runBlockA s3 sA1F = s4 at a13 a15 fA mA
  rw [p12, e3ax] at a13 a15 mA
  rw [p9] at a15 mA
  rw [e3sp] at mA
  -- complement
  obtain ⟨n_cx, fN, mN⟩ := sN1_run s4
  generalize hs5 : runBlockA s4 sN1 = s5 at n_cx fN mN
  rw [a13] at n_cx
  -- chain B
  obtain ⟨b11, bCf, fB, mB⟩ := sB1F_run s5
  generalize hs6 : runBlockA s5 sB1F = s6 at b11 bCf fB mB
  have e5r10 : s5.regs "%r10" = R t := by
    rw [fN _ (by decide) (by decide), fA _ (by decide) (by decide) (by decide) (by decide)
      (by decide), fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      l10]
  rw [e5r10, n_cx] at b11 bCf
  -- borrow limb
  have e6sp : s6.regs "%rsp" = SP := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide), fN _ (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide), e3sp]
  have m6 : s6.mem = s4.mem := by rw [mB, mN]
  obtain ⟨w_cx, fW, mW⟩ := sW1F_run s6 (mulHiW (U t) V + cw (waddcarry (U t * V) C false).1)
    (by rw [e6sp, m6, mA, rd_at_same])
  generalize hs7 : runBlockA s6 sW1F = s7 at w_cx fW mW
  rw [bCf] at w_cx
  -- registers into the tail
  have f7 : ∀ r, r ∉ am1TripRegs → s7.regs r = sa.regs r := by
    intro r hr
    simp only [am1TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, -, -, -⟩ := hr
    rw [fW r q9 q2 q3, fB r q4 q5 q6 q2, fN r q9 q4, fA r q4 q6 q5 q9 q8,
      fP r q4 q5 q8 q2 q9 q10, fL r q7 q2 q3, fI r q1 q2]
  have e7sp : s7.regs "%rsp" = SP := (f7 _ (by decide)).trans hrsp
  have e7si : s7.regs "%rsi" = BitVec.ofNat 64 t := by
    rw [fW _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide) (by decide), fN _ (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide), i6]
  have e7bp : s7.regs "%rbp" = BitVec.ofNat 64 t := by
    rw [fW _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide) (by decide), fN _ (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide), fI _ (by decide) (by decide), hrbp]
  have e7r8 : s7.regs "%r8" = sa.regs "%r8" := by
    rw [fW _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide) (by decide), fN _ (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide), fI _ (by decide) (by decide)]
  have e7r11 : s7.regs "%r11" = s6.regs "%r11" := fW _ (by decide) (by decide) (by decide)
  have m7 : s7.mem = write64 (write64 sa.mem (at' SP (-128)) (s2.regs "%rcx")) (at' SP 0)
      (mulHiW (U t) V + cw (waddcarry (U t * V) C false).1) := by
    rw [mW, m6, mA, mP, mL, mI]
  have M7 := spill0 hS hsv (hM.scratch hS.toAM1 hsv (s2.regs "%rcx"))
    (mulHiW (U t) V + cw (waddcarry (U t * V) C false).1)
  rw [← m7] at M7
  -- tail
  obtain ⟨tm, tax, tbp, t8, fT, tz⟩ := sT1_run s7 RP (by rw [e7sp]; exact M7.rp)
  generalize hs8 : runBlockA s7 sT1 = s8 at tm tax tbp t8 fT tz
  rw [e7si] at tm
  have hq : sm1Trip (U t) (R t) V C = (s7.regs "%r11", s7.regs "%rcx") := by
    rw [e7r11, b11, w_cx]; rfl
  rw [hq]
  have e1 : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by simp [BitVec.ofNat_add]
  refine ⟨?_, by rw [tax], by rw [tbp, e7bp, e1], by rw [t8, e7r8], ?_, by rw [tz, e7r8], ?_⟩
  · rw [tm]
    exact M7.out hS.toAM1 hsv ht _
  · intro r hr
    have hr' := hr
    simp only [am1TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨-, -, -, -, -, -, q7, -, -, -, q11, q12, q13⟩ := hr'
    rw [fT r q7 q11 q12 q13]
    exact f7 r hr
  · rw [tm, m7]
    exact Keeps.out _ ht _ (Keeps.slot hS 0 (by decide) _
      (Keeps.slot hS (-128) (by decide) _ (Keeps.refl _)))


/-! ## 3. The loop -/

theorem smU1FDec_body : smU1FDec = (smU1Pre.map RInstr.op ++ [RInstr.jcc 4 83])
      ++ smU1FBody.map RInstr.op ++ ([RInstr.jcc 5 22] ++ smU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [smU1FDec, List.append_assoc]

theorem smU1FDec_pre : smU1FDec = ([] : List RInstr) ++ smU1Pre.map RInstr.op
      ++ ([RInstr.jcc 4 83] ++ smU1FBody.map RInstr.op ++ [RInstr.jcc 5 22]
        ++ smU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [smU1FDec, List.append_assoc, List.nil_append]

theorem smU1FDec_post : smU1FDec = (smU1Pre.map RInstr.op ++ [RInstr.jcc 4 83]
      ++ smU1FBody.map RInstr.op ++ [RInstr.jcc 5 22]) ++ smU1Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [smU1FDec, List.append_assoc]

theorem reachF_body (s : AState) : Reaches aMachine smU1FDec 22 s 82 (runBlockA s smU1FBody) := by
  have h := reaches_ops aMachine (smU1Pre.map RInstr.op ++ [RInstr.jcc 4 83]) smU1FBody
    ([RInstr.jcc 5 22] ++ smU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← smU1FDec_body] at h
  exact h

theorem reachF_pre (s : AState) : Reaches aMachine smU1FDec 0 s 21 (runBlockA s smU1Pre) := by
  have h := reaches_ops aMachine [] smU1Pre
    ([RInstr.jcc 4 83] ++ smU1FBody.map RInstr.op ++ [RInstr.jcc 5 22]
      ++ smU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← smU1FDec_pre] at h
  exact h

theorem reachF_post (s : AState) : Reaches aMachine smU1FDec 83 s 90 (runBlockA s smU1Post) := by
  have h := reaches_ops aMachine (smU1Pre.map RInstr.op ++ [RInstr.jcc 4 83]
      ++ smU1FBody.map RInstr.op ++ [RInstr.jcc 5 22]) smU1Post [RInstr.ret] s
  rw [aMachine_runBlock, ← smU1FDec_post] at h
  exact h

theorem smU1FDec_21 : smU1FDec[21]? = some (.jcc 4 83) := rfl
theorem smU1FDec_82 : smU1FDec[82]? = some (.jcc 5 22) := rfl
theorem smU1FDec_90 : smU1FDec[90]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips**, as `MpnAddmulU1BytesValue.am1_loop`. -/
theorem sm1F_loop {SP RP UP V : BitVec 64} {k : Nat} {R0 U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : SM1Sep SP RP UP k) (hsv : SavedOK saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = V)
    (hr8 : s0.regs "%r8" = BitVec.ofNat 64 k) (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 0)
    (hrax : s0.regs "%rax" = BitVec.ofNat 64 0)
    (hM : AM1Mem SP RP UP k R0 U saved s0.mem) :
    ∃ s', Reaches aMachine smU1FDec 22 s0 83 s'
      ∧ (∀ r, r ∉ am1TripRegs → s'.regs r = s0.regs r)
      ∧ s'.regs "%rax" = (sm1Fold U V k (R0, 0#64)).2
      ∧ AM1Mem SP RP UP k (sm1Fold U V k (R0, 0#64)).1 U saved s'.mem
      ∧ Keeps SP RP k s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ am1TripRegs → s.regs r = s0.regs r) ∧ s.regs "%r8" = BitVec.ofNat 64 (k - t)
      ∧ s.regs "%rbp" = BitVec.ofNat 64 t
      ∧ s.regs "%rax" = (sm1Fold U V t (R0, 0#64)).2
      ∧ AM1Mem SP RP UP k (sm1Fold U V t (R0, 0#64)).1 U saved s.mem
      ∧ Keeps SP RP k s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine smU1FDec 22 s 82 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, h8, hbp, hax, hm, hkp⟩
    obtain ⟨M', eax, ebp, e8, f', z', kp'⟩ := sm1F_trip hS hsv t ht s
      ((hf _ (by simp [am1TripRegs])).trans hrsp) hbp ((hf _ (by simp [am1TripRegs])).trans hrdi)
      hax hm
    have h8' : s.regs "%r8" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [h8]; congr 1; omega
    refine ⟨runBlockA s smU1FBody, reachF_body s, ?_, ?_, ?_, ebp, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s smU1FBody).view.flagB (·.zf) = _
      rw [z', h8', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [e8, h8', cnt_dec]; congr 1
    · rw [eax, sm1Fold_succ]; rfl
    · rw [sm1Fold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, by simpa using hr8, hrbp, by simpa [sm1Fold] using hrax,
      by simpa [sm1Fold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, -, hax, hm, hkp⟩ :=
    reaches_doWhile aMachine smU1FDec 22 82 smU1FDec_82 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hax, hm, hkp⟩

/-! ## 4. The run of the program -/

/-- **`mpn_submul_1_u1_loop_owned` halts with the model fold in `rp` and its borrow limb in
    `%rax`.** From an entry state with `rp`, `up`, the limb count `k` and `v` in `%rdi`, `%rsi`,
    `%rdx`, `%rcx` and the `k` words separated (`SM1Sep`, frame base `%rsp - 80`), the machine
    runs the decoded program to its `ret` with the `k` words of `rp` holding `sm1Fold` of the
    entry words from borrow `0`, `%rax` its borrow limb, `%rsp` and the callee-saved registers as
    at the entry, and the memory outside the frame bytes and the `k` words of `rp` as at the
    entry. -/
theorem sm1F_halts (s0 : AState) (k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : SM1Sep (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") k) :
    ∃ s', Halts aMachine smU1FDec 0 s0 s'
      ∧ (∀ i, i < k → wordsOf s'.mem (s0.regs "%rdi") i
          = (sm1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 i)
      ∧ s'.regs "%rax" = (sm1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") k s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p8, pdi, pbp, pax, pM, pz, pk⟩ := MpnAddmulU1BytesValue.pre_run s0 k k hrdx hS.toAM1
  rw [← smU1Pre_eq] at p1 p8 pdi pbp pax pM pz pk
  generalize hs1 : runBlockA s0 smU1Pre = s1 at p1 p8 pdi pbp pax pM pz pk
  have hr1 : Reaches aMachine smU1FDec 0 s0 21 s1 := hs1 ▸ reachF_pre s0
  obtain ⟨s2, hr2, e2, e2ax, M2, K2⟩ : ∃ s2, Reaches aMachine smU1FDec 0 s0 83 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-80)
      ∧ s2.regs "%rax" = (sm1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ AM1Mem (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi")
          k (sm1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 (wordsOf s0.mem (s0.regs "%rsi"))
          (savedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") k s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [sm1Fold] using pax,
        by simpa [sm1Fold] using pM, pk⟩
      rw [step_je aMachine smU1FDec 21 83 s1 smU1FDec_21]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine smU1FDec 21 s1 = some (.go 22 s1) := by
        rw [step_je aMachine smU1FDec 21 83 s1 smU1FDec_21]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, e2ax, M2, K2⟩ := sm1F_loop hS (savedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 pdi p8 pbp pax pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-80) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, e2ax, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := MpnAddU2BytesValue.post_run s0 s2 _ e2 M2.saved
  rw [← smU1Post_eq] at q1 q2 q3 q4
  refine ⟨runBlockA s2 smU1Post, halts_of_reaches (hr2.trans (reachF_post s2)) smU1FDec_90, ?_,
    by rw [q3, e2ax], by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1FBytesValue
