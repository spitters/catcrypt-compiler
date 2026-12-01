/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The one-limb `addmul_1` without the `ADC` rewrite on the address machine

The decoded program `MpnAddmulU1FShipped.amU1FDec` has run 1's prologue and epilogue and a trip
that differs from run 1's (`MpnAddmulU1BytesValue`) in the carry-outs of its two chains: each
is `adcx` of two zero words (`mA1F`, `mB1F`) in place of `adc`. The two segments give the same
words (`mA1F_run`, `mB1F_run`, through `adcx_zero`), so the trip, the loop and the run are
run 1's proofs over the new program, with run 1's invariant, prologue and epilogue.

## Main results

* `mA1F_run`, `mB1F_run`: the two chains.
* `am1F_trip`, `am1F_loop`: one trip is `am1Trip`; the loop is `am1Fold`.
* `am1F_halts`: the program halts with `am1Fold` of the entry words in `rp` and its carry limb in
  `%rax`, `%rsp` and the callee-saved registers restored.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1Shipped (amU1Pre amU1Post)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue
  (am1Trip mI1 mL1 mP1 mT1 mI1_run mL1_run mP1_run mT1_run AM1Sep AM1Mem SavedOK upd1 Keeps
   Keeps.refl Keeps.trans Keeps.slot Keeps.out AM1Mem.out AM1Mem.scratch am1TripRegs am1Step
   am1Fold am1Fold_succ savedOf_ok pre_run at'_at' amU1Post_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
  (waddcarry_val mul_val mulHiW_le cw_le add_cw_toNat x86_ADCX_eq)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_add eA_add_imm eA_sub_imm eA_imul eA_mulx
   eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf rd_at_same)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubBytesValue (savedOf)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (mulHiW)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

/-! ## 1. The chains -/

/-- `adcx` of two zero words at carry-in `b` is the carry word `cw b`. -/
theorem adcx_zero (b : Bool) : (x86_ADCX (0#64) (0#64) b).2 = cw b := by
  cases b <;> rfl

/-- Chain A: `%r13 := lo + %rax` (seed `CF = 0`), the carry bit by `adcx` of two zero words, into
    `%r9 := hi + kA`. -/
def mA1F : List (JInstr 64) :=
  [ .mov "%r11" (.imm 0), .mov "%r13" (.reg "%r12"), .bt "%r11" (.imm 0), .adcx "%r13" (.reg "%rax")
  , .mov "%r11" (.imm 0), .mov "%r12" (.reg "%r11"), .adcx "%r12" (.reg "%r11")
  , .mov "%rcx" (.reg "%r9"), .add "%rcx" (.reg "%r12"), .mov "%r9" (.reg "%rcx") ]

/-- Chain B: `%r11 := r + %r13` (seed `CF = 0`), the carry bit by `adcx` of two zero words, into
    `%r9 := %r9 + kB`. -/
def mB1F : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r11" (.reg "%r10"), .bt "%rcx" (.imm 0), .adcx "%r11" (.reg "%r13")
  , .mov "%rcx" (.imm 0), .mov "%r10" (.reg "%rcx"), .adcx "%r10" (.reg "%rcx")
  , .mov "%rcx" (.reg "%r9"), .add "%rcx" (.reg "%r10"), .mov "%r9" (.reg "%rcx") ]

theorem amU1FBody_eq : amU1FBody = mI1 ++ mL1 ++ mP1 ++ mA1F ++ mB1F ++ mT1 := rfl

theorem mA1F_run (sa : AState) :
    (runBlockA sa mA1F).regs "%r13" = (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).2
    ∧ (runBlockA sa mA1F).regs "%r9" = sa.regs "%r9"
        + cw (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).1
    ∧ (∀ r, r ≠ "%r11" → r ≠ "%r13" → r ≠ "%r12" → r ≠ "%rcx" → r ≠ "%r9" →
        (runBlockA sa mA1F).regs r = sa.regs r)
    ∧ (runBlockA sa mA1F).mem = sa.mem := by
  simp only [mA1F, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_add, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem mB1F_run (sa : AState) :
    (runBlockA sa mB1F).regs "%r11" = (waddcarry (sa.regs "%r10") (sa.regs "%r13") false).2
    ∧ (runBlockA sa mB1F).regs "%r9" = sa.regs "%r9"
        + cw (waddcarry (sa.regs "%r10") (sa.regs "%r13") false).1
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r11" → r ≠ "%r10" → r ≠ "%r9" →
        (runBlockA sa mB1F).regs r = sa.regs r)
    ∧ (runBlockA sa mB1F).mem = sa.mem := by
  simp only [mB1F, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_add, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]

/-! ## 2. One trip -/

/-- **One trip is `am1Trip` on the limb**, with the multiplier `V` in `%rdi` and the carry limb
    `C` in `%rax`. -/
theorem am1F_trip {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AM1Sep SP RP UP n) (hsv : SavedOK saved) (t : Nat)
    (ht : t < n) (sa : AState) (hrsp : sa.regs "%rsp" = SP)
    (hrbp : sa.regs "%rbp" = BitVec.ofNat 64 t) (hrdi : sa.regs "%rdi" = V)
    (hrax : sa.regs "%rax" = C) (hM : AM1Mem SP RP UP n R U saved sa.mem) :
    AM1Mem SP RP UP n (upd1 R t (am1Trip (U t) (R t) V C).1) U saved (runBlockA sa amU1FBody).mem
    ∧ (runBlockA sa amU1FBody).regs "%rax" = (am1Trip (U t) (R t) V C).2
    ∧ (runBlockA sa amU1FBody).regs "%rbp" = BitVec.ofNat 64 (t + 1)
    ∧ (runBlockA sa amU1FBody).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ∉ am1TripRegs → (runBlockA sa amU1FBody).regs r = sa.regs r)
    ∧ (runBlockA sa amU1FBody).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa amU1FBody).mem := by
  rw [amU1FBody_eq]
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
  -- chain A
  obtain ⟨a13, a9, fA, mA⟩ := mA1F_run s3
  generalize hs4 : runBlockA s3 mA1F = s4 at a13 a9 fA mA
  rw [p12, e3ax] at a13 a9
  rw [p9] at a9
  -- chain B
  obtain ⟨b11, b9, fB, mB⟩ := mB1F_run s4
  generalize hs5 : runBlockA s4 mB1F = s5 at b11 b9 fB mB
  have e4r10 : s4.regs "%r10" = R t := by
    rw [fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), l10]
  rw [e4r10, a13] at b11 b9
  rw [a9] at b9
  -- registers into the tail
  have f5 : ∀ r, r ∉ am1TripRegs → s5.regs r = sa.regs r := by
    intro r hr
    simp only [am1TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, -, -, -⟩ := hr
    rw [fB r q9 q4 q3 q2, fA r q4 q6 q5 q9 q2, fP r q4 q5 q8 q2 q9 q10, fL r q7 q2 q3,
      fI r q1 q2]
  have e5sp : s5.regs "%rsp" = SP := (f5 _ (by decide)).trans hrsp
  have e5si : s5.regs "%rsi" = BitVec.ofNat 64 t := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide), i6]
  have e5bp : s5.regs "%rbp" = BitVec.ofNat 64 t := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide), fI _ (by decide) (by decide), hrbp]
  have e5r8 : s5.regs "%r8" = sa.regs "%r8" := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide), fI _ (by decide) (by decide)]
  have m5 : s5.mem = write64 sa.mem (at' SP (-128)) (s2.regs "%rcx") := by
    rw [mB, mA, mP, mL, mI]
  have M5 := hM.scratch hS hsv (s2.regs "%rcx")
  rw [← m5] at M5
  -- tail
  obtain ⟨tm, tax, tbp, t8, fT, tz⟩ := mT1_run s5 RP (by rw [e5sp]; exact M5.rp)
  generalize hs6 : runBlockA s5 mT1 = s6 at tm tax tbp t8 fT tz
  rw [e5si] at tm
  have hq : am1Trip (U t) (R t) V C = (s5.regs "%r11", s5.regs "%r9") := by
    rw [b11, b9]; rfl
  rw [hq]
  have e1 : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by simp [BitVec.ofNat_add]
  refine ⟨?_, by rw [tax], by rw [tbp, e5bp, e1], by rw [t8, e5r8], ?_, by rw [tz, e5r8], ?_⟩
  · rw [tm]
    exact M5.out hS hsv ht _
  · intro r hr
    have hr' := hr
    simp only [am1TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨-, -, -, -, -, -, q7, -, -, -, q11, q12, q13⟩ := hr'
    rw [fT r q7 q11 q12 q13]
    exact f5 r hr
  · rw [tm, m5]
    exact Keeps.out _ ht _ (Keeps.slot hS (-128) (by decide) _ (Keeps.refl _))


/-! ## 3. The loop -/

theorem amU1FDec_body : amU1FDec = (amU1Pre.map RInstr.op ++ [RInstr.jcc 4 70])
      ++ amU1FBody.map RInstr.op ++ ([RInstr.jcc 5 22] ++ amU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amU1FDec, List.append_assoc]

theorem amU1FDec_pre : amU1FDec = ([] : List RInstr) ++ amU1Pre.map RInstr.op
      ++ ([RInstr.jcc 4 70] ++ amU1FBody.map RInstr.op ++ [RInstr.jcc 5 22]
        ++ amU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amU1FDec, List.append_assoc, List.nil_append]

theorem amU1FDec_post : amU1FDec = (amU1Pre.map RInstr.op ++ [RInstr.jcc 4 70]
      ++ amU1FBody.map RInstr.op ++ [RInstr.jcc 5 22]) ++ amU1Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [amU1FDec, List.append_assoc]

theorem reachF_body (s : AState) : Reaches aMachine amU1FDec 22 s 69 (runBlockA s amU1FBody) := by
  have h := reaches_ops aMachine (amU1Pre.map RInstr.op ++ [RInstr.jcc 4 70]) amU1FBody
    ([RInstr.jcc 5 22] ++ amU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← amU1FDec_body] at h
  exact h

theorem reachF_pre (s : AState) : Reaches aMachine amU1FDec 0 s 21 (runBlockA s amU1Pre) := by
  have h := reaches_ops aMachine [] amU1Pre
    ([RInstr.jcc 4 70] ++ amU1FBody.map RInstr.op ++ [RInstr.jcc 5 22]
      ++ amU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← amU1FDec_pre] at h
  exact h

theorem reachF_post (s : AState) : Reaches aMachine amU1FDec 70 s 77 (runBlockA s amU1Post) := by
  have h := reaches_ops aMachine (amU1Pre.map RInstr.op ++ [RInstr.jcc 4 70]
      ++ amU1FBody.map RInstr.op ++ [RInstr.jcc 5 22]) amU1Post [RInstr.ret] s
  rw [aMachine_runBlock, ← amU1FDec_post] at h
  exact h

theorem amU1FDec_21 : amU1FDec[21]? = some (.jcc 4 70) := rfl
theorem amU1FDec_69 : amU1FDec[69]? = some (.jcc 5 22) := rfl
theorem amU1FDec_77 : amU1FDec[77]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips.** From index `22` with the count `k > 0` in
    `%r8`, the index `0` in `%rbp`, the multiplier in `%rdi` and the carry limb `0` in `%rax`,
    the machine reaches index `70` with `am1Fold` of the entry accumulator in the words of `rp`
    and its carry limb in `%rax`. -/
theorem am1F_loop {SP RP UP V : BitVec 64} {k : Nat} {R0 U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AM1Sep SP RP UP k) (hsv : SavedOK saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = V)
    (hr8 : s0.regs "%r8" = BitVec.ofNat 64 k) (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 0)
    (hrax : s0.regs "%rax" = BitVec.ofNat 64 0)
    (hM : AM1Mem SP RP UP k R0 U saved s0.mem) :
    ∃ s', Reaches aMachine amU1FDec 22 s0 70 s'
      ∧ (∀ r, r ∉ am1TripRegs → s'.regs r = s0.regs r)
      ∧ s'.regs "%rax" = (am1Fold U V k (R0, 0#64)).2
      ∧ AM1Mem SP RP UP k (am1Fold U V k (R0, 0#64)).1 U saved s'.mem
      ∧ Keeps SP RP k s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ am1TripRegs → s.regs r = s0.regs r) ∧ s.regs "%r8" = BitVec.ofNat 64 (k - t)
      ∧ s.regs "%rbp" = BitVec.ofNat 64 t
      ∧ s.regs "%rax" = (am1Fold U V t (R0, 0#64)).2
      ∧ AM1Mem SP RP UP k (am1Fold U V t (R0, 0#64)).1 U saved s.mem
      ∧ Keeps SP RP k s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine amU1FDec 22 s 69 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, h8, hbp, hax, hm, hkp⟩
    obtain ⟨M', eax, ebp, e8, f', z', kp'⟩ := am1F_trip hS hsv t ht s
      ((hf _ (by simp [am1TripRegs])).trans hrsp) hbp ((hf _ (by simp [am1TripRegs])).trans hrdi)
      hax hm
    have h8' : s.regs "%r8" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [h8]; congr 1; omega
    refine ⟨runBlockA s amU1FBody, reachF_body s, ?_, ?_, ?_, ebp, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s amU1FBody).view.flagB (·.zf) = _
      rw [z', h8', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [e8, h8', cnt_dec]; congr 1
    · rw [eax, am1Fold_succ]; rfl
    · rw [am1Fold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, by simpa using hr8, hrbp, by simpa [am1Fold] using hrax,
      by simpa [am1Fold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, -, hax, hm, hkp⟩ :=
    reaches_doWhile aMachine amU1FDec 22 69 amU1FDec_69 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hax, hm, hkp⟩

/-! ## 4. The run of the program -/

/-- **`mpn_addmul_1_u1_loop_owned` without the `ADC` rewrite halts with the model fold in `rp` and its carry limb in
    `%rax`.** From an entry state with `rp`, `up`, the limb count `k` and `v` in `%rdi`, `%rsi`,
    `%rdx`, `%rcx` and the `k` words separated (`AM1Sep`, frame base `%rsp - 80`), the machine
    runs the decoded program to its `ret` with the `k` words of `rp` holding `am1Fold` of the
    entry words from carry `0`, `%rax` its carry limb, `%rsp` and the callee-saved registers as
    at the entry, and the memory outside the frame bytes and the `k` words of `rp` as at the
    entry. -/
theorem am1F_halts (s0 : AState) (k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AM1Sep (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") k) :
    ∃ s', Halts aMachine amU1FDec 0 s0 s'
      ∧ (∀ i, i < k → wordsOf s'.mem (s0.regs "%rdi") i
          = (am1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 i)
      ∧ s'.regs "%rax" = (am1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") k s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p8, pdi, pbp, pax, pM, pz, pk⟩ := pre_run s0 k k hrdx hS
  generalize hs1 : runBlockA s0 amU1Pre = s1 at p1 p8 pdi pbp pax pM pz pk
  have hr1 : Reaches aMachine amU1FDec 0 s0 21 s1 := hs1 ▸ reachF_pre s0
  obtain ⟨s2, hr2, e2, e2ax, M2, K2⟩ : ∃ s2, Reaches aMachine amU1FDec 0 s0 70 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-80)
      ∧ s2.regs "%rax" = (am1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ AM1Mem (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi")
          k (am1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 (wordsOf s0.mem (s0.regs "%rsi"))
          (savedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") k s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [am1Fold] using pax,
        by simpa [am1Fold] using pM, pk⟩
      rw [step_je aMachine amU1FDec 21 70 s1 amU1FDec_21]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine amU1FDec 21 s1 = some (.go 22 s1) := by
        rw [step_je aMachine amU1FDec 21 70 s1 amU1FDec_21]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, e2ax, M2, K2⟩ := am1F_loop hS (savedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 pdi p8 pbp pax pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-80) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, e2ax, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := MpnAddU2BytesValue.post_run s0 s2 _ e2 M2.saved
  rw [← amU1Post_eq] at q1 q2 q3 q4
  refine ⟨runBlockA s2 amU1Post, halts_of_reaches (hr2.trans (reachF_post s2)) amU1FDec_77, ?_,
    by rw [q3, e2ax], by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FBytesValue
