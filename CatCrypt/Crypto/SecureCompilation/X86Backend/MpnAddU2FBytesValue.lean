/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FBytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb `add_n` without the `ADC` rewrite on the address machine

The decoded program `MpnAddU2FShipped.addU2FDec` has run 1's prologue and epilogue and a trip that
differs from run 1's (`MpnAddU2BytesValue`) only where `adcOfFused` had rewritten a fused carry-in: there the
trip has `adcx` in place of `adc` (`uZF`). `adcx` and `adc` give the same
word and carry flag (`x86_ADCX_eq`, `adcx_zero`), so the segments meet run 1's statements, and the
trip, the loop and the run are run 1's proofs over the new program, with run 1's invariant,
prologue and epilogue.

## Main results

* `uZF_run`: the segments with `adcx`.
* `u2F_trip`, `u2F_loop`, `u2F_halts`: the trip, the loop and the run of the program.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_add eA_add_imm eA_sub_imm eA_imul
   eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf rd_at_ne
   rd_at_same)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr memGetDyn_arr cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect (memGetDyn memSetDyn memGetDyn_memSetDyn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubFrontDenote
  (addLimbW addStep addFold addFold_succ)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubBytesValue (InFrB InOutB Keeps)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubBytesValue (savedOf ArrOK at'_at')
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2Shipped (addU2Pre addU2Post)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FBytesValue (uAF uAF_run)

/-! ## 1. The segments with `adcx` -/

/-- `adcx` of two zero words at carry-in `b` is the carry word `cw b`. -/
theorem adcx_zero (b : Bool) : (x86_ADCX (0#64) (0#64) b).2 = cw b := by
  cases b <;> rfl

def uZF : List (JInstr 64) :=
  [ .mov "%r10" (.imm 0), .mov "%r11" (.reg "%r10"), .adcx "%r11" (.reg "%r10") ]

theorem addU2BodyF_eq :
    addU2FBody = uI ++ uL ++ uS ++ uAF "%rdx" "%r9" "%r10" ++ uAF "%rcx" "%r11" "%r12" ++ uZF ++ uT :=
  rfl

theorem uZF_run (sa : AState) :
    (runBlockA sa uZF).regs "%r11" = cw (cfOf sa)
    ∧ (∀ r, r ≠ "%r10" → r ≠ "%r11" → (runBlockA sa uZF).regs r = sa.regs r)
    ∧ (runBlockA sa uZF).mem = sa.mem := by
  simp only [uZF, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_adcx, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    rfl
  · intro r h1 h2
    simp [h1, h2]


/-! ## 2. One trip -/

/-- **One trip is two add steps.** From a state at the head of trip `t` with `2t + 2 ≤ n`,
    the accumulator `acc` in the words of `rp` and the carry `c ≤ 1` in `%rax`, `runBlockA` of
    the trip leaves the first component of the add steps at limbs `2t` and `2t + 1` in the
    words of `rp` and the second in `%rax`, moves the invariant to limb `2t + 2`, steps the
    trip index and the count, writes no register outside `u2TripRegs`, and sets the zero flag
    exactly when the decremented count is zero. -/
theorem u2F_trip {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : U2Sep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ u2Offs) (t : Nat) (ht : 2 * t + 2 ≤ n)
    (acc : Fin n → BitVec 64) (c : BitVec 64) (hc : c.toNat ≤ 1) (sa : AState)
    (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = BitVec.ofNat 64 t)
    (hrax : sa.regs "%rax" = c)
    (hM : U2Mem SP RP AP BP n (2 * t) A B (memGetDyn acc) saved sa.mem) :
    U2Mem SP RP AP BP n (2 * t + 2) A B
        (memGetDyn (addStep (arr n A) (arr n B)
          (addStep (arr n A) (arr n B) (acc, c) (2 * t)) (2 * t + 1)).1) saved
        (runBlockA sa addU2FBody).mem
    ∧ (runBlockA sa addU2FBody).regs "%rax" = (addStep (arr n A) (arr n B)
          (addStep (arr n A) (arr n B) (acc, c) (2 * t)) (2 * t + 1)).2
    ∧ (runBlockA sa addU2FBody).regs "%rdi" = BitVec.ofNat 64 (t + 1)
    ∧ (runBlockA sa addU2FBody).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ∉ u2TripRegs → (runBlockA sa addU2FBody).regs r = sa.regs r)
    ∧ (runBlockA sa addU2FBody).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa addU2FBody).mem := by
  have h0 : 2 * t < n := by omega
  have h1 : 2 * t + 1 < n := by omega
  rw [addU2BodyF_eq]
  simp only [runBlockA_append]
  -- indices
  obtain ⟨i6, i8, fI, mI⟩ := uI_run sa t hrdi
  generalize hs1 : runBlockA sa uI = s1 at i6 i8 fI mI
  have e1sp : s1.regs "%rsp" = SP := (fI _ (by decide) (by decide) (by decide)).trans hrsp
  -- loads
  obtain ⟨l9, l10, l11, l12, fL, mL⟩ := uL_run s1 AP BP (by rw [e1sp, mI]; exact hM.ap)
    (by rw [e1sp, mI]; exact hM.bp)
  generalize hs2 : runBlockA s1 uL = s2 at l9 l10 l11 l12 fL mL
  rw [i6, mI, hM.apw (2 * t) le_rfl h0] at l9
  rw [i6, mI, hM.bpw (2 * t) le_rfl h0] at l10
  rw [i8, mI, hM.apw (2 * t + 1) (by omega) h1] at l11
  rw [i8, mI, hM.bpw (2 * t + 1) (by omega) h1] at l12
  -- seed
  have e2ax : s2.regs "%rax" = c :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((fI _ (by decide) (by decide) (by decide)).trans hrax)
  obtain ⟨sCf, fS, mS⟩ := uS_run s2 c hc e2ax
  generalize hs3 : runBlockA s2 uS = s3 at sCf fS mS
  -- limb 0
  obtain ⟨a0, aCf0, fA0, mA0⟩ := uAF_run s3 "%rdx" "%r9" "%r10" (by decide)
  generalize hs4 : runBlockA s3 (uAF "%rdx" "%r9" "%r10") = s4 at a0 aCf0 fA0 mA0
  rw [fS _ (by decide) (by decide) (by decide), fS _ (by decide) (by decide) (by decide), l9,
    l10, sCf] at a0 aCf0
  -- limb 1
  obtain ⟨a1, aCf1, fA1, mA1⟩ := uAF_run s4 "%rcx" "%r11" "%r12" (by decide)
  generalize hs5 : runBlockA s4 (uAF "%rcx" "%r11" "%r12") = s5 at a1 aCf1 fA1 mA1
  rw [fA0 _ (by decide), fA0 _ (by decide), fS _ (by decide) (by decide) (by decide),
    fS _ (by decide) (by decide) (by decide), l11, l12, aCf0] at a1 aCf1
  -- carry-out word
  obtain ⟨z11, fZ, mZ⟩ := uZF_run s5
  generalize hs6 : runBlockA s5 uZF = s6 at z11 fZ mZ
  rw [aCf1] at z11
  -- the step values
  have hcw : cw (decide (c.toNat = 1)) = c := cw_decide c hc
  obtain ⟨w0, -, k0⟩ := adc_limb (A (2 * t)) (B (2 * t)) (decide (c.toNat = 1))
  obtain ⟨w1, -, k1⟩ := adc_limb (A (2 * t + 1)) (B (2 * t + 1))
    (carryB (A (2 * t)) (B (2 * t)) (decide (c.toNat = 1)))
  rw [hcw] at w0 k0
  rw [← k0] at w1 k1
  rw [w0] at a0
  rw [w1] at a1
  rw [← k1] at z11
  -- registers into the tail
  have f6 : ∀ r, r ≠ "%r10" → r ≠ "%r11" → r ≠ "%rcx" → r ≠ "%rdx" → r ≠ "%r13" →
      r ≠ "%r9" → r ≠ "%r12" → r ≠ "%r14" → r ≠ "%rsi" → r ≠ "%r8" → s6.regs r = sa.regs r := by
    intro r q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
    rw [fZ r q1 q2, fA1 r q3, fA0 r q4, fS r q5 q4 q3, fL r q8 q6 q1 q2 q7, fI r q9 q10 q6]
  have e6sp : s6.regs "%rsp" = SP := (f6 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrsp
  have e6si : s6.regs "%rsi" = BitVec.ofNat 64 (2 * t) := by
    rw [fZ _ (by decide) (by decide), fA1 _ (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide), i6]
  have e6r8 : s6.regs "%r8" = BitVec.ofNat 64 (2 * t + 1) := by
    rw [fZ _ (by decide) (by decide), fA1 _ (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide), i8]
  have e6dx : s6.regs "%rdx" = (addLimbW (A (2 * t)) (B (2 * t)) c).1 := by
    rw [fZ _ (by decide) (by decide), fA1 _ (by decide), a0]
  have e6cx : s6.regs "%rcx"
      = (addLimbW (A (2 * t + 1)) (B (2 * t + 1)) (addLimbW (A (2 * t)) (B (2 * t)) c).2).1 := by
    rw [fZ _ (by decide) (by decide), a1]
  have e6di : s6.regs "%rdi" = BitVec.ofNat 64 t :=
    (f6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hrdi
  have e6bp : s6.regs "%rbp" = sa.regs "%rbp" :=
    f6 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have m6 : s6.mem = sa.mem := by rw [mZ, mA1, mA0, mS, mL, mI]
  -- tail
  have hrp1 : read64 s6.mem (at' (s6.regs "%rsp") 72) = RP := by rw [e6sp, m6]; exact hM.rp
  have hrp2 : read64 (write64 s6.mem (ix RP (s6.regs "%rsi")) (s6.regs "%rdx"))
      (at' (s6.regs "%rsp") 72) = RP := by
    rw [e6sp, m6, e6si, read64_write64_of_disjoint _ _ _ _ (hS.rs (2 * t) h0 72 (by decide))]
    exact hM.rp
  obtain ⟨tm, tax, tdi, tbp, fT, tz⟩ := uT_run s6 RP hrp1 hrp2
  generalize hs7 : runBlockA s6 uT = s7 at tm tax tdi tbp fT tz
  rw [e6si, e6dx, e6r8, e6cx, m6] at tm
  rw [z11] at tax
  have hM1 := hM.out hS hsv h0 (addLimbW (A (2 * t)) (B (2 * t)) c).1
  have hM2 := hM1.out hS hsv h1
    (addLimbW (A (2 * t + 1)) (B (2 * t + 1)) (addLimbW (A (2 * t)) (B (2 * t)) c).2).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tm]
    refine hM2.congr ?_
    intro i hi
    simp only [addStep, memGetDyn_memSetDyn _ h1 hi, memGetDyn_memSetDyn _ h0 hi,
      memGetDyn_arr n A _ h0, memGetDyn_arr n B _ h0, memGetDyn_arr n A _ h1,
      memGetDyn_arr n B _ h1]
  · rw [tax]
    simp only [addStep, memGetDyn_arr n A _ h0, memGetDyn_arr n B _ h0, memGetDyn_arr n A _ h1,
      memGetDyn_arr n B _ h1]
  · rw [tdi, e6di]; simp [BitVec.ofNat_add]
  · rw [tbp, e6bp]
  · intro r hr
    simp only [u2TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := hr
    rw [fT r q10 q11 q12 q13]
    exact f6 r q4 q5 q9 q8 q7 q3 q6 q10 q1 q2
  · rw [tz, e6bp]
  · rw [tm]
    exact MpnSubBytesValue.Keeps.out _ h1 _ (MpnSubBytesValue.Keeps.out _ h0 _ (Keeps.refl _))


/-! ## 3. The loop -/

theorem addU2FDec_body : addU2FDec = (addU2Pre.map RInstr.op ++ [RInstr.jcc 4 63])
      ++ addU2FBody.map RInstr.op ++ ([RInstr.jcc 5 23] ++ addU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [addU2FDec, List.append_assoc]

theorem addU2FDec_pre : addU2FDec = ([] : List RInstr) ++ addU2Pre.map RInstr.op
      ++ ([RInstr.jcc 4 63] ++ addU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]
        ++ addU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [addU2FDec, List.append_assoc, List.nil_append]

theorem addU2FDec_post : addU2FDec = (addU2Pre.map RInstr.op ++ [RInstr.jcc 4 63]
      ++ addU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]) ++ addU2Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [addU2FDec, List.append_assoc]

/-- From index `23`, a trip runs as `runBlockA` to the back edge at `62`. -/
theorem reachF_body (s : AState) : Reaches aMachine addU2FDec 23 s 62 (runBlockA s addU2FBody) := by
  have h := reaches_ops aMachine (addU2Pre.map RInstr.op ++ [RInstr.jcc 4 63]) addU2FBody
    ([RInstr.jcc 5 23] ++ addU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← addU2FDec_body] at h
  exact h

theorem reachF_pre (s : AState) : Reaches aMachine addU2FDec 0 s 22 (runBlockA s addU2Pre) := by
  have h := reaches_ops aMachine [] addU2Pre
    ([RInstr.jcc 4 63] ++ addU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]
      ++ addU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← addU2FDec_pre] at h
  exact h

theorem reachF_post (s : AState) : Reaches aMachine addU2FDec 63 s 70 (runBlockA s addU2Post) := by
  have h := reaches_ops aMachine (addU2Pre.map RInstr.op ++ [RInstr.jcc 4 63]
      ++ addU2FBody.map RInstr.op ++ [RInstr.jcc 5 23]) addU2Post [RInstr.ret] s
  rw [aMachine_runBlock, ← addU2FDec_post] at h
  exact h

theorem addU2FDec_22 : addU2FDec[22]? = some (.jcc 4 63) := rfl
theorem addU2FDec_62 : addU2FDec[62]? = some (.jcc 5 23) := rfl
theorem addU2FDec_70 : addU2FDec[70]? = some .ret := rfl

/-- The carry of the add fold is at most `1`. -/
theorem addFold_snd_le {NA NB NR : Nat} (ap : Fin NA → BitVec 64) (bp : Fin NB → BitVec 64)
    (o : Fin NR → BitVec 64) (j : Nat) (hj : j ≤ NR) : (addFold ap bp j (o, 0#64)).2.toNat ≤ 1 :=
  (MpnCarryIdiomsHand.addFold_val_hand ap bp o 0#64 (by decide) j hj).2

/-- **The loop is the fold `addFold` over `2k` limbs.** From index `23` with the trip index
    `0`, the count `k > 0` and the carry `0`, the machine reaches index `63` with the first
    component of `addFold (acc, 0) (2k)` in the words of `rp`, its carry in `%rax`, the invariant
    at limb `2k`, and no register outside `u2TripRegs` written. -/
theorem u2F_loop {SP RP AP BP : BitVec 64} {k : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : U2Sep SP RP AP BP (2 * k))
    (hsv : ∀ e ∈ saved, e.1 ∈ u2Offs) (hk : 0 < k) (acc : Fin (2 * k) → BitVec 64)
    (s0 : AState) (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = BitVec.ofNat 64 0)
    (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 k) (hrax : s0.regs "%rax" = BitVec.ofNat 64 0)
    (hM : U2Mem SP RP AP BP (2 * k) 0 A B (memGetDyn acc) saved s0.mem) :
    ∃ s', Reaches aMachine addU2FDec 23 s0 63 s'
      ∧ (∀ r, r ∉ u2TripRegs → s'.regs r = s0.regs r)
      ∧ s'.regs "%rax" = (addFold (arr (2 * k) A) (arr (2 * k) B) (2 * k) (acc, 0#64)).2
      ∧ U2Mem SP RP AP BP (2 * k) (2 * k) A B
          (memGetDyn (addFold (arr (2 * k) A) (arr (2 * k) B) (2 * k) (acc, 0#64)).1) saved s'.mem
      ∧ Keeps SP RP (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ u2TripRegs → s.regs r = s0.regs r) ∧ s.regs "%rdi" = BitVec.ofNat 64 t
      ∧ s.regs "%rbp" = BitVec.ofNat 64 (k - t)
      ∧ s.regs "%rax" = (addFold (arr (2 * k) A) (arr (2 * k) B) (2 * t) (acc, 0#64)).2
      ∧ U2Mem SP RP AP BP (2 * k) (2 * t) A B
          (memGetDyn (addFold (arr (2 * k) A) (arr (2 * k) B) (2 * t) (acc, 0#64)).1) saved s.mem
      ∧ Keeps SP RP (2 * k) s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine addU2FDec 23 s 62 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, hdi, hbp, hax, hm, hkp⟩
    have hc := addFold_snd_le (arr (2 * k) A) (arr (2 * k) B) acc (2 * t) (by omega)
    obtain ⟨M', eax, edi, ebp, f', z', kp'⟩ := u2F_trip hS hsv t (by omega) _ _ hc s
      ((hf _ (by simp [u2TripRegs])).trans hrsp) hdi hax hm
    have h2 : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
    have hbp' : s.regs "%rbp" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [hbp]; congr 1; omega
    refine ⟨runBlockA s addU2FBody, reachF_body s, ?_, ?_, edi, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s addU2FBody).view.flagB (·.zf) = _
      rw [z', hbp', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [ebp, hbp', cnt_dec]; congr 1
    · rw [eax, h2, addFold_succ, addFold_succ]
    · rw [h2, addFold_succ, addFold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, hrdi, by simpa using hrbp, by simpa [addFold] using hrax,
      by simpa [addFold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, -, hax, hm, hkp⟩ :=
    reaches_doWhile aMachine addU2FDec 23 62 addU2FDec_62 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hax, hm, hkp⟩

/-! ## 4. The run of the program -/

/-- **`mpn_add_n_u2_loop_owned` halts with the add fold in `rp` and its carry in `%rax`.**
    From an entry state with `rp`, `ap`, `bp` and the block count `k` in `%rdi`, `%rsi`,
    `%rdx`, `%rcx` and the `2k` words separated (`U2Sep`, frame base `%rsp - 80`), the machine
    runs the decoded program to its `ret` with the `2k` words of `rp` holding the first
    component of `addFold` of the entry words from carry `0`, `%rax` its carry, `%rsp` and the
    callee-saved registers as at the entry, and the memory outside the frame bytes and the `2k`
    words of `rp` as at the entry. -/
theorem u2F_halts (s0 : AState) (k : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hS : U2Sep (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      (2 * k)) :
    ∃ s', Halts aMachine addU2FDec 0 s0 s'
      ∧ (∀ i, i < 2 * k → wordsOf s'.mem (s0.regs "%rdi") i
          = memGetDyn (addFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).1 i)
      ∧ s'.regs "%rax" = (addFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p2, p3, p4, pM, pz, pk⟩ := pre_run s0 (2 * k) k hrcx hS
  generalize hs1 : runBlockA s0 addU2Pre = s1 at p1 p2 p3 p4 pM pz pk
  have hr1 : Reaches aMachine addU2FDec 0 s0 22 s1 := hs1 ▸ reachF_pre s0
  have pM' := pM.congr (R' := memGetDyn (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi"))))
    (fun i hi => (memGetDyn_arr _ _ i hi).symm)
  obtain ⟨s2, hr2, e2, e2ax, M2, K2⟩ : ∃ s2, Reaches aMachine addU2FDec 0 s0 63 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-80)
      ∧ s2.regs "%rax" = (addFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).2
      ∧ U2Mem (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
          (2 * k) (2 * k) (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
          (memGetDyn (addFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).1) (savedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (2 * k) s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [addFold] using p3, ?_, pk⟩
      · rw [step_je aMachine addU2FDec 22 63 s1 addU2FDec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        rw [pz]; simp
      · exact ⟨pM'.rp, pM'.ap, pM'.bp, pM'.saved, fun j _ hj => absurd hj (by omega),
          fun j _ hj => absurd hj (by omega), fun i hi => absurd hi (by omega)⟩
    · have hstep : RInstrSemantics.step aMachine addU2FDec 22 s1 = some (.go 23 s1) := by
        rw [step_je aMachine addU2FDec 22 63 s1 addU2FDec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, e2ax, M2, K2⟩ := u2F_loop hS (savedOf_u2Offs s0)
        (Nat.pos_of_ne_zero hk) _ s1 p1 p2 p4 p3 pM'
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-80) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, e2ax, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := post_run s0 s2 _ e2 M2.saved
  refine ⟨runBlockA s2 addU2Post, halts_of_reaches (hr2.trans (reachF_post s2)) addU2FDec_70, ?_,
    by rw [q3, e2ax], by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2FBytesValue
