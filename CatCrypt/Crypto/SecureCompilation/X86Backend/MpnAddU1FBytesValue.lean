/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront

@[expose] public section

set_option autoImplicit false

/-!
# The one-limb `add_n` without the `ADC` rewrite on the address machine

The decoded program `MpnAddU1FShipped.addU1FDec` has run 1's prologue and epilogue and a trip that
differs from run 1's (`MpnAddU1BytesValue`) only where `adcOfFused` had rewritten a fused carry-in: there the
trip has `adcx` in place of `adc` (`uZ1F`). `adcx` and `adc` give the same
word and carry flag (`x86_ADCX_eq`, `adcx_zero`), so the segments meet run 1's statements, and the
trip, the loop and the run are run 1's proofs over the new program, with run 1's invariant,
prologue and epilogue.

## Main results

* `uZ1F_run`: the segments with `adcx`.
* `add1F_trip`, `add1F_loop`, `add1F_halts`: the trip, the loop and the run of the program.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_add eA_add_imm eA_sub_imm eA_imul
   eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr memGetDyn_arr cnt_dec ofNat_eq_zero_iff wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect (memGetDyn memSetDyn memGetDyn_memSetDyn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubFrontDenote
  (addLimbW addStep addFold addFold_succ)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw eA_bt0 eA_adcx eA_adc flA_adc_cf carryB adc_limb seed_cf cw_decide adc_zero uA uA_run
   addFold_snd_le)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddBytesValue
  (addOffs AddSep AddMem AddMem.out AddMem.congr Keeps Keeps.refl Keeps.out savedOf
   savedOf_offs at'_at')
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1Shipped (addU1Pre addU1Post)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1BytesValue

/-! ## 1. The segments with `adcx` -/

/-- `adcx` of two zero words at carry-in `b` is the carry word `cw b`. -/
theorem adcx_zero (b : Bool) : (x86_ADCX (0#64) (0#64) b).2 = cw b := by
  cases b <;> rfl

/-- The add step with `adcx`: `d := a`, then `adcx d s`. -/
def uAF (d a s : String) : List (JInstr 64) := [ .mov d (.reg a), .adcx d (.reg s) ]

/-- **The add step with `adcx` meets the statement of `MpnAddU2BytesValue.uA_run`**: the word of
    `adc` and the carry bit. -/
theorem uAF_run (sa : AState) (d a s : String) (hs : s ≠ d) :
    (runBlockA sa (uAF d a s)).regs d = (x86_ADC (sa.regs a) (sa.regs s) (cfOf sa)).word
    ∧ cfOf (runBlockA sa (uAF d a s)) = carryB (sa.regs a) (sa.regs s) (cfOf sa)
    ∧ (∀ r, r ≠ d → (runBlockA sa (uAF d a s)).regs r = sa.regs r)
    ∧ (runBlockA sa (uAF d a s)).mem = sa.mem := by
  simp only [uAF, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_adcx, upd_apply, ↓reduceIte, hs]
  refine ⟨?_, ?_, ?_, trivial⟩
  · rw [MpnAddSubUnrollFront.adc_adcx_word]
    rfl
  · show ((x86_ADCX _ _ _).1).getD false = _
    rw [← MpnAddSubUnrollFront.adc_adcx_cf]
    rw [(adc_limb (sa.regs a) (sa.regs s) (cfOf ⟨upd sa.regs d (sa.regs a), sa.flags, sa.mem⟩)).2.1]
    rfl
  · intro r hr
    simp [hr]

def uZ1F : List (JInstr 64) :=
  [ .mov "%r8" (.imm 0), .mov "%r9" (.reg "%r8"), .adcx "%r9" (.reg "%r8") ]

theorem addU1BodyF_eq : addU1FBody = uI1 ++ uL1 ++ uS1 ++ uAF "%r10" "%r8" "%r9" ++ uZ1F ++ uT1 :=
  rfl

theorem uZ1F_run (sa : AState) :
    (runBlockA sa uZ1F).regs "%r9" = cw (cfOf sa)
    ∧ (∀ r, r ≠ "%r8" → r ≠ "%r9" → (runBlockA sa uZ1F).regs r = sa.regs r)
    ∧ (runBlockA sa uZ1F).mem = sa.mem := by
  simp only [uZ1F, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_adcx, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adcx_zero]
    rfl
  · intro r h1 h2
    simp [h1, h2]


/-! ## 2. One trip -/

/-- **One trip is `addStep`.** From a state at the head of trip `k < n` with the accumulator
    `acc` in the words of `rp` and the carry `c ≤ 1` in `%rax`, `runBlockA` of the trip leaves
    the first component of `addStep (acc, c) k` in the words of `rp` and the second in `%rax`,
    moves the invariant to trip `k + 1`, steps the index and the count, writes no register
    outside `u1TripRegs`, and sets the zero flag exactly when the decremented count is zero. -/
theorem add1F_trip {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AddSep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ addOffs) (k : Nat) (hk : k < n)
    (acc : Fin n → BitVec 64) (c : BitVec 64) (hc : c.toNat ≤ 1) (sa : AState)
    (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = BitVec.ofNat 64 k)
    (hrax : sa.regs "%rax" = c)
    (hM : AddMem SP RP AP BP n k A B (memGetDyn acc) saved sa.mem) :
    AddMem SP RP AP BP n (k + 1) A B
        (memGetDyn (addStep (arr n A) (arr n B) (acc, c) k).1) saved (runBlockA sa addU1FBody).mem
    ∧ (runBlockA sa addU1FBody).regs "%rax" = (addStep (arr n A) (arr n B) (acc, c) k).2
    ∧ (runBlockA sa addU1FBody).regs "%rdi" = BitVec.ofNat 64 (k + 1)
    ∧ (runBlockA sa addU1FBody).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ∉ u1TripRegs → (runBlockA sa addU1FBody).regs r = sa.regs r)
    ∧ (runBlockA sa addU1FBody).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa addU1FBody).mem := by
  rw [addU1BodyF_eq]
  simp only [runBlockA_append]
  -- index
  obtain ⟨i6, fI, mI⟩ := uI1_run sa k hrdi
  generalize hs1 : runBlockA sa uI1 = s1 at i6 fI mI
  have e1sp : s1.regs "%rsp" = SP := (fI _ (by decide) (by decide)).trans hrsp
  -- loads
  obtain ⟨l8, l9, fL, mL⟩ := uL1_run s1 AP BP (by rw [e1sp, mI]; exact hM.ap)
    (by rw [e1sp, mI]; exact hM.bp)
  generalize hs2 : runBlockA s1 uL1 = s2 at l8 l9 fL mL
  rw [i6, mI, hM.apw k le_rfl hk] at l8
  rw [i6, mI, hM.bpw k le_rfl hk] at l9
  -- seed
  have e2ax : s2.regs "%rax" = c :=
    (fL _ (by decide) (by decide) (by decide)).trans ((fI _ (by decide) (by decide)).trans hrax)
  obtain ⟨sCf, fS, mS⟩ := uS1_run s2 c hc e2ax
  generalize hs3 : runBlockA s2 uS1 = s3 at sCf fS mS
  -- the limb
  obtain ⟨a0, aCf0, fA0, mA0⟩ := uAF_run s3 "%r10" "%r8" "%r9" (by decide)
  generalize hs4 : runBlockA s3 (uAF "%r10" "%r8" "%r9") = s4 at a0 aCf0 fA0 mA0
  rw [fS _ (by decide) (by decide) (by decide), fS _ (by decide) (by decide) (by decide), l8,
    l9, sCf] at a0 aCf0
  -- carry-out word
  obtain ⟨z9, fZ, mZ⟩ := uZ1F_run s4
  generalize hs5 : runBlockA s4 uZ1F = s5 at z9 fZ mZ
  rw [aCf0] at z9
  -- the step values
  have hcw : cw (decide (c.toNat = 1)) = c := cw_decide c hc
  obtain ⟨w0, -, k0⟩ := adc_limb (A k) (B k) (decide (c.toNat = 1))
  rw [hcw] at w0 k0
  rw [w0] at a0
  rw [← k0] at z9
  -- registers into the tail
  have f5 : ∀ r, r ≠ "%r8" → r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r12" →
      r ≠ "%r14" → r ≠ "%rsi" → s5.regs r = sa.regs r := by
    intro r q1 q2 q3 q4 q5 q6 q7
    rw [fZ r q1 q2, fA0 r q3, fS r q3 q4 q5, fL r q6 q1 q2, fI r q7 q1]
  have e5sp : s5.regs "%rsp" = SP := (f5 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans hrsp
  have e5si : s5.regs "%rsi" = BitVec.ofNat 64 k := by
    rw [fZ _ (by decide) (by decide), fA0 _ (by decide), fS _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide), i6]
  have e5r10 : s5.regs "%r10" = (addLimbW (A k) (B k) c).1 := by
    rw [fZ _ (by decide) (by decide), a0]
  have e5di : s5.regs "%rdi" = BitVec.ofNat 64 k :=
    (f5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hrdi
  have e5bp : s5.regs "%rbp" = sa.regs "%rbp" :=
    f5 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have m5 : s5.mem = sa.mem := by rw [mZ, mA0, mS, mL, mI]
  -- tail
  obtain ⟨tm, tax, tdi, tbp, fT, tz⟩ := uT1_run s5 RP (by rw [e5sp, m5]; exact hM.rp)
  generalize hs6 : runBlockA s5 uT1 = s6 at tm tax tdi tbp fT tz
  rw [e5si, e5r10, m5] at tm
  rw [z9] at tax
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tm]
    refine (hM.out hS hsv hk _).congr ?_
    intro i hi
    simp only [addStep, memGetDyn_memSetDyn _ hk hi, memGetDyn_arr n A k hk,
      memGetDyn_arr n B k hk]
  · rw [tax]
    simp only [addStep, memGetDyn_arr n A k hk, memGetDyn_arr n B k hk]
  · rw [tdi, e5di]; simp [BitVec.ofNat_add]
  · rw [tbp, e5bp]
  · intro r hr
    simp only [u1TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := hr
    rw [fT r q7 q8 q9 q10]
    exact f5 r q2 q3 q4 q5 q6 q7 q1
  · rw [tz, e5bp]
  · rw [tm]
    exact Keeps.out _ hk _ (Keeps.refl _)


/-! ## 3. The loop -/

theorem addU1FDec_body : addU1FDec = (addU1Pre.map RInstr.op ++ [RInstr.jcc 4 48])
      ++ addU1FBody.map RInstr.op ++ ([RInstr.jcc 5 20] ++ addU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [addU1FDec, List.append_assoc]

theorem addU1FDec_pre : addU1FDec = ([] : List RInstr) ++ addU1Pre.map RInstr.op
      ++ ([RInstr.jcc 4 48] ++ addU1FBody.map RInstr.op ++ [RInstr.jcc 5 20]
        ++ addU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [addU1FDec, List.append_assoc, List.nil_append]

theorem addU1FDec_post : addU1FDec = (addU1Pre.map RInstr.op ++ [RInstr.jcc 4 48]
      ++ addU1FBody.map RInstr.op ++ [RInstr.jcc 5 20]) ++ addU1Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [addU1FDec, List.append_assoc]

theorem reachF_body (s : AState) : Reaches aMachine addU1FDec 20 s 47 (runBlockA s addU1FBody) := by
  have h := reaches_ops aMachine (addU1Pre.map RInstr.op ++ [RInstr.jcc 4 48]) addU1FBody
    ([RInstr.jcc 5 20] ++ addU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← addU1FDec_body] at h
  exact h

theorem reachF_pre (s : AState) : Reaches aMachine addU1FDec 0 s 19 (runBlockA s addU1Pre) := by
  have h := reaches_ops aMachine [] addU1Pre
    ([RInstr.jcc 4 48] ++ addU1FBody.map RInstr.op ++ [RInstr.jcc 5 20]
      ++ addU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← addU1FDec_pre] at h
  exact h

theorem reachF_post (s : AState) : Reaches aMachine addU1FDec 48 s 55 (runBlockA s addU1Post) := by
  have h := reaches_ops aMachine (addU1Pre.map RInstr.op ++ [RInstr.jcc 4 48]
      ++ addU1FBody.map RInstr.op ++ [RInstr.jcc 5 20]) addU1Post [RInstr.ret] s
  rw [aMachine_runBlock, ← addU1FDec_post] at h
  exact h

theorem addU1FDec_19 : addU1FDec[19]? = some (.jcc 4 48) := rfl
theorem addU1FDec_47 : addU1FDec[47]? = some (.jcc 5 20) := rfl
theorem addU1FDec_55 : addU1FDec[55]? = some .ret := rfl

/-- **The loop is the fold `addFold`.** From index `20` with the index `0`, the count `n > 0`
    and the carry `0`, the machine reaches index `48` with the first component of
    `addFold (acc, 0) n` in the words of `rp`, its carry in `%rax`, the invariant at trip `n`,
    and no register outside `u1TripRegs` written. -/
theorem add1F_loop {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AddSep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ addOffs) (hn : 0 < n) (acc : Fin n → BitVec 64) (s0 : AState)
    (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = BitVec.ofNat 64 0)
    (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 n) (hrax : s0.regs "%rax" = BitVec.ofNat 64 0)
    (hM : AddMem SP RP AP BP n 0 A B (memGetDyn acc) saved s0.mem) :
    ∃ s', Reaches aMachine addU1FDec 20 s0 48 s'
      ∧ (∀ r, r ∉ u1TripRegs → s'.regs r = s0.regs r)
      ∧ s'.regs "%rax" = (addFold (arr n A) (arr n B) n (acc, 0#64)).2
      ∧ AddMem SP RP AP BP n n A B
          (memGetDyn (addFold (arr n A) (arr n B) n (acc, 0#64)).1) saved s'.mem
      ∧ Keeps SP RP n s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun k s =>
    (∀ r, r ∉ u1TripRegs → s.regs r = s0.regs r) ∧ s.regs "%rdi" = BitVec.ofNat 64 k
      ∧ s.regs "%rbp" = BitVec.ofNat 64 (n - k)
      ∧ s.regs "%rax" = (addFold (arr n A) (arr n B) k (acc, 0#64)).2
      ∧ AddMem SP RP AP BP n k A B
          (memGetDyn (addFold (arr n A) (arr n B) k (acc, 0#64)).1) saved s.mem
      ∧ Keeps SP RP n s0.mem s.mem
  have hbody : ∀ k s, k < n → Inv k s → ∃ s', Reaches aMachine addU1FDec 20 s 47 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (k + 1 = n) ∧ Inv (k + 1) s' := by
    intro k s hk ⟨hf, hdi, hbp, hax, hm, hkp⟩
    have hc := addFold_snd_le (arr n A) (arr n B) acc k (by omega)
    obtain ⟨M', eax, edi, ebp, f', z', kp'⟩ := add1F_trip hS hsv k hk _ _ hc s
      ((hf _ (by simp [u1TripRegs])).trans hrsp) hdi hax hm
    have hbp' : s.regs "%rbp" = BitVec.ofNat 64 (n - k - 1 + 1) := by
      rw [hbp]; congr 1; omega
    refine ⟨runBlockA s addU1FBody, reachF_body s, ?_, ?_, edi, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s addU1FBody).view.flagB (·.zf) = _
      rw [z', hbp', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [ebp, hbp', cnt_dec]; congr 1
    · rw [eax, addFold_succ]
    · rw [addFold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, hrdi, by simpa using hrbp, by simpa [addFold] using hrax,
      by simpa [addFold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, -, hax, hm, hkp⟩ :=
    reaches_doWhile aMachine addU1FDec 20 47 addU1FDec_47 Inv n hbody 0 s0 hn h0
  exact ⟨s', hr, hf, hax, hm, hkp⟩

/-! ## 4. The run of the program -/

/-- **`mpn_add_n_u1_loop_owned` halts with the add fold in `rp` and its carry in `%rax`.**
    From an entry state with `rp`, `ap`, `bp`, `n` in `%rdi`, `%rsi`, `%rdx`, `%rcx` and the
    words separated (`AddSep`, frame base `%rsp - 64`), the machine runs the decoded program to
    its `ret` with the `n` words of `rp` holding the first component of `addFold` of the entry
    words from carry `0`, `%rax` its carry, `%rsp` and the callee-saved registers as at the
    entry, and the memory outside the frame bytes and the `n` words of `rp` as at the entry. -/
theorem add1F_halts (s0 : AState) (n : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 n)
    (hS : AddSep (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      n) :
    ∃ s', Halts aMachine addU1FDec 0 s0 s'
      ∧ (∀ i, i < n → wordsOf s'.mem (s0.regs "%rdi") i
          = memGetDyn (addFold (arr n (wordsOf s0.mem (s0.regs "%rsi")))
              (arr n (wordsOf s0.mem (s0.regs "%rdx"))) n
              (arr n (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).1 i)
      ∧ s'.regs "%rax" = (addFold (arr n (wordsOf s0.mem (s0.regs "%rsi")))
              (arr n (wordsOf s0.mem (s0.regs "%rdx"))) n
              (arr n (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") n s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p2, p3, p4, pM, pz, pk⟩ := MpnAddBytesValue.pre_run s0 n hrcx hS
  rw [← addU1Pre_eq] at p1 p2 p3 p4 pM pz pk
  generalize hs1 : runBlockA s0 addU1Pre = s1 at p1 p2 p3 p4 pM pz pk
  have hr1 : Reaches aMachine addU1FDec 0 s0 19 s1 := hs1 ▸ reachF_pre s0
  have pM' := pM.congr (R' := memGetDyn (arr n (wordsOf s0.mem (s0.regs "%rdi"))))
    (fun i hi => (memGetDyn_arr _ _ i hi).symm)
  obtain ⟨s2, hr2, e2, e2ax, M2, K2⟩ : ∃ s2, Reaches aMachine addU1FDec 0 s0 48 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-64)
      ∧ s2.regs "%rax" = (addFold (arr n (wordsOf s0.mem (s0.regs "%rsi")))
              (arr n (wordsOf s0.mem (s0.regs "%rdx"))) n
              (arr n (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).2
      ∧ AddMem (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
          n n (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
          (memGetDyn (addFold (arr n (wordsOf s0.mem (s0.regs "%rsi")))
              (arr n (wordsOf s0.mem (s0.regs "%rdx"))) n
              (arr n (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).1) (savedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") n s0.mem s2.mem := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [addFold] using p3, ?_, pk⟩
      · rw [step_je aMachine addU1FDec 19 48 s1 addU1FDec_19]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        rw [pz]; simp
      · exact ⟨pM'.rp, pM'.ap, pM'.bp, pM'.saved, fun j _ hj => absurd hj (Nat.not_lt_zero _),
          fun j _ hj => absurd hj (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · have hstep : RInstrSemantics.step aMachine addU1FDec 19 s1 = some (.go 20 s1) := by
        rw [step_je aMachine addU1FDec 19 48 s1 addU1FDec_19]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 n = 0#64 := fun h =>
          hn ((ofNat_eq_zero_iff n (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, e2ax, M2, K2⟩ := add1F_loop hS (savedOf_offs s0)
        (Nat.pos_of_ne_zero hn) _ s1 p1 p2 p4 p3 pM'
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-64) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, e2ax, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := MpnAddBytesValue.post_run s0 s2 _ e2 M2.saved
  rw [← addU1Post_eq] at q1 q2 q3 q4
  refine ⟨runBlockA s2 addU1Post, halts_of_reaches (hr2.trans (reachF_post s2)) addU1FDec_55, ?_,
    by rw [q3, e2ax], by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FBytesValue
