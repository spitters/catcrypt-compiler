/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FBytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The one-limb `sub_n` without the `ADC` rewrite on the address machine

The decoded program `MpnSubU1FShipped.subU1FDec` has run 1's prologue and epilogue and a trip that
differs from run 1's (`MpnSubU1BytesValue`) only where `adcOfFused` had rewritten a fused carry-in: there the
trip has `adcx` in place of `adc` (). `adcx` and `adc` give the same
word and carry flag (`x86_ADCX_eq`, `adcx_zero`), so the segments meet run 1's statements, and the
trip, the loop and the run are run 1's proofs over the new program, with run 1's invariant,
prologue and epilogue.

## Main results

* : the segments with `adcx`.
* `sub1F_trip`, `sub1F_loop`, `sub1F_halts`: the trip, the loop and the run of the program.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_xor eA_add eA_add_imm eA_sub eA_sub_imm
   eA_imul eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf
   xor_allOnes)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr memGetDyn_arr cnt_dec ofNat_eq_zero_iff wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect (memGetDyn memSetDyn memGetDyn_memSetDyn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubFrontDenote
  (addLimbW subLimbW subStep subFold subFold_succ)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx eA_adc flA_adc_cf carryB adc_limb seed_cf cw_decide adc_zero
   uA uA_run)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2BytesValue
  (one_sub_eq_xor xor_one_le subFold_snd_le)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1BytesValue (uI1 uL1 uZ1 uI1_run uL1_run uZ1_run)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddBytesValue
  (addOffs AddSep AddMem AddMem.out AddMem.congr Keeps Keeps.refl Keeps.out savedOf
   savedOf_offs at'_at')
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1Shipped (subU1Pre subU1Post)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1BytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FBytesValue (uAF uAF_run uZ1F uZ1F_run)

/-! ## 1. The segments with `adcx` -/

theorem subU1BodyF_eq :
    subU1FBody = uI1 ++ uL1 ++ sN1 ++ sB1 ++ sS1 ++ uAF "%r10" "%r8" "%r9" ++ uZ1F ++ sW1 ++ sT1 :=
  rfl


/-! ## 2. One trip -/

/-- **One trip is `subStep`.** From a state at the head of trip `k < n` with the accumulator
    `acc` in the words of `rp` and the borrow `c ≤ 1` in `%rax`, `runBlockA` of the trip leaves
    the first component of `subStep (acc, c) k` in the words of `rp` and the second in `%rax`,
    moves the invariant to trip `k + 1`, steps the index and the count, writes no register
    outside `s1TripRegs`, and sets the zero flag exactly when the decremented count is zero. -/
theorem sub1F_trip {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AddSep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ addOffs) (k : Nat) (hk : k < n)
    (acc : Fin n → BitVec 64) (c : BitVec 64) (hc : c.toNat ≤ 1) (sa : AState)
    (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = BitVec.ofNat 64 k)
    (hrax : sa.regs "%rax" = c)
    (hM : AddMem SP RP AP BP n k A B (memGetDyn acc) saved sa.mem) :
    AddMem SP RP AP BP n (k + 1) A B
        (memGetDyn (subStep (arr n A) (arr n B) (acc, c) k).1) saved (runBlockA sa subU1FBody).mem
    ∧ (runBlockA sa subU1FBody).regs "%rax" = (subStep (arr n A) (arr n B) (acc, c) k).2
    ∧ (runBlockA sa subU1FBody).regs "%rdi" = BitVec.ofNat 64 (k + 1)
    ∧ (runBlockA sa subU1FBody).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ∉ s1TripRegs → (runBlockA sa subU1FBody).regs r = sa.regs r)
    ∧ (runBlockA sa subU1FBody).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa subU1FBody).mem := by
  rw [subU1BodyF_eq]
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
  have e2ax : s2.regs "%rax" = c :=
    (fL _ (by decide) (by decide) (by decide)).trans ((fI _ (by decide) (by decide)).trans hrax)
  -- complement
  obtain ⟨n9, fN, mN⟩ := sN1_run s2
  generalize hs3 : runBlockA s2 sN1 = s3 at n9 fN mN
  rw [l9] at n9
  -- not-borrow
  obtain ⟨b10, fB, mB⟩ := sB1_run s3
  generalize hs4 : runBlockA s3 sB1 = s4 at b10 fB mB
  rw [fN _ (by decide) (by decide) (by decide), e2ax, one_sub_eq_xor c hc] at b10
  -- seed
  obtain ⟨sCf, fS, mS⟩ := sS1_run s4 (c ^^^ 1#64) (xor_one_le c hc) b10
  generalize hs5 : runBlockA s4 sS1 = s5 at sCf fS mS
  -- the limb
  obtain ⟨a0, aCf0, fA0, mA0⟩ := uAF_run s5 "%r10" "%r8" "%r9" (by decide)
  generalize hs6 : runBlockA s5 (uAF "%r10" "%r8" "%r9") = s6 at a0 aCf0 fA0 mA0
  have e5r8 : s5.regs "%r8" = A k := by
    rw [fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide), l8]
  have e5r9 : s5.regs "%r9" = ~~~ B k := by
    rw [fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide), n9]
  rw [e5r8, e5r9, sCf] at a0 aCf0
  -- carry-out word and borrow
  obtain ⟨z9, fZ, mZ⟩ := uZ1F_run s6
  generalize hs7 : runBlockA s6 uZ1F = s7 at z9 fZ mZ
  rw [aCf0] at z9
  obtain ⟨w8, fW, mW⟩ := sW1_run s7
  generalize hs8 : runBlockA s7 sW1 = s8 at w8 fW mW
  rw [z9] at w8
  obtain ⟨q1, q2⟩ := sub_one (A k) (B k) c hc
  rw [q1] at a0
  rw [q2] at w8
  -- registers into the tail
  have f8 : ∀ r, r ≠ "%r8" → r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r12" → r ≠ "%r13" →
      r ≠ "%r14" → r ≠ "%rsi" → s8.regs r = sa.regs r := by
    intro r q1 q2 q3 q4 q5 q6 q7 q8
    rw [fW r q1 q4, fZ r q1 q2, fA0 r q3, fS r q4 q5 q6, fB r q3 q4, fN r q3 q4 q2,
      fL r q7 q1 q2, fI r q8 q1]
  have e8sp : s8.regs "%rsp" = SP := (f8 _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans hrsp
  have e8si : s8.regs "%rsi" = BitVec.ofNat 64 k := by
    rw [fW _ (by decide) (by decide), fZ _ (by decide) (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide), fL _ (by decide) (by decide) (by decide), i6]
  have e8r10 : s8.regs "%r10" = (subLimbW (A k) (B k) c).1 := by
    rw [fW _ (by decide) (by decide), fZ _ (by decide) (by decide), a0]
  have e8di : s8.regs "%rdi" = BitVec.ofNat 64 k :=
    (f8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hrdi
  have e8bp : s8.regs "%rbp" = sa.regs "%rbp" :=
    f8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have m8 : s8.mem = sa.mem := by rw [mW, mZ, mA0, mS, mB, mN, mL, mI]
  -- tail
  obtain ⟨tm, tax, tdi, tbp, fT, tz⟩ := sT1_run s8 RP (by rw [e8sp, m8]; exact hM.rp)
  generalize hs9 : runBlockA s8 sT1 = s9 at tm tax tdi tbp fT tz
  rw [e8si, e8r10, m8] at tm
  rw [w8] at tax
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tm]
    refine (hM.out hS hsv hk _).congr ?_
    intro i hi
    simp only [subStep, memGetDyn_memSetDyn _ hk hi, memGetDyn_arr n A k hk,
      memGetDyn_arr n B k hk]
  · rw [tax]
    simp only [subStep, memGetDyn_arr n A k hk, memGetDyn_arr n B k hk]
  · rw [tdi, e8di]; simp [BitVec.ofNat_add]
  · rw [tbp, e8bp]
  · intro r hr
    simp only [s1TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := hr
    rw [fT r q8 q9 q10 q11]
    exact f8 r q2 q3 q4 q5 q6 q7 q8 q1
  · rw [tz, e8bp]
  · rw [tm]
    exact Keeps.out _ hk _ (Keeps.refl _)


/-! ## 3. The loop -/

theorem subU1FDec_body : subU1FDec = (subU1Pre.map RInstr.op ++ [RInstr.jcc 4 60])
      ++ subU1FBody.map RInstr.op ++ ([RInstr.jcc 5 20] ++ subU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [subU1FDec, List.append_assoc]

theorem subU1FDec_pre : subU1FDec = ([] : List RInstr) ++ subU1Pre.map RInstr.op
      ++ ([RInstr.jcc 4 60] ++ subU1FBody.map RInstr.op ++ [RInstr.jcc 5 20]
        ++ subU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [subU1FDec, List.append_assoc, List.nil_append]

theorem subU1FDec_post : subU1FDec = (subU1Pre.map RInstr.op ++ [RInstr.jcc 4 60]
      ++ subU1FBody.map RInstr.op ++ [RInstr.jcc 5 20]) ++ subU1Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [subU1FDec, List.append_assoc]

theorem reachF_body (s : AState) : Reaches aMachine subU1FDec 20 s 59 (runBlockA s subU1FBody) := by
  have h := reaches_ops aMachine (subU1Pre.map RInstr.op ++ [RInstr.jcc 4 60]) subU1FBody
    ([RInstr.jcc 5 20] ++ subU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← subU1FDec_body] at h
  exact h

theorem reachF_pre (s : AState) : Reaches aMachine subU1FDec 0 s 19 (runBlockA s subU1Pre) := by
  have h := reaches_ops aMachine [] subU1Pre
    ([RInstr.jcc 4 60] ++ subU1FBody.map RInstr.op ++ [RInstr.jcc 5 20]
      ++ subU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← subU1FDec_pre] at h
  exact h

theorem reachF_post (s : AState) : Reaches aMachine subU1FDec 60 s 67 (runBlockA s subU1Post) := by
  have h := reaches_ops aMachine (subU1Pre.map RInstr.op ++ [RInstr.jcc 4 60]
      ++ subU1FBody.map RInstr.op ++ [RInstr.jcc 5 20]) subU1Post [RInstr.ret] s
  rw [aMachine_runBlock, ← subU1FDec_post] at h
  exact h

theorem subU1FDec_19 : subU1FDec[19]? = some (.jcc 4 60) := rfl
theorem subU1FDec_59 : subU1FDec[59]? = some (.jcc 5 20) := rfl
theorem subU1FDec_67 : subU1FDec[67]? = some .ret := rfl

/-- **The loop is the fold `subFold`.** From index `20` with the index `0`, the count `n > 0`
    and the borrow `0`, the machine reaches index `60` with the first component of
    `subFold (acc, 0) n` in the words of `rp`, its borrow in `%rax`, the invariant at trip `n`,
    and no register outside `s1TripRegs` written. -/
theorem sub1F_loop {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AddSep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ addOffs) (hn : 0 < n) (acc : Fin n → BitVec 64) (s0 : AState)
    (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = BitVec.ofNat 64 0)
    (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 n) (hrax : s0.regs "%rax" = BitVec.ofNat 64 0)
    (hM : AddMem SP RP AP BP n 0 A B (memGetDyn acc) saved s0.mem) :
    ∃ s', Reaches aMachine subU1FDec 20 s0 60 s'
      ∧ (∀ r, r ∉ s1TripRegs → s'.regs r = s0.regs r)
      ∧ s'.regs "%rax" = (subFold (arr n A) (arr n B) n (acc, 0#64)).2
      ∧ AddMem SP RP AP BP n n A B
          (memGetDyn (subFold (arr n A) (arr n B) n (acc, 0#64)).1) saved s'.mem
      ∧ Keeps SP RP n s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun k s =>
    (∀ r, r ∉ s1TripRegs → s.regs r = s0.regs r) ∧ s.regs "%rdi" = BitVec.ofNat 64 k
      ∧ s.regs "%rbp" = BitVec.ofNat 64 (n - k)
      ∧ s.regs "%rax" = (subFold (arr n A) (arr n B) k (acc, 0#64)).2
      ∧ AddMem SP RP AP BP n k A B
          (memGetDyn (subFold (arr n A) (arr n B) k (acc, 0#64)).1) saved s.mem
      ∧ Keeps SP RP n s0.mem s.mem
  have hbody : ∀ k s, k < n → Inv k s → ∃ s', Reaches aMachine subU1FDec 20 s 59 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (k + 1 = n) ∧ Inv (k + 1) s' := by
    intro k s hk ⟨hf, hdi, hbp, hax, hm, hkp⟩
    have hc := subFold_snd_le (arr n A) (arr n B) acc k (by omega)
    obtain ⟨M', eax, edi, ebp, f', z', kp'⟩ := sub1F_trip hS hsv k hk _ _ hc s
      ((hf _ (by simp [s1TripRegs])).trans hrsp) hdi hax hm
    have hbp' : s.regs "%rbp" = BitVec.ofNat 64 (n - k - 1 + 1) := by
      rw [hbp]; congr 1; omega
    refine ⟨runBlockA s subU1FBody, reachF_body s, ?_, ?_, edi, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s subU1FBody).view.flagB (·.zf) = _
      rw [z', hbp', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [ebp, hbp', cnt_dec]; congr 1
    · rw [eax, subFold_succ]
    · rw [subFold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, hrdi, by simpa using hrbp, by simpa [subFold] using hrax,
      by simpa [subFold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, -, hax, hm, hkp⟩ :=
    reaches_doWhile aMachine subU1FDec 20 59 subU1FDec_59 Inv n hbody 0 s0 hn h0
  exact ⟨s', hr, hf, hax, hm, hkp⟩

/-! ## 4. The run of the program -/

/-- **`mpn_sub_n_u1_loop_owned` halts with the sub fold in `rp` and its borrow in `%rax`.**
    From an entry state with `rp`, `ap`, `bp`, `n` in `%rdi`, `%rsi`, `%rdx`, `%rcx` and the
    words separated (`AddSep`, frame base `%rsp - 64`), the machine runs the decoded program to
    its `ret` with the `n` words of `rp` holding the first component of `subFold` of the entry
    words from borrow `0`, `%rax` its borrow, `%rsp` and the callee-saved registers as at the
    entry, and the memory outside the frame bytes and the `n` words of `rp` as at the entry. -/
theorem sub1F_halts (s0 : AState) (n : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 n)
    (hS : AddSep (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      n) :
    ∃ s', Halts aMachine subU1FDec 0 s0 s'
      ∧ (∀ i, i < n → wordsOf s'.mem (s0.regs "%rdi") i
          = memGetDyn (subFold (arr n (wordsOf s0.mem (s0.regs "%rsi")))
              (arr n (wordsOf s0.mem (s0.regs "%rdx"))) n
              (arr n (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).1 i)
      ∧ s'.regs "%rax" = (subFold (arr n (wordsOf s0.mem (s0.regs "%rsi")))
              (arr n (wordsOf s0.mem (s0.regs "%rdx"))) n
              (arr n (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") n s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p2, p3, p4, pM, pz, pk⟩ := MpnAddBytesValue.pre_run s0 n hrcx hS
  rw [← subU1Pre_eq] at p1 p2 p3 p4 pM pz pk
  generalize hs1 : runBlockA s0 subU1Pre = s1 at p1 p2 p3 p4 pM pz pk
  have hr1 : Reaches aMachine subU1FDec 0 s0 19 s1 := hs1 ▸ reachF_pre s0
  have pM' := pM.congr (R' := memGetDyn (arr n (wordsOf s0.mem (s0.regs "%rdi"))))
    (fun i hi => (memGetDyn_arr _ _ i hi).symm)
  obtain ⟨s2, hr2, e2, e2ax, M2, K2⟩ : ∃ s2, Reaches aMachine subU1FDec 0 s0 60 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-64)
      ∧ s2.regs "%rax" = (subFold (arr n (wordsOf s0.mem (s0.regs "%rsi")))
              (arr n (wordsOf s0.mem (s0.regs "%rdx"))) n
              (arr n (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).2
      ∧ AddMem (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
          n n (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
          (memGetDyn (subFold (arr n (wordsOf s0.mem (s0.regs "%rsi")))
              (arr n (wordsOf s0.mem (s0.regs "%rdx"))) n
              (arr n (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).1) (savedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") n s0.mem s2.mem := by
    by_cases hn : n = 0
    · subst hn
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [subFold] using p3, ?_, pk⟩
      · rw [step_je aMachine subU1FDec 19 60 s1 subU1FDec_19]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        rw [pz]; simp
      · exact ⟨pM'.rp, pM'.ap, pM'.bp, pM'.saved, fun j _ hj => absurd hj (Nat.not_lt_zero _),
          fun j _ hj => absurd hj (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · have hstep : RInstrSemantics.step aMachine subU1FDec 19 s1 = some (.go 20 s1) := by
        rw [step_je aMachine subU1FDec 19 60 s1 subU1FDec_19]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 n = 0#64 := fun h =>
          hn ((ofNat_eq_zero_iff n (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, e2ax, M2, K2⟩ := sub1F_loop hS (savedOf_offs s0)
        (Nat.pos_of_ne_zero hn) _ s1 p1 p2 p4 p3 pM'
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-64) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, e2ax, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := MpnAddBytesValue.post_run s0 s2 _ e2 M2.saved
  rw [← subU1Post_eq] at q1 q2 q3 q4
  refine ⟨runBlockA s2 subU1Post, halts_of_reaches (hr2.trans (reachF_post s2)) subU1FDec_67, ?_,
    by rw [q3, e2ax], by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FBytesValue
