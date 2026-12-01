/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddBytesValue

@[expose] public section

set_option autoImplicit false

/-!
# `mpn_sub_n_u1_loop_owned` writes the difference and returns the borrow

The decoded program `MpnSubU1Shipped.subU1Dec` is run on the address machine `aMachine`. Its
prologue and epilogue are those of the linked `mpn_add_n_loop_owned`
(`MpnAddSubShipped.addPre`, `addPost`): the frame, the invariant `MpnAddBytesValue.AddMem`
and the separation `AddSep` are reused, with the borrow in `%rax`. One trip (`subU1Body`)
complements the `bp` limb, seeds the carry flag from the not-borrow `1 - %rax`, adds with `adc`
and returns the borrow `1 - carry`: it performs `MpnAddSubFrontDenote.subStep` (`sub1_trip`);
the loop performs the fold `subFold` (`sub1_loop`), for every limb count.

## Main results

* `sub_one`: the complement-add of a limb at the not-borrow is the sub step `subLimbW`.
* `sub1_trip`: one trip applies `subStep` to the output word and the borrow register.
* `sub1_loop`: the loop computes the fold `subFold` over the `n` limbs of `ap` and `bp`.
* `sub1_halts`: from every entry state with the words separated, the machine halts at the
  `ret` with `subFold` of the entry words in `rp` and its borrow in `%rax`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1BytesValue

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

/-! ## 1. The segments of the trip -/

/-- The complement of the `bp` limb: `%r9 := ~%r9`. -/
def sN1 : List (JInstr 64) :=
  [ .mov "%r10" (.imm 18446744073709551615), .mov "%r11" (.reg "%r9"), .xor_ "%r11" (.reg "%r10")
  , .mov "%r9" (.reg "%r11") ]

/-- The not-borrow `%r10 := 1 - %rax`. -/
def sB1 : List (JInstr 64) :=
  [ .mov "%r10" (.imm 1), .mov "%r11" (.reg "%r10"), .sub "%r11" (.reg "%rax")
  , .mov "%r10" (.reg "%r11") ]

/-- The carry seed from `%r10`: `CF := 0`, then `adcx` with `2^64 - 1`. -/
def sS1 : List (JInstr 64) :=
  [ .mov "%r11" (.imm 18446744073709551615), .mov "%r12" (.imm 0), .mov "%r13" (.reg "%r10")
  , .bt "%r12" (.imm 0), .adcx "%r13" (.reg "%r11") ]

/-- The borrow `%r8 := 1 - %r9`. -/
def sW1 : List (JInstr 64) :=
  [ .mov "%r8" (.imm 1), .mov "%r11" (.reg "%r8"), .sub "%r11" (.reg "%r9")
  , .mov "%r8" (.reg "%r11") ]

/-- The store, the borrow, the index and count steps, the invariant touches and the back-edge
    compare. -/
def sT1 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 56, .storeMemIdx "%r14" "%rsi" 8 (.reg "%r10")
  , .mov "%rax" (.reg "%r8"), .add "%rdi" (.imm 1), .sub "%rbp" (.imm 1)
  , .cmp "%rbp" (.reg "%rcx"), .cmp "%rbp" (.reg "%rdx"), .cmp "%rbp" (.reg "%rbx")
  , .cmp "%rbp" (.imm 0) ]

theorem subU1Body_eq :
    subU1Body = uI1 ++ uL1 ++ sN1 ++ sB1 ++ sS1 ++ uA "%r10" "%r8" "%r9" ++ uZ1 ++ sW1 ++ sT1 :=
  rfl

theorem subU1Pre_eq : subU1Pre = MpnAddSubShipped.addPre := rfl

theorem subU1Post_eq : subU1Post = MpnAddSubShipped.addPost := rfl

/-- **The complement-add is the sub step.** At the not-borrow `bw ^^^ 1` as the carry bit, the
    word of `adc x (~y)` is the difference word of `subLimbW x y bw` and `1 -` its carry word
    is the borrow word. -/
theorem sub_one (x y bw : BitVec 64) (hbw : bw.toNat ≤ 1) :
    (x86_ADC x (~~~y) (decide ((bw ^^^ 1#64).toNat = 1))).word = (subLimbW x y bw).1
    ∧ BitVec.ofNat 64 1 - cw (carryB x (~~~y) (decide ((bw ^^^ 1#64).toNat = 1)))
        = (subLimbW x y bw).2 := by
  have hcw : cw (decide ((bw ^^^ 1#64).toNat = 1)) = bw ^^^ 1#64 := cw_decide _ (xor_one_le bw hbw)
  obtain ⟨w0, -, k0⟩ := adc_limb x (~~~y) (decide ((bw ^^^ 1#64).toNat = 1))
  rw [hcw] at w0 k0
  refine ⟨w0, ?_⟩
  have hle : (cw (carryB x (~~~y) (decide ((bw ^^^ 1#64).toNat = 1)))).toNat ≤ 1 := by
    rw [cw_toNat]; split <;> omega
  rw [one_sub_eq_xor _ hle, ← k0]
  rfl

theorem sN1_run (sa : AState) :
    (runBlockA sa sN1).regs "%r9" = ~~~ sa.regs "%r9"
    ∧ (∀ r, r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r9" → (runBlockA sa sN1).regs r = sa.regs r)
    ∧ (runBlockA sa sN1).mem = sa.mem := by
  simp only [sN1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_xor, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · exact xor_allOnes _
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem sB1_run (sa : AState) :
    (runBlockA sa sB1).regs "%r10" = BitVec.ofNat 64 1 - sa.regs "%rax"
    ∧ (∀ r, r ≠ "%r10" → r ≠ "%r11" → (runBlockA sa sB1).regs r = sa.regs r)
    ∧ (runBlockA sa sB1).mem = sa.mem := by
  simp only [sB1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_sub, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · simp
  · intro r h1 h2
    simp [h1, h2]

theorem sS1_run (sa : AState) (c : BitVec 64) (hc : c.toNat ≤ 1) (h10 : sa.regs "%r10" = c) :
    cfOf (runBlockA sa sS1) = decide (c.toNat = 1)
    ∧ (∀ r, r ≠ "%r11" → r ≠ "%r12" → r ≠ "%r13" → (runBlockA sa sS1).regs r = sa.regs r)
    ∧ (runBlockA sa sS1).mem = sa.mem := by
  simp only [sS1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · simp only [cfOf, h10]
    rw [show (BitVec.ofNat 64 0).getLsbD 0 = false from rfl]
    simp only [Option.getD_some]
    rw [seed_cf c hc]
    rfl
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem sW1_run (sa : AState) :
    (runBlockA sa sW1).regs "%r8" = BitVec.ofNat 64 1 - sa.regs "%r9"
    ∧ (∀ r, r ≠ "%r8" → r ≠ "%r11" → (runBlockA sa sW1).regs r = sa.regs r)
    ∧ (runBlockA sa sW1).mem = sa.mem := by
  simp only [sW1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_sub, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · simp
  · intro r h1 h2
    simp [h1, h2]

/-- The tail: the store, the borrow, the index and count steps and the zero flag of the
    decremented count. -/
theorem sT1_run (sa : AState) (RP : BitVec 64)
    (hrp : read64 sa.mem (at' (sa.regs "%rsp") 56) = RP) :
    (runBlockA sa sT1).mem = write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%r10")
    ∧ (runBlockA sa sT1).regs "%rax" = sa.regs "%r8"
    ∧ (runBlockA sa sT1).regs "%rdi" = sa.regs "%rdi" + 1
    ∧ (runBlockA sa sT1).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%rax" → r ≠ "%rdi" → r ≠ "%rbp" →
        (runBlockA sa sT1).regs r = sa.regs r)
    ∧ (runBlockA sa sT1).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0) := by
  have hsplit : sT1 = sT1.dropLast ++ [.cmp "%rbp" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, sT1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_add_imm,
    eA_sub_imm, eA_loadMem, eA_storeMemIdx, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hrp]
  · simp
  · simp
  · simp
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]
  · simp

/-! ## 2. One trip -/

/-- The registers a trip writes. -/
def s1TripRegs : List String :=
  ["%rsi", "%r8", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%rax", "%rdi", "%rbp"]

/-- **One trip is `subStep`.** From a state at the head of trip `k < n` with the accumulator
    `acc` in the words of `rp` and the borrow `c ≤ 1` in `%rax`, `runBlockA` of the trip leaves
    the first component of `subStep (acc, c) k` in the words of `rp` and the second in `%rax`,
    moves the invariant to trip `k + 1`, steps the index and the count, writes no register
    outside `s1TripRegs`, and sets the zero flag exactly when the decremented count is zero. -/
theorem sub1_trip {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AddSep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ addOffs) (k : Nat) (hk : k < n)
    (acc : Fin n → BitVec 64) (c : BitVec 64) (hc : c.toNat ≤ 1) (sa : AState)
    (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = BitVec.ofNat 64 k)
    (hrax : sa.regs "%rax" = c)
    (hM : AddMem SP RP AP BP n k A B (memGetDyn acc) saved sa.mem) :
    AddMem SP RP AP BP n (k + 1) A B
        (memGetDyn (subStep (arr n A) (arr n B) (acc, c) k).1) saved (runBlockA sa subU1Body).mem
    ∧ (runBlockA sa subU1Body).regs "%rax" = (subStep (arr n A) (arr n B) (acc, c) k).2
    ∧ (runBlockA sa subU1Body).regs "%rdi" = BitVec.ofNat 64 (k + 1)
    ∧ (runBlockA sa subU1Body).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ∉ s1TripRegs → (runBlockA sa subU1Body).regs r = sa.regs r)
    ∧ (runBlockA sa subU1Body).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa subU1Body).mem := by
  rw [subU1Body_eq]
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
  obtain ⟨a0, aCf0, fA0, mA0⟩ := uA_run s5 "%r10" "%r8" "%r9" (by decide)
  generalize hs6 : runBlockA s5 (uA "%r10" "%r8" "%r9") = s6 at a0 aCf0 fA0 mA0
  have e5r8 : s5.regs "%r8" = A k := by
    rw [fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide), l8]
  have e5r9 : s5.regs "%r9" = ~~~ B k := by
    rw [fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide), n9]
  rw [e5r8, e5r9, sCf] at a0 aCf0
  -- carry-out word and borrow
  obtain ⟨z9, fZ, mZ⟩ := uZ1_run s6
  generalize hs7 : runBlockA s6 uZ1 = s7 at z9 fZ mZ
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

theorem subU1Dec_body : subU1Dec = (subU1Pre.map RInstr.op ++ [RInstr.jcc 4 60])
      ++ subU1Body.map RInstr.op ++ ([RInstr.jcc 5 20] ++ subU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [subU1Dec, List.append_assoc]

theorem subU1Dec_pre : subU1Dec = ([] : List RInstr) ++ subU1Pre.map RInstr.op
      ++ ([RInstr.jcc 4 60] ++ subU1Body.map RInstr.op ++ [RInstr.jcc 5 20]
        ++ subU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [subU1Dec, List.append_assoc, List.nil_append]

theorem subU1Dec_post : subU1Dec = (subU1Pre.map RInstr.op ++ [RInstr.jcc 4 60]
      ++ subU1Body.map RInstr.op ++ [RInstr.jcc 5 20]) ++ subU1Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [subU1Dec, List.append_assoc]

theorem reach_body (s : AState) : Reaches aMachine subU1Dec 20 s 59 (runBlockA s subU1Body) := by
  have h := reaches_ops aMachine (subU1Pre.map RInstr.op ++ [RInstr.jcc 4 60]) subU1Body
    ([RInstr.jcc 5 20] ++ subU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← subU1Dec_body] at h
  exact h

theorem reach_pre (s : AState) : Reaches aMachine subU1Dec 0 s 19 (runBlockA s subU1Pre) := by
  have h := reaches_ops aMachine [] subU1Pre
    ([RInstr.jcc 4 60] ++ subU1Body.map RInstr.op ++ [RInstr.jcc 5 20]
      ++ subU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← subU1Dec_pre] at h
  exact h

theorem reach_post (s : AState) : Reaches aMachine subU1Dec 60 s 67 (runBlockA s subU1Post) := by
  have h := reaches_ops aMachine (subU1Pre.map RInstr.op ++ [RInstr.jcc 4 60]
      ++ subU1Body.map RInstr.op ++ [RInstr.jcc 5 20]) subU1Post [RInstr.ret] s
  rw [aMachine_runBlock, ← subU1Dec_post] at h
  exact h

theorem subU1Dec_19 : subU1Dec[19]? = some (.jcc 4 60) := rfl
theorem subU1Dec_59 : subU1Dec[59]? = some (.jcc 5 20) := rfl
theorem subU1Dec_67 : subU1Dec[67]? = some .ret := rfl

/-- **The loop is the fold `subFold`.** From index `20` with the index `0`, the count `n > 0`
    and the borrow `0`, the machine reaches index `60` with the first component of
    `subFold (acc, 0) n` in the words of `rp`, its borrow in `%rax`, the invariant at trip `n`,
    and no register outside `s1TripRegs` written. -/
theorem sub1_loop {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AddSep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ addOffs) (hn : 0 < n) (acc : Fin n → BitVec 64) (s0 : AState)
    (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = BitVec.ofNat 64 0)
    (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 n) (hrax : s0.regs "%rax" = BitVec.ofNat 64 0)
    (hM : AddMem SP RP AP BP n 0 A B (memGetDyn acc) saved s0.mem) :
    ∃ s', Reaches aMachine subU1Dec 20 s0 60 s'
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
  have hbody : ∀ k s, k < n → Inv k s → ∃ s', Reaches aMachine subU1Dec 20 s 59 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (k + 1 = n) ∧ Inv (k + 1) s' := by
    intro k s hk ⟨hf, hdi, hbp, hax, hm, hkp⟩
    have hc := subFold_snd_le (arr n A) (arr n B) acc k (by omega)
    obtain ⟨M', eax, edi, ebp, f', z', kp'⟩ := sub1_trip hS hsv k hk _ _ hc s
      ((hf _ (by simp [s1TripRegs])).trans hrsp) hdi hax hm
    have hbp' : s.regs "%rbp" = BitVec.ofNat 64 (n - k - 1 + 1) := by
      rw [hbp]; congr 1; omega
    refine ⟨runBlockA s subU1Body, reach_body s, ?_, ?_, edi, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s subU1Body).view.flagB (·.zf) = _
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
    reaches_doWhile aMachine subU1Dec 20 59 subU1Dec_59 Inv n hbody 0 s0 hn h0
  exact ⟨s', hr, hf, hax, hm, hkp⟩

/-! ## 4. The run of the program -/

/-- **`mpn_sub_n_u1_loop_owned` halts with the sub fold in `rp` and its borrow in `%rax`.**
    From an entry state with `rp`, `ap`, `bp`, `n` in `%rdi`, `%rsi`, `%rdx`, `%rcx` and the
    words separated (`AddSep`, frame base `%rsp - 64`), the machine runs the decoded program to
    its `ret` with the `n` words of `rp` holding the first component of `subFold` of the entry
    words from borrow `0`, `%rax` its borrow, `%rsp` and the callee-saved registers as at the
    entry, and the memory outside the frame bytes and the `n` words of `rp` as at the entry. -/
theorem sub1_halts (s0 : AState) (n : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 n)
    (hS : AddSep (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      n) :
    ∃ s', Halts aMachine subU1Dec 0 s0 s'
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
  have hr1 : Reaches aMachine subU1Dec 0 s0 19 s1 := hs1 ▸ reach_pre s0
  have pM' := pM.congr (R' := memGetDyn (arr n (wordsOf s0.mem (s0.regs "%rdi"))))
    (fun i hi => (memGetDyn_arr _ _ i hi).symm)
  obtain ⟨s2, hr2, e2, e2ax, M2, K2⟩ : ∃ s2, Reaches aMachine subU1Dec 0 s0 60 s2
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
      · rw [step_je aMachine subU1Dec 19 60 s1 subU1Dec_19]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        rw [pz]; simp
      · exact ⟨pM'.rp, pM'.ap, pM'.bp, pM'.saved, fun j _ hj => absurd hj (Nat.not_lt_zero _),
          fun j _ hj => absurd hj (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · have hstep : RInstrSemantics.step aMachine subU1Dec 19 s1 = some (.go 20 s1) := by
        rw [step_je aMachine subU1Dec 19 60 s1 subU1Dec_19]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 n = 0#64 := fun h =>
          hn ((ofNat_eq_zero_iff n (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, e2ax, M2, K2⟩ := sub1_loop hS (savedOf_offs s0)
        (Nat.pos_of_ne_zero hn) _ s1 p1 p2 p4 p3 pM'
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-64) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, e2ax, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := MpnAddBytesValue.post_run s0 s2 _ e2 M2.saved
  rw [← subU1Post_eq] at q1 q2 q3 q4
  refine ⟨runBlockA s2 subU1Post, halts_of_reaches (hr2.trans (reach_post s2)) subU1Dec_67, ?_,
    by rw [q3, e2ax], by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1BytesValue
