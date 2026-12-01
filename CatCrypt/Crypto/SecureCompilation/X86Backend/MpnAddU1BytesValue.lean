/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddBytesValue

@[expose] public section

set_option autoImplicit false

/-!
# `mpn_add_n_u1_loop_owned` writes the sum and returns the carry

The decoded program `MpnAddU1Shipped.addU1Dec` is run on the address machine `aMachine`. Its
prologue and epilogue are those of the linked `mpn_add_n_loop_owned`
(`MpnAddSubShipped.addPre`, `addPost`): the frame, the invariant `MpnAddBytesValue.AddMem`
and the separation `AddSep` are reused. One trip (`addU1Body`) seeds the carry flag from the
carry word `%rax ≤ 1` (`adcx` with `2^64 - 1` at carry-in `0`), adds one limb with `adc` and
reads the carry-out word with `adc` of two zeros: it performs
`MpnAddSubFrontDenote.addStep` (`add1_trip`); the loop performs the fold `addFold`
(`add1_loop`), for every limb count.

## Main results

* `add1_trip`: one trip applies `addStep` to the output word and the carry register.
* `add1_loop`: the loop computes the fold `addFold` over the `n` limbs of `ap` and `bp`.
* `add1_halts`: from every entry state with the words separated, the machine halts at the
  `ret` with `addFold` of the entry words in `rp` and its carry in `%rax`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1BytesValue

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

/-! ## 1. The segments of the trip -/

/-- The index: `%rsi = %r8 = 1 · %rdi`. -/
def uI1 : List (JInstr 64) :=
  [ .mov "%rsi" (.imm 1), .mov "%r8" (.reg "%rdi"), .imul "%r8" (.reg "%rsi")
  , .mov "%rsi" (.reg "%r8") ]

/-- The two limb loads through the reloaded pointers. -/
def uL1 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 48, .loadMemIdx "%r8" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" (-8), .loadMemIdx "%r9" "%r14" "%rsi" 8 ]

/-- The carry seed: `CF := 0`, then `adcx` of the carry word with `2^64 - 1`. -/
def uS1 : List (JInstr 64) :=
  [ .mov "%r10" (.imm 18446744073709551615), .mov "%r11" (.imm 0), .mov "%r12" (.reg "%rax")
  , .bt "%r11" (.imm 0), .adcx "%r12" (.reg "%r10") ]

/-- The carry-out word: `adc` of two zeros. -/
def uZ1 : List (JInstr 64) :=
  [ .mov "%r8" (.imm 0), .mov "%r9" (.reg "%r8"), .adc "%r9" (.reg "%r8") ]

/-- The store, the carry, the index and count steps, the invariant touches and the back-edge
    compare. -/
def uT1 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 56, .storeMemIdx "%r14" "%rsi" 8 (.reg "%r10")
  , .mov "%rax" (.reg "%r9"), .add "%rdi" (.imm 1), .sub "%rbp" (.imm 1)
  , .cmp "%rbp" (.reg "%rcx"), .cmp "%rbp" (.reg "%rdx"), .cmp "%rbp" (.reg "%rbx")
  , .cmp "%rbp" (.imm 0) ]

theorem addU1Body_eq : addU1Body = uI1 ++ uL1 ++ uS1 ++ uA "%r10" "%r8" "%r9" ++ uZ1 ++ uT1 :=
  rfl

theorem addU1Pre_eq : addU1Pre = MpnAddSubShipped.addPre := rfl

theorem addU1Post_eq : addU1Post = MpnAddSubShipped.addPost := rfl

theorem uI1_run (sa : AState) (t : Nat) (hdi : sa.regs "%rdi" = BitVec.ofNat 64 t) :
    (runBlockA sa uI1).regs "%rsi" = BitVec.ofNat 64 t
    ∧ (∀ r, r ≠ "%rsi" → r ≠ "%r8" → (runBlockA sa uI1).regs r = sa.regs r)
    ∧ (runBlockA sa uI1).mem = sa.mem := by
  simp only [uI1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_imul, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [hdi]
    exact BitVec.mul_one _
  · intro r h1 h2
    simp [h1, h2]

theorem uL1_run (sa : AState) (AP BP : BitVec 64)
    (hap : read64 sa.mem (at' (sa.regs "%rsp") 48) = AP)
    (hbp : read64 sa.mem (at' (sa.regs "%rsp") (-8)) = BP) :
    (runBlockA sa uL1).regs "%r8" = read64 sa.mem (ix AP (sa.regs "%rsi"))
    ∧ (runBlockA sa uL1).regs "%r9" = read64 sa.mem (ix BP (sa.regs "%rsi"))
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r8" → r ≠ "%r9" → (runBlockA sa uL1).regs r = sa.regs r)
    ∧ (runBlockA sa uL1).mem = sa.mem := by
  simp only [uL1, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_loadMemIdx, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp [hap]
  · simp [hbp]
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem uS1_run (sa : AState) (c : BitVec 64) (hc : c.toNat ≤ 1) (hax : sa.regs "%rax" = c) :
    cfOf (runBlockA sa uS1) = decide (c.toNat = 1)
    ∧ (∀ r, r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r12" → (runBlockA sa uS1).regs r = sa.regs r)
    ∧ (runBlockA sa uS1).mem = sa.mem := by
  simp only [uS1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · simp only [cfOf, hax]
    rw [show (BitVec.ofNat 64 0).getLsbD 0 = false from rfl]
    simp only [Option.getD_some]
    rw [seed_cf c hc]
    rfl
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem uZ1_run (sa : AState) :
    (runBlockA sa uZ1).regs "%r9" = cw (cfOf sa)
    ∧ (∀ r, r ≠ "%r8" → r ≠ "%r9" → (runBlockA sa uZ1).regs r = sa.regs r)
    ∧ (runBlockA sa uZ1).mem = sa.mem := by
  simp only [uZ1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_adc, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero]
    rfl
  · intro r h1 h2
    simp [h1, h2]

/-- The tail: the store, the carry, the index and count steps and the zero flag of the
    decremented count. -/
theorem uT1_run (sa : AState) (RP : BitVec 64)
    (hrp : read64 sa.mem (at' (sa.regs "%rsp") 56) = RP) :
    (runBlockA sa uT1).mem = write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%r10")
    ∧ (runBlockA sa uT1).regs "%rax" = sa.regs "%r9"
    ∧ (runBlockA sa uT1).regs "%rdi" = sa.regs "%rdi" + 1
    ∧ (runBlockA sa uT1).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%rax" → r ≠ "%rdi" → r ≠ "%rbp" →
        (runBlockA sa uT1).regs r = sa.regs r)
    ∧ (runBlockA sa uT1).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0) := by
  have hsplit : uT1 = uT1.dropLast ++ [.cmp "%rbp" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, uT1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_add_imm,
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
def u1TripRegs : List String :=
  ["%rsi", "%r8", "%r9", "%r10", "%r11", "%r12", "%r14", "%rax", "%rdi", "%rbp"]

/-- **One trip is `addStep`.** From a state at the head of trip `k < n` with the accumulator
    `acc` in the words of `rp` and the carry `c ≤ 1` in `%rax`, `runBlockA` of the trip leaves
    the first component of `addStep (acc, c) k` in the words of `rp` and the second in `%rax`,
    moves the invariant to trip `k + 1`, steps the index and the count, writes no register
    outside `u1TripRegs`, and sets the zero flag exactly when the decremented count is zero. -/
theorem add1_trip {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AddSep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ addOffs) (k : Nat) (hk : k < n)
    (acc : Fin n → BitVec 64) (c : BitVec 64) (hc : c.toNat ≤ 1) (sa : AState)
    (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = BitVec.ofNat 64 k)
    (hrax : sa.regs "%rax" = c)
    (hM : AddMem SP RP AP BP n k A B (memGetDyn acc) saved sa.mem) :
    AddMem SP RP AP BP n (k + 1) A B
        (memGetDyn (addStep (arr n A) (arr n B) (acc, c) k).1) saved (runBlockA sa addU1Body).mem
    ∧ (runBlockA sa addU1Body).regs "%rax" = (addStep (arr n A) (arr n B) (acc, c) k).2
    ∧ (runBlockA sa addU1Body).regs "%rdi" = BitVec.ofNat 64 (k + 1)
    ∧ (runBlockA sa addU1Body).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ∉ u1TripRegs → (runBlockA sa addU1Body).regs r = sa.regs r)
    ∧ (runBlockA sa addU1Body).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa addU1Body).mem := by
  rw [addU1Body_eq]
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
  obtain ⟨a0, aCf0, fA0, mA0⟩ := uA_run s3 "%r10" "%r8" "%r9" (by decide)
  generalize hs4 : runBlockA s3 (uA "%r10" "%r8" "%r9") = s4 at a0 aCf0 fA0 mA0
  rw [fS _ (by decide) (by decide) (by decide), fS _ (by decide) (by decide) (by decide), l8,
    l9, sCf] at a0 aCf0
  -- carry-out word
  obtain ⟨z9, fZ, mZ⟩ := uZ1_run s4
  generalize hs5 : runBlockA s4 uZ1 = s5 at z9 fZ mZ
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

theorem addU1Dec_body : addU1Dec = (addU1Pre.map RInstr.op ++ [RInstr.jcc 4 48])
      ++ addU1Body.map RInstr.op ++ ([RInstr.jcc 5 20] ++ addU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [addU1Dec, List.append_assoc]

theorem addU1Dec_pre : addU1Dec = ([] : List RInstr) ++ addU1Pre.map RInstr.op
      ++ ([RInstr.jcc 4 48] ++ addU1Body.map RInstr.op ++ [RInstr.jcc 5 20]
        ++ addU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [addU1Dec, List.append_assoc, List.nil_append]

theorem addU1Dec_post : addU1Dec = (addU1Pre.map RInstr.op ++ [RInstr.jcc 4 48]
      ++ addU1Body.map RInstr.op ++ [RInstr.jcc 5 20]) ++ addU1Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [addU1Dec, List.append_assoc]

theorem reach_body (s : AState) : Reaches aMachine addU1Dec 20 s 47 (runBlockA s addU1Body) := by
  have h := reaches_ops aMachine (addU1Pre.map RInstr.op ++ [RInstr.jcc 4 48]) addU1Body
    ([RInstr.jcc 5 20] ++ addU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← addU1Dec_body] at h
  exact h

theorem reach_pre (s : AState) : Reaches aMachine addU1Dec 0 s 19 (runBlockA s addU1Pre) := by
  have h := reaches_ops aMachine [] addU1Pre
    ([RInstr.jcc 4 48] ++ addU1Body.map RInstr.op ++ [RInstr.jcc 5 20]
      ++ addU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← addU1Dec_pre] at h
  exact h

theorem reach_post (s : AState) : Reaches aMachine addU1Dec 48 s 55 (runBlockA s addU1Post) := by
  have h := reaches_ops aMachine (addU1Pre.map RInstr.op ++ [RInstr.jcc 4 48]
      ++ addU1Body.map RInstr.op ++ [RInstr.jcc 5 20]) addU1Post [RInstr.ret] s
  rw [aMachine_runBlock, ← addU1Dec_post] at h
  exact h

theorem addU1Dec_19 : addU1Dec[19]? = some (.jcc 4 48) := rfl
theorem addU1Dec_47 : addU1Dec[47]? = some (.jcc 5 20) := rfl
theorem addU1Dec_55 : addU1Dec[55]? = some .ret := rfl

/-- **The loop is the fold `addFold`.** From index `20` with the index `0`, the count `n > 0`
    and the carry `0`, the machine reaches index `48` with the first component of
    `addFold (acc, 0) n` in the words of `rp`, its carry in `%rax`, the invariant at trip `n`,
    and no register outside `u1TripRegs` written. -/
theorem add1_loop {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AddSep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ addOffs) (hn : 0 < n) (acc : Fin n → BitVec 64) (s0 : AState)
    (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = BitVec.ofNat 64 0)
    (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 n) (hrax : s0.regs "%rax" = BitVec.ofNat 64 0)
    (hM : AddMem SP RP AP BP n 0 A B (memGetDyn acc) saved s0.mem) :
    ∃ s', Reaches aMachine addU1Dec 20 s0 48 s'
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
  have hbody : ∀ k s, k < n → Inv k s → ∃ s', Reaches aMachine addU1Dec 20 s 47 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (k + 1 = n) ∧ Inv (k + 1) s' := by
    intro k s hk ⟨hf, hdi, hbp, hax, hm, hkp⟩
    have hc := addFold_snd_le (arr n A) (arr n B) acc k (by omega)
    obtain ⟨M', eax, edi, ebp, f', z', kp'⟩ := add1_trip hS hsv k hk _ _ hc s
      ((hf _ (by simp [u1TripRegs])).trans hrsp) hdi hax hm
    have hbp' : s.regs "%rbp" = BitVec.ofNat 64 (n - k - 1 + 1) := by
      rw [hbp]; congr 1; omega
    refine ⟨runBlockA s addU1Body, reach_body s, ?_, ?_, edi, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s addU1Body).view.flagB (·.zf) = _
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
    reaches_doWhile aMachine addU1Dec 20 47 addU1Dec_47 Inv n hbody 0 s0 hn h0
  exact ⟨s', hr, hf, hax, hm, hkp⟩

/-! ## 4. The run of the program -/

/-- **`mpn_add_n_u1_loop_owned` halts with the add fold in `rp` and its carry in `%rax`.**
    From an entry state with `rp`, `ap`, `bp`, `n` in `%rdi`, `%rsi`, `%rdx`, `%rcx` and the
    words separated (`AddSep`, frame base `%rsp - 64`), the machine runs the decoded program to
    its `ret` with the `n` words of `rp` holding the first component of `addFold` of the entry
    words from carry `0`, `%rax` its carry, `%rsp` and the callee-saved registers as at the
    entry, and the memory outside the frame bytes and the `n` words of `rp` as at the entry. -/
theorem add1_halts (s0 : AState) (n : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 n)
    (hS : AddSep (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      n) :
    ∃ s', Halts aMachine addU1Dec 0 s0 s'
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
  have hr1 : Reaches aMachine addU1Dec 0 s0 19 s1 := hs1 ▸ reach_pre s0
  have pM' := pM.congr (R' := memGetDyn (arr n (wordsOf s0.mem (s0.regs "%rdi"))))
    (fun i hi => (memGetDyn_arr _ _ i hi).symm)
  obtain ⟨s2, hr2, e2, e2ax, M2, K2⟩ : ∃ s2, Reaches aMachine addU1Dec 0 s0 48 s2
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
      · rw [step_je aMachine addU1Dec 19 48 s1 addU1Dec_19]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        rw [pz]; simp
      · exact ⟨pM'.rp, pM'.ap, pM'.bp, pM'.saved, fun j _ hj => absurd hj (Nat.not_lt_zero _),
          fun j _ hj => absurd hj (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · have hstep : RInstrSemantics.step aMachine addU1Dec 19 s1 = some (.go 20 s1) := by
        rw [step_je aMachine addU1Dec 19 48 s1 addU1Dec_19]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 n = 0#64 := fun h =>
          hn ((ofNat_eq_zero_iff n (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, e2ax, M2, K2⟩ := add1_loop hS (savedOf_offs s0)
        (Nat.pos_of_ne_zero hn) _ s1 p1 p2 p4 p3 pM'
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-64) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, e2ax, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := MpnAddBytesValue.post_run s0 s2 _ e2 M2.saved
  rw [← addU1Post_eq] at q1 q2 q3 q4
  refine ⟨runBlockA s2 addU1Post, halts_of_reaches (hr2.trans (reach_post s2)) addU1Dec_55, ?_,
    by rw [q3, e2ax], by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1BytesValue
