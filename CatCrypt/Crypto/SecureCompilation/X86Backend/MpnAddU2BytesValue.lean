/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnCarryIdiomsHand

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb-per-trip `mpn_add_n_u2_loop_owned` writes the sum and returns the carry

The decoded program `MpnAddU2Shipped.addU2Dec` is run on the address machine `aMachine`. One
trip (`addU2Body`, four straight segments) performs two steps `MpnAddSubFrontDenote.addStep`
on the output words and the carry register `%rax` (`u2_trip`): the carry word is turned into
the carry flag by `bt $0` of a zero and `adcx` with `2^64 - 1`, the two limbs are added by an
`adc` chain, and the carry flag is read back by `adc` of two zeros. The loop over `k` trips
performs the fold `addFold` over `2k` limbs (`u2_loop`); with the prologue and the epilogue
the machine halts at the `ret` with `addFold` of the entry words in `rp` and its carry in
`%rax` (`u2_halts`).

## The state of the loop

At the head of trip `t` the registers hold the frame base `%rsp = SP`, the trip index
`%rdi = t`, the count `%rbp = k - t` and the carry `%rax`; the frame words hold the pointers
(`rp` at `72`, `ap` at `64`, `bp` at `-8`) and the callee-saved registers at `16`–`56`
(`U2Mem.saved`); the words `2t ≤ j < 2k` of `ap` and `bp` are unchanged; the `2k` words of
`rp` hold the accumulator. Both limbs of a trip are loaded before either is stored, so `rp`
may coincide with `ap` or `bp` or lie below them.

## Main results

* `adc_limb`: the word and the carry flag of `adc` are the add step `addLimbW` of the limb.
* `u2_trip`: one trip applies two add steps to the output words and the carry register.
* `u2_loop`: the loop computes the fold `addFold` over the `2k` limbs of `ap` and `bp`.
* `u2_halts`: from every entry state with the words separated, the machine halts at the `ret`
  with `addFold` of the entry words in `rp` and its carry in `%rax`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue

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

/-! ## 1. The carry instructions -/

/-- The carry flag of a state as `adc`/`adcx` read it. -/
def cfOf (sa : AState) : Bool := (sa.flags.cf).getD false

/-- The word `1` or `0` of a carry bit. -/
def cw (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

theorem eA_bt0 (sa : AState) (d : String) :
    evalInstrA sa (.bt d (.imm 0))
      = ⟨sa.regs, { sa.flags with cf := some ((sa.regs d).getLsbD 0) }, sa.mem⟩ := by
  simp [evalInstrA, evalInstr, x86_BT, wbit, writeAddr, AState.view]

theorem eA_adcx (sa : AState) (d s : String) :
    evalInstrA sa (.adcx d (.reg s))
      = ⟨upd sa.regs d (x86_ADCX (sa.regs d) (sa.regs s) (cfOf sa)).2,
         { sa.flags with cf := (x86_ADCX (sa.regs d) (sa.regs s) (cfOf sa)).1 }, sa.mem⟩ := rfl

theorem eA_adc (sa : AState) (d s : String) :
    evalInstrA sa (.adc d (.reg s))
      = ⟨upd sa.regs d (x86_ADC (sa.regs d) (sa.regs s) (cfOf sa)).word,
         flA sa (.adc d (.reg s)), sa.mem⟩ := rfl

theorem flA_adc_cf (sa : AState) (d s : String) :
    (flA sa (.adc d (.reg s))).cf = (x86_ADC (sa.regs d) (sa.regs s) (cfOf sa)).cf := rfl

/-- The carry bit of `x + y + b`. -/
def carryB (x y : BitVec 64) (b : Bool) : Bool :=
  decide (2 ^ 64 ≤ x.toNat + y.toNat + (if b then 1 else 0))

theorem cw_toNat (b : Bool) : (cw b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

/-- **`adc` is the add step.** Its word is the sum word of `addLimbW` at the carry-in `cw b`,
    its carry flag is the carry bit, whose word is the carry word of `addLimbW`. -/
theorem adc_limb (x y : BitVec 64) (b : Bool) :
    (x86_ADC x y b).word = (addLimbW x y (cw b)).1
    ∧ (x86_ADC x y b).cf = some (carryB x y b)
    ∧ (addLimbW x y (cw b)).2 = cw (carryB x y b) := by
  have hc : (cw b).toNat ≤ 1 := by cases b <;> decide
  obtain ⟨hv, h1⟩ := MpnCarryIdiomsHand.addLimbW_val_hand x y (cw b) hc
  have hx := x.isLt
  have hy := y.isLt
  have hs := (addLimbW x y (cw b)).1.isLt
  rw [cw_toNat] at hv
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [x86_ADC, rflags_of_aluop, add_carry, BitVec.toNat_ofNat]
    generalize (addLimbW x y (cw b)).2.toNat = C at hv h1
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;> omega
  · simp only [x86_ADC, rflags_of_aluop, add_carry, wunsigned, BitVec.toNat_ofNat, carryB,
      Option.some.injEq]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_decide] <;> omega
  · apply BitVec.eq_of_toNat_eq
    rw [cw_toNat]
    simp only [carryB]
    generalize (addLimbW x y (cw b)).2.toNat = C at hv h1
    generalize (addLimbW x y (cw b)).1.toNat = S at hv hs
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl | rfl <;> simp <;> omega

/-- The seed: `adcx` of a carry word `c ≤ 1` with `2^64 - 1` at carry-in `0` sets the carry
    flag to `c = 1`. -/
theorem seed_cf (c : BitVec 64) (hc : c.toNat ≤ 1) :
    (x86_ADCX c (BitVec.ofNat 64 18446744073709551615) false).1 = some (decide (c.toNat = 1)) := by
  rw [show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 from rfl]
  simp only [x86_ADCX, waddcarry, BitVec.toNat_allOnes, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero, Option.some.injEq, decide_eq_decide]
  have : 2 ^ 64 - 1 + 1 = 2 ^ 64 := rfl
  omega

/-- The word of the seeded carry bit is the carry word. -/
theorem cw_decide (c : BitVec 64) (hc : c.toNat ≤ 1) : cw (decide (c.toNat = 1)) = c := by
  apply BitVec.eq_of_toNat_eq
  rw [cw_toNat]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h <;> simp [h]

/-- The carry-out word: `adc` of two zeros at carry-in `b` is `cw b`. -/
theorem adc_zero (b : Bool) : (x86_ADC (0#64) (0#64) b).word = cw b := by
  cases b <;> rfl

/-! ## 2. The segments of the trip -/

/-- The indices: `%rsi = 2 · %rdi`, `%r8 = 2 · %rdi + 1`. -/
def uI : List (JInstr 64) :=
  [ .mov "%rsi" (.imm 2), .mov "%r8" (.reg "%rdi"), .imul "%r8" (.reg "%rsi")
  , .mov "%rsi" (.reg "%r8"), .mov "%r8" (.imm 1), .mov "%r9" (.reg "%rsi")
  , .add "%r9" (.reg "%r8"), .mov "%r8" (.reg "%r9") ]

/-- The four limb loads through the reloaded pointers. -/
def uL : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 64, .loadMemIdx "%r9" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" (-8), .loadMemIdx "%r10" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" 64, .loadMemIdx "%r11" "%r14" "%r8" 8
  , .loadMem "%r14" "%rsp" (-8), .loadMemIdx "%r12" "%r14" "%r8" 8 ]

/-- The carry seed: `CF := 0`, then `adcx` of the carry word with `2^64 - 1`. -/
def uS : List (JInstr 64) :=
  [ .mov "%r13" (.imm 18446744073709551615), .mov "%rdx" (.imm 0), .mov "%rcx" (.reg "%rax")
  , .bt "%rdx" (.imm 0), .adcx "%rcx" (.reg "%r13") ]

/-- One limb of the chain: the copy of the first operand and the `adc`. -/
def uA (d a s : String) : List (JInstr 64) := [ .mov d (.reg a), .adc d (.reg s) ]

/-- The carry-out word: `adc` of two zeros. -/
def uZ : List (JInstr 64) :=
  [ .mov "%r10" (.imm 0), .mov "%r11" (.reg "%r10"), .adc "%r11" (.reg "%r10") ]

/-- The stores, the carry and the index and count steps, the invariant touches and the
    back-edge compare. -/
def uT : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 72, .storeMemIdx "%r14" "%rsi" 8 (.reg "%rdx")
  , .loadMem "%r14" "%rsp" 72, .storeMemIdx "%r14" "%r8" 8 (.reg "%rcx")
  , .mov "%rax" (.reg "%r11"), .add "%rdi" (.imm 1), .sub "%rbp" (.imm 1)
  , .cmpMem "%rbp" "%rsp" 0, .cmpMem "%rbp" "%rsp" 8, .cmp "%rbp" (.reg "%rbx")
  , .cmp "%rbp" (.imm 0) ]

theorem addU2Body_eq :
    addU2Body = uI ++ uL ++ uS ++ uA "%rdx" "%r9" "%r10" ++ uA "%rcx" "%r11" "%r12" ++ uZ ++ uT :=
  rfl

theorem two_mul_ofNat (t : Nat) :
    BitVec.ofNat 64 t * BitVec.ofNat 64 2 = BitVec.ofNat 64 (2 * t) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

theorem uI_run (sa : AState) (t : Nat) (hdi : sa.regs "%rdi" = BitVec.ofNat 64 t) :
    (runBlockA sa uI).regs "%rsi" = BitVec.ofNat 64 (2 * t)
    ∧ (runBlockA sa uI).regs "%r8" = BitVec.ofNat 64 (2 * t + 1)
    ∧ (∀ r, r ≠ "%rsi" → r ≠ "%r8" → r ≠ "%r9" → (runBlockA sa uI).regs r = sa.regs r)
    ∧ (runBlockA sa uI).mem = sa.mem := by
  simp only [uI, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_imul, eA_add,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · rw [hdi, two_mul_ofNat]
  · rw [hdi, two_mul_ofNat, BitVec.ofNat_add]
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem uL_run (sa : AState) (AP BP : BitVec 64)
    (hap : read64 sa.mem (at' (sa.regs "%rsp") 64) = AP)
    (hbp : read64 sa.mem (at' (sa.regs "%rsp") (-8)) = BP) :
    (runBlockA sa uL).regs "%r9" = read64 sa.mem (ix AP (sa.regs "%rsi"))
    ∧ (runBlockA sa uL).regs "%r10" = read64 sa.mem (ix BP (sa.regs "%rsi"))
    ∧ (runBlockA sa uL).regs "%r11" = read64 sa.mem (ix AP (sa.regs "%r8"))
    ∧ (runBlockA sa uL).regs "%r12" = read64 sa.mem (ix BP (sa.regs "%r8"))
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r12" →
        (runBlockA sa uL).regs r = sa.regs r)
    ∧ (runBlockA sa uL).mem = sa.mem := by
  simp only [uL, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_loadMemIdx, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · simp [hap]
  · simp [hbp]
  · simp [hap]
  · simp [hbp]
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem uS_run (sa : AState) (c : BitVec 64) (hc : c.toNat ≤ 1) (hax : sa.regs "%rax" = c) :
    cfOf (runBlockA sa uS) = decide (c.toNat = 1)
    ∧ (∀ r, r ≠ "%r13" → r ≠ "%rdx" → r ≠ "%rcx" → (runBlockA sa uS).regs r = sa.regs r)
    ∧ (runBlockA sa uS).mem = sa.mem := by
  simp only [uS, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · simp only [cfOf, hax]
    rw [show (BitVec.ofNat 64 0).getLsbD 0 = false from rfl]
    simp only [Option.getD_some]
    rw [seed_cf c hc]
    rfl
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem uA_run (sa : AState) (d a s : String) (hs : s ≠ d) :
    (runBlockA sa (uA d a s)).regs d = (x86_ADC (sa.regs a) (sa.regs s) (cfOf sa)).word
    ∧ cfOf (runBlockA sa (uA d a s)) = carryB (sa.regs a) (sa.regs s) (cfOf sa)
    ∧ (∀ r, r ≠ d → (runBlockA sa (uA d a s)).regs r = sa.regs r)
    ∧ (runBlockA sa (uA d a s)).mem = sa.mem := by
  simp only [uA, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_adc, upd_apply, ↓reduceIte, hs]
  refine ⟨?_, ?_, ?_, trivial⟩
  · rfl
  · show ((flA _ (.adc d (.reg s))).cf).getD false = _
    rw [flA_adc_cf]
    simp only [upd_apply, ↓reduceIte, hs]
    rw [(adc_limb (sa.regs a) (sa.regs s) (cfOf ⟨upd sa.regs d (sa.regs a), sa.flags, sa.mem⟩)).2.1]
    rfl
  · intro r hr
    simp [hr]

theorem uZ_run (sa : AState) :
    (runBlockA sa uZ).regs "%r11" = cw (cfOf sa)
    ∧ (∀ r, r ≠ "%r10" → r ≠ "%r11" → (runBlockA sa uZ).regs r = sa.regs r)
    ∧ (runBlockA sa uZ).mem = sa.mem := by
  simp only [uZ, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_adc, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero]
    rfl
  · intro r h1 h2
    simp [h1, h2]

/-- The tail: the two stores (the second pointer reload reads the frame word the first store
    leaves), the carry, the index and count steps and the zero flag of the decremented
    count. -/
theorem uT_run (sa : AState) (RP : BitVec 64)
    (hrp : read64 sa.mem (at' (sa.regs "%rsp") 72) = RP)
    (hrp' : read64 (write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%rdx"))
      (at' (sa.regs "%rsp") 72) = RP) :
    (runBlockA sa uT).mem = write64 (write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%rdx"))
      (ix RP (sa.regs "%r8")) (sa.regs "%rcx")
    ∧ (runBlockA sa uT).regs "%rax" = sa.regs "%r11"
    ∧ (runBlockA sa uT).regs "%rdi" = sa.regs "%rdi" + 1
    ∧ (runBlockA sa uT).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%rax" → r ≠ "%rdi" → r ≠ "%rbp" →
        (runBlockA sa uT).regs r = sa.regs r)
    ∧ (runBlockA sa uT).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0) := by
  have hsplit : uT = uT.dropLast ++ [.cmp "%rbp" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, uT, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_add_imm,
    eA_sub_imm, eA_loadMem, eA_storeMemIdx, eA_cmp, eA_cmpMem, upd_apply, String.reduceEq,
    ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hrp, hrp']
  · simp
  · simp
  · simp
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]
  · simp

/-! ## 3. Separation and the memory invariant -/

/-- The frame words of the function, by offset from the frame base. -/
def u2Offs : List Int := [-16, -8, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72]

/-- **Word-level separation**, as `MpnSubBytesValue.SubSep` over the frame words `u2Offs`. -/
structure U2Sep (SP RP AP BP : BitVec 64) (n : Nat) : Prop where
  rr : ∀ i j, i < n → j < n → i ≠ j →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix RP (BitVec.ofNat 64 j))
  rs : ∀ i, i < n → ∀ o ∈ u2Offs, Disjoint8 (ix RP (BitVec.ofNat 64 i)) (at' SP o)
  ra : ∀ i j, i < j → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix AP (BitVec.ofNat 64 j))
  rb : ∀ i j, i < j → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix BP (BitVec.ofNat 64 j))
  as : ∀ j, j < n → ∀ o ∈ u2Offs, Disjoint8 (ix AP (BitVec.ofNat 64 j)) (at' SP o)
  bs : ∀ j, j < n → ∀ o ∈ u2Offs, Disjoint8 (ix BP (BitVec.ofNat 64 j)) (at' SP o)
  bound : n < 2 ^ 64
  fr : ∀ o ∈ u2Offs, ∀ x, InRange8 (at' SP o) x → InFrB SP x

/-- **The memory invariant at limb `k`.** The pointer words of the frame, the words `saved`,
    the words `k ≤ j < n` of `ap` and `bp`, and the accumulator `R` in the `n` words of
    `rp`. -/
structure U2Mem (SP RP AP BP : BitVec 64) (n k : Nat) (A B R : Nat → BitVec 64)
    (saved : List (Int × BitVec 64)) (m : AMem) : Prop where
  rp : read64 m (at' SP 72) = RP
  ap : read64 m (at' SP 64) = AP
  bp : read64 m (at' SP (-8)) = BP
  saved : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2
  apw : ∀ j, k ≤ j → j < n → read64 m (ix AP (BitVec.ofNat 64 j)) = A j
  bpw : ∀ j, k ≤ j → j < n → read64 m (ix BP (BitVec.ofNat 64 j)) = B j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

/-- A store to word `k` of `rp` moves the invariant to limb `k + 1` with the accumulator
    updated at `k`. -/
theorem U2Mem.out {SP RP AP BP : BitVec 64} {n k : Nat} {A B R : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : U2Sep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ u2Offs) {m : AMem} (h : U2Mem SP RP AP BP n k A B R saved m)
    (hk : k < n) (v : BitVec 64) :
    U2Mem SP RP AP BP n (k + 1) A B (fun i => if i = k then v else R i) saved
      (write64 m (ix RP (BitVec.ofNat 64 k)) v) := by
  have far : ∀ a ∈ u2Offs, read64 (write64 m (ix RP (BitVec.ofNat 64 k)) v) (at' SP a)
      = read64 m (at' SP a) :=
    fun a ha => read64_write64_of_disjoint _ _ _ _ (hS.rs k hk a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 72 (by decide)]; exact h.rp
  · rw [far 64 (by decide)]; exact h.ap
  · rw [far (-8) (by decide)]; exact h.bp
  · intro e he; rw [far e.1 (hsv e he)]; exact h.saved e he
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.ra k j (by omega) hjn)]
    exact h.apw j (by omega) hjn
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rb k j (by omega) hjn)]
    exact h.bpw j (by omega) hjn
  · intro i hi
    by_cases hik : i = k
    · subst hik; simp [read64_write64_same]
    · rw [read64_write64_of_disjoint _ _ _ _ (hS.rr k i hk hi (Ne.symm hik))]
      simp [hik, h.rpw i hi]

theorem U2Mem.congr {SP RP AP BP : BitVec 64} {n k : Nat} {A B R R' : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} {m : AMem} (h : U2Mem SP RP AP BP n k A B R saved m)
    (hR : ∀ i, i < n → R i = R' i) : U2Mem SP RP AP BP n k A B R' saved m :=
  ⟨h.rp, h.ap, h.bp, h.saved, h.apw, h.bpw, fun i hi => (h.rpw i hi).trans (hR i hi)⟩

theorem keeps_slot {SP RP AP BP : BitVec 64} {n : Nat} (hS : U2Sep SP RP AP BP n)
    {m m' : AMem} (o : Int) (ho : o ∈ u2Offs) (v : BitVec 64) (h : Keeps SP RP n m m') :
    Keeps SP RP n m (write64 m' (at' SP o) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => a (hS.fr o ho x hr))]; exact h x a b

/-! ## 4. One trip -/

/-- The registers a trip writes. -/
def u2TripRegs : List String :=
  ["%rsi", "%r8", "%r9", "%r10", "%r11", "%r12", "%r13", "%rdx", "%rcx", "%r14", "%rax", "%rdi",
    "%rbp"]

/-- The carry of an add step is at most `1` when its carry-in is. -/
theorem addStep_snd_le {NA NB NR : Nat} (ap : Fin NA → BitVec 64) (bp : Fin NB → BitVec 64)
    (st : (Fin NR → BitVec 64) × BitVec 64) (t : Nat) (h : st.2.toNat ≤ 1) :
    (addStep ap bp st t).2.toNat ≤ 1 :=
  (MpnCarryIdiomsHand.addLimbW_val_hand _ _ _ h).2

/-- **One trip is two add steps.** From a state at the head of trip `t` with `2t + 2 ≤ n`,
    the accumulator `acc` in the words of `rp` and the carry `c ≤ 1` in `%rax`, `runBlockA` of
    the trip leaves the first component of the add steps at limbs `2t` and `2t + 1` in the
    words of `rp` and the second in `%rax`, moves the invariant to limb `2t + 2`, steps the
    trip index and the count, writes no register outside `u2TripRegs`, and sets the zero flag
    exactly when the decremented count is zero. -/
theorem u2_trip {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : U2Sep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ u2Offs) (t : Nat) (ht : 2 * t + 2 ≤ n)
    (acc : Fin n → BitVec 64) (c : BitVec 64) (hc : c.toNat ≤ 1) (sa : AState)
    (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = BitVec.ofNat 64 t)
    (hrax : sa.regs "%rax" = c)
    (hM : U2Mem SP RP AP BP n (2 * t) A B (memGetDyn acc) saved sa.mem) :
    U2Mem SP RP AP BP n (2 * t + 2) A B
        (memGetDyn (addStep (arr n A) (arr n B)
          (addStep (arr n A) (arr n B) (acc, c) (2 * t)) (2 * t + 1)).1) saved
        (runBlockA sa addU2Body).mem
    ∧ (runBlockA sa addU2Body).regs "%rax" = (addStep (arr n A) (arr n B)
          (addStep (arr n A) (arr n B) (acc, c) (2 * t)) (2 * t + 1)).2
    ∧ (runBlockA sa addU2Body).regs "%rdi" = BitVec.ofNat 64 (t + 1)
    ∧ (runBlockA sa addU2Body).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ∉ u2TripRegs → (runBlockA sa addU2Body).regs r = sa.regs r)
    ∧ (runBlockA sa addU2Body).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa addU2Body).mem := by
  have h0 : 2 * t < n := by omega
  have h1 : 2 * t + 1 < n := by omega
  rw [addU2Body_eq]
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
  obtain ⟨a0, aCf0, fA0, mA0⟩ := uA_run s3 "%rdx" "%r9" "%r10" (by decide)
  generalize hs4 : runBlockA s3 (uA "%rdx" "%r9" "%r10") = s4 at a0 aCf0 fA0 mA0
  rw [fS _ (by decide) (by decide) (by decide), fS _ (by decide) (by decide) (by decide), l9,
    l10, sCf] at a0 aCf0
  -- limb 1
  obtain ⟨a1, aCf1, fA1, mA1⟩ := uA_run s4 "%rcx" "%r11" "%r12" (by decide)
  generalize hs5 : runBlockA s4 (uA "%rcx" "%r11" "%r12") = s5 at a1 aCf1 fA1 mA1
  rw [fA0 _ (by decide), fA0 _ (by decide), fS _ (by decide) (by decide) (by decide),
    fS _ (by decide) (by decide) (by decide), l11, l12, aCf0] at a1 aCf1
  -- carry-out word
  obtain ⟨z11, fZ, mZ⟩ := uZ_run s5
  generalize hs6 : runBlockA s5 uZ = s6 at z11 fZ mZ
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

/-! ## 5. The loop -/

theorem addU2Dec_body : addU2Dec = (addU2Pre.map RInstr.op ++ [RInstr.jcc 4 63])
      ++ addU2Body.map RInstr.op ++ ([RInstr.jcc 5 23] ++ addU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [addU2Dec, List.append_assoc]

theorem addU2Dec_pre : addU2Dec = ([] : List RInstr) ++ addU2Pre.map RInstr.op
      ++ ([RInstr.jcc 4 63] ++ addU2Body.map RInstr.op ++ [RInstr.jcc 5 23]
        ++ addU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [addU2Dec, List.append_assoc, List.nil_append]

theorem addU2Dec_post : addU2Dec = (addU2Pre.map RInstr.op ++ [RInstr.jcc 4 63]
      ++ addU2Body.map RInstr.op ++ [RInstr.jcc 5 23]) ++ addU2Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [addU2Dec, List.append_assoc]

/-- From index `23`, a trip runs as `runBlockA` to the back edge at `62`. -/
theorem reach_body (s : AState) : Reaches aMachine addU2Dec 23 s 62 (runBlockA s addU2Body) := by
  have h := reaches_ops aMachine (addU2Pre.map RInstr.op ++ [RInstr.jcc 4 63]) addU2Body
    ([RInstr.jcc 5 23] ++ addU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← addU2Dec_body] at h
  exact h

theorem reach_pre (s : AState) : Reaches aMachine addU2Dec 0 s 22 (runBlockA s addU2Pre) := by
  have h := reaches_ops aMachine [] addU2Pre
    ([RInstr.jcc 4 63] ++ addU2Body.map RInstr.op ++ [RInstr.jcc 5 23]
      ++ addU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← addU2Dec_pre] at h
  exact h

theorem reach_post (s : AState) : Reaches aMachine addU2Dec 63 s 70 (runBlockA s addU2Post) := by
  have h := reaches_ops aMachine (addU2Pre.map RInstr.op ++ [RInstr.jcc 4 63]
      ++ addU2Body.map RInstr.op ++ [RInstr.jcc 5 23]) addU2Post [RInstr.ret] s
  rw [aMachine_runBlock, ← addU2Dec_post] at h
  exact h

theorem addU2Dec_22 : addU2Dec[22]? = some (.jcc 4 63) := rfl
theorem addU2Dec_62 : addU2Dec[62]? = some (.jcc 5 23) := rfl
theorem addU2Dec_70 : addU2Dec[70]? = some .ret := rfl

/-- The carry of the add fold is at most `1`. -/
theorem addFold_snd_le {NA NB NR : Nat} (ap : Fin NA → BitVec 64) (bp : Fin NB → BitVec 64)
    (o : Fin NR → BitVec 64) (j : Nat) (hj : j ≤ NR) : (addFold ap bp j (o, 0#64)).2.toNat ≤ 1 :=
  (MpnCarryIdiomsHand.addFold_val_hand ap bp o 0#64 (by decide) j hj).2

/-- **The loop is the fold `addFold` over `2k` limbs.** From index `23` with the trip index
    `0`, the count `k > 0` and the carry `0`, the machine reaches index `63` with the first
    component of `addFold (acc, 0) (2k)` in the words of `rp`, its carry in `%rax`, the invariant
    at limb `2k`, and no register outside `u2TripRegs` written. -/
theorem u2_loop {SP RP AP BP : BitVec 64} {k : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : U2Sep SP RP AP BP (2 * k))
    (hsv : ∀ e ∈ saved, e.1 ∈ u2Offs) (hk : 0 < k) (acc : Fin (2 * k) → BitVec 64)
    (s0 : AState) (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = BitVec.ofNat 64 0)
    (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 k) (hrax : s0.regs "%rax" = BitVec.ofNat 64 0)
    (hM : U2Mem SP RP AP BP (2 * k) 0 A B (memGetDyn acc) saved s0.mem) :
    ∃ s', Reaches aMachine addU2Dec 23 s0 63 s'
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
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine addU2Dec 23 s 62 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, hdi, hbp, hax, hm, hkp⟩
    have hc := addFold_snd_le (arr (2 * k) A) (arr (2 * k) B) acc (2 * t) (by omega)
    obtain ⟨M', eax, edi, ebp, f', z', kp'⟩ := u2_trip hS hsv t (by omega) _ _ hc s
      ((hf _ (by simp [u2TripRegs])).trans hrsp) hdi hax hm
    have h2 : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
    have hbp' : s.regs "%rbp" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [hbp]; congr 1; omega
    refine ⟨runBlockA s addU2Body, reach_body s, ?_, ?_, edi, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s addU2Body).view.flagB (·.zf) = _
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
    reaches_doWhile aMachine addU2Dec 23 62 addU2Dec_62 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hax, hm, hkp⟩

/-! ## 6. Prologue and epilogue -/

open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubBytesValue (savedOf ArrOK at'_at')

theorem savedOf_u2Offs (s0 : AState) : ∀ e ∈ savedOf s0, e.1 ∈ u2Offs := by
  intro e he
  simp only [savedOf, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [u2Offs]

theorem arrOK_slot {SP RP AP BP : BitVec 64} {n : Nat} {A B R : Nat → BitVec 64} {m : AMem}
    (hS : U2Sep SP RP AP BP n) (o : Int) (ho : o ∈ u2Offs) (v : BitVec 64)
    (h : ArrOK RP AP BP n A B R m) : ArrOK RP AP BP n A B R (write64 m (at' SP o) v) where
  apw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.as j hj o ho).symm]; exact h.apw j hj
  bpw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.bs j hj o ho).symm]; exact h.bpw j hj
  rpw i hi := by rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o ho).symm]; exact h.rpw i hi

/-- **The prologue.** From the entry state, the frame base is `%rsp - 80`, `%rdi` and `%rax`
    are `0`, `%rbp` holds the block count `k`, the invariant at limb `0` holds with the entry
    words of `ap`, `bp`, `rp` and the callee-saved registers saved, and the zero flag says
    whether `k = 0`. -/
theorem pre_run (s0 : AState) (n k : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hS : U2Sep (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      n) :
    (runBlockA s0 addU2Pre).regs "%rsp" = at' (s0.regs "%rsp") (-80)
    ∧ (runBlockA s0 addU2Pre).regs "%rdi" = BitVec.ofNat 64 0
    ∧ (runBlockA s0 addU2Pre).regs "%rax" = BitVec.ofNat 64 0
    ∧ (runBlockA s0 addU2Pre).regs "%rbp" = BitVec.ofNat 64 k
    ∧ U2Mem (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n 0
        (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
        (wordsOf s0.mem (s0.regs "%rdi")) (savedOf s0) (runBlockA s0 addU2Pre).mem
    ∧ (runBlockA s0 addU2Pre).view.flagB (·.zf) = decide (BitVec.ofNat 64 k = 0)
    ∧ Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") n s0.mem (runBlockA s0 addU2Pre).mem := by
  have arr0 : ArrOK (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n
      (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
      (wordsOf s0.mem (s0.regs "%rdi")) s0.mem :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hA : ArrOK (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n
      (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
      (wordsOf s0.mem (s0.regs "%rdi")) (runBlockA s0 addU2Pre).mem ∧
      Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") n s0.mem (runBlockA s0 addU2Pre).mem := by
    simp only [addU2Pre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_lea_self,
      eA_loadMem, eA_storeMem, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
    generalize at' (s0.regs "%rsp") (-80) = SP at hS ⊢
    constructor
    · iterate 12 refine arrOK_slot hS _ (by decide) _ ?_
      exact arr0
    · iterate 12 refine keeps_slot hS _ (by decide) _ ?_
      exact Keeps.refl _
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, fun j _ hj => hA.1.apw j hj,
    fun j _ hj => hA.1.bpw j hj, fun i hi => hA.1.rpw i hi⟩, ?_, hA.2⟩
  all_goals
    have hsplit : addU2Pre = addU2Pre.dropLast ++ [.cmp "%rbp" (.imm 0)] := rfl
    rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil]
  all_goals try rw [cmp0_zf]
  all_goals
    simp only [List.dropLast, addU2Pre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm,
      eA_lea_self, eA_loadMem, eA_storeMem, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
  all_goals generalize at' (s0.regs "%rsp") (-80) = SP at hS ⊢
  all_goals first
    | (simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte, hrcx]; done)
    | (intro e he
       simp only [savedOf, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte])

/-- **The epilogue.** The callee-saved registers are reloaded from their frame words and the
    frame is released; `%rax` and the memory are unchanged. -/
theorem post_run (s0 s : AState) (SP : BitVec 64) (hrsp : s.regs "%rsp" = SP)
    (hsv : ∀ e ∈ savedOf s0, read64 s.mem (at' SP e.1) = e.2) :
    (runBlockA s addU2Post).regs "%rsp" = at' SP 80
    ∧ (∀ R ∈ calleeSavedL, (runBlockA s addU2Post).regs R = s0.regs R)
    ∧ (runBlockA s addU2Post).regs "%rax" = s.regs "%rax"
    ∧ (runBlockA s addU2Post).mem = s.mem := by
  simp only [addU2Post, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_lea_self, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨by rw [hrsp], ?_, trivial, trivial⟩
  intro R hR
  simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
  have h := fun o v (h : (o, v) ∈ savedOf s0) => hsv (o, v) h
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [String.reduceEq, ↓reduceIte] <;>
    rw [hrsp] <;> exact h _ _ (by simp [savedOf])

/-! ## 7. The run of the program -/

/-- **`mpn_add_n_u2_loop_owned` halts with the add fold in `rp` and its carry in `%rax`.**
    From an entry state with `rp`, `ap`, `bp` and the block count `k` in `%rdi`, `%rsi`,
    `%rdx`, `%rcx` and the `2k` words separated (`U2Sep`, frame base `%rsp - 80`), the machine
    runs the decoded program to its `ret` with the `2k` words of `rp` holding the first
    component of `addFold` of the entry words from carry `0`, `%rax` its carry, `%rsp` and the
    callee-saved registers as at the entry, and the memory outside the frame bytes and the `2k`
    words of `rp` as at the entry. -/
theorem u2_halts (s0 : AState) (k : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hS : U2Sep (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      (2 * k)) :
    ∃ s', Halts aMachine addU2Dec 0 s0 s'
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
  have hr1 : Reaches aMachine addU2Dec 0 s0 22 s1 := hs1 ▸ reach_pre s0
  have pM' := pM.congr (R' := memGetDyn (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi"))))
    (fun i hi => (memGetDyn_arr _ _ i hi).symm)
  obtain ⟨s2, hr2, e2, e2ax, M2, K2⟩ : ∃ s2, Reaches aMachine addU2Dec 0 s0 63 s2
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
      · rw [step_je aMachine addU2Dec 22 63 s1 addU2Dec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        rw [pz]; simp
      · exact ⟨pM'.rp, pM'.ap, pM'.bp, pM'.saved, fun j _ hj => absurd hj (by omega),
          fun j _ hj => absurd hj (by omega), fun i hi => absurd hi (by omega)⟩
    · have hstep : RInstrSemantics.step aMachine addU2Dec 22 s1 = some (.go 23 s1) := by
        rw [step_je aMachine addU2Dec 22 63 s1 addU2Dec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, e2ax, M2, K2⟩ := u2_loop hS (savedOf_u2Offs s0)
        (Nat.pos_of_ne_zero hk) _ s1 p1 p2 p4 p3 pM'
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-80) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, e2ax, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := post_run s0 s2 _ e2 M2.saved
  refine ⟨runBlockA s2 addU2Post, halts_of_reaches (hr2.trans (reach_post s2)) addU2Dec_70, ?_,
    by rw [q3, e2ax], by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
