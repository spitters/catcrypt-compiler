/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb-per-trip `mpn_sub_n_u2_loop_owned` writes the difference and returns the borrow

The decoded program `MpnSubU2Shipped.subU2Dec` is run on the address machine `aMachine`. One
trip (`subU2Body`) performs two steps `MpnAddSubFrontDenote.subStep` on the output words and
the borrow, which the program keeps in the frame word `24`: the two `bp` limbs are complemented
by `xor` with `2^64 - 1`, the not-borrow `1 - bw` is turned into the carry flag as in the add
trip (`MpnAddU2BytesValue`), the two limbs are added to the complements by an `adc` chain, and
the borrow-out is `1` minus the carry flag read back (`s2_trip`). The loop over `k` trips
performs the fold `subFold` over `2k` limbs (`s2_loop`); with the prologue and the epilogue,
which loads the borrow into `%rax`, the machine halts at the `ret` (`s2_halts`).

## The state of the loop

At the head of trip `t` the registers hold the frame base `%rsp = SP`, the trip index
`%rdi = t` and the count `%rbp = k - t`; the frame words hold the pointers (`rp` at `88`, `ap`
at `80`, `bp` at `-8`), the borrow at `24` and the callee-saved registers at `32`–`72`; the
words `2t ≤ j < 2k` of `ap` and `bp` are unchanged; the `2k` words of `rp` hold the
accumulator.

## Main results

* `s2_trip`: one trip applies two sub steps to the output words and the borrow word.
* `s2_loop`: the loop computes the fold `subFold` over the `2k` limbs of `ap` and `bp`.
* `s2_halts`: from every entry state with the words separated, the machine halts at the `ret`
  with `subFold` of the entry words in `rp` and its borrow in `%rax`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2BytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw eA_bt0 eA_adcx eA_adc flA_adc_cf carryB cw_toNat adc_limb seed_cf cw_decide adc_zero
   uI uI_run uA uA_run)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_xor eA_add eA_add_imm eA_sub eA_sub_imm
   eA_imul eA_cmp eA_cmpMem xor_allOnes eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx
   cmp0_zf rd_at_ne rd_at_same)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr memGetDyn_arr cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect (memGetDyn memSetDyn memGetDyn_memSetDyn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubFrontDenote
  (addLimbW subLimbW subStep subFold subFold_succ)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

/-! ## 1. The segments of the trip -/

theorem eA_storeMem_imm (sa : AState) (b : String) (o : Int) (v : Nat) :
    evalInstrA sa (.storeMem b o (.imm v))
      = ⟨sa.regs, sa.flags, write64 sa.mem (at' (sa.regs b) o) (BitVec.ofNat 64 v)⟩ := rfl

/-- `1 - bw` is `bw ^^^ 1` on a `{0, 1}` word. -/
theorem one_sub_eq_xor (bw : BitVec 64) (h : bw.toNat ≤ 1) :
    BitVec.ofNat 64 1 - bw = bw ^^^ 1#64 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [show bw = 0#64 from BitVec.eq_of_toNat_eq (by simpa using h0)]; rfl
  · rw [show bw = 1#64 from BitVec.eq_of_toNat_eq (by simpa using h1)]; rfl

theorem xor_one_le (bw : BitVec 64) (h : bw.toNat ≤ 1) : (bw ^^^ 1#64).toNat ≤ 1 := by
  rw [MpnAddSubFrontDenote.xor_one_toNat bw h]; omega

theorem xor_one_xor_one (c : BitVec 64) : (c ^^^ 1#64) ^^^ 1#64 = c := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- The four limb loads through the reloaded pointers at `80` and `-8`. -/
def sL : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 80, .loadMemIdx "%r9" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" (-8), .loadMemIdx "%r10" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" 80, .loadMemIdx "%r11" "%r14" "%r8" 8
  , .loadMem "%r14" "%rsp" (-8), .loadMemIdx "%r12" "%r14" "%r8" 8 ]

/-- The complements of the two `bp` limbs: `%r10 := ~%r10`, `%rax := ~%r12`. -/
def sN : List (JInstr 64) :=
  [ .mov "%r13" (.imm 18446744073709551615), .mov "%rax" (.reg "%r10"), .xor_ "%rax" (.reg "%r13")
  , .mov "%r10" (.reg "%rax"), .mov "%rax" (.imm 18446744073709551615), .mov "%r13" (.reg "%r12")
  , .xor_ "%r13" (.reg "%rax"), .mov "%rax" (.reg "%r13") ]

/-- The not-borrow `%r12 := 1 - [24]`. -/
def sB : List (JInstr 64) :=
  [ .mov "%r12" (.imm 1), .mov "%r13" (.reg "%r12"), .loadMem "%r15" "%rsp" 24
  , .sub "%r13" (.reg "%r15"), .mov "%r12" (.reg "%r13") ]

/-- The carry seed from `%r12`. -/
def sS : List (JInstr 64) :=
  [ .mov "%r13" (.imm 18446744073709551615), .mov "%rdx" (.imm 0), .mov "%rcx" (.reg "%r12")
  , .bt "%rdx" (.imm 0), .adcx "%rcx" (.reg "%r13") ]

/-- The carry-out word into `%r10` and the borrow `%rax := 1 - %r10`. -/
def sW : List (JInstr 64) :=
  [ .mov "%rax" (.imm 0), .mov "%r10" (.reg "%rax"), .adc "%r10" (.reg "%rax")
  , .mov "%rax" (.imm 1), .mov "%r9" (.reg "%rax"), .sub "%r9" (.reg "%r10")
  , .mov "%rax" (.reg "%r9") ]

/-- The stores, the borrow store, the index and count steps, the invariant touches and the
    back-edge compare. -/
def sT : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 88, .storeMemIdx "%r14" "%rsi" 8 (.reg "%rdx")
  , .loadMem "%r14" "%rsp" 88, .storeMemIdx "%r14" "%r8" 8 (.reg "%rcx")
  , .storeMem "%rsp" 24 (.reg "%rax"), .add "%rdi" (.imm 1), .sub "%rbp" (.imm 1)
  , .cmpMem "%rbp" "%rsp" 8, .cmpMem "%rbp" "%rsp" 16, .cmp "%rbp" (.reg "%rbx")
  , .cmp "%rbp" (.imm 0) ]

theorem subU2Body_eq :
    subU2Body = uI ++ sL ++ sN ++ sB ++ sS ++ uA "%rdx" "%r9" "%r10" ++ uA "%rcx" "%r11" "%rax"
      ++ sW ++ sT := rfl

theorem sL_run (sa : AState) (AP BP : BitVec 64)
    (hap : read64 sa.mem (at' (sa.regs "%rsp") 80) = AP)
    (hbp : read64 sa.mem (at' (sa.regs "%rsp") (-8)) = BP) :
    (runBlockA sa sL).regs "%r9" = read64 sa.mem (ix AP (sa.regs "%rsi"))
    ∧ (runBlockA sa sL).regs "%r10" = read64 sa.mem (ix BP (sa.regs "%rsi"))
    ∧ (runBlockA sa sL).regs "%r11" = read64 sa.mem (ix AP (sa.regs "%r8"))
    ∧ (runBlockA sa sL).regs "%r12" = read64 sa.mem (ix BP (sa.regs "%r8"))
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r12" →
        (runBlockA sa sL).regs r = sa.regs r)
    ∧ (runBlockA sa sL).mem = sa.mem := by
  simp only [sL, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_loadMemIdx, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · simp [hap]
  · simp [hbp]
  · simp [hap]
  · simp [hbp]
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem sN_run (sa : AState) :
    (runBlockA sa sN).regs "%r10" = ~~~ sa.regs "%r10"
    ∧ (runBlockA sa sN).regs "%rax" = ~~~ sa.regs "%r12"
    ∧ (∀ r, r ≠ "%r13" → r ≠ "%rax" → r ≠ "%r10" → (runBlockA sa sN).regs r = sa.regs r)
    ∧ (runBlockA sa sN).mem = sa.mem := by
  simp only [sN, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_xor, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · exact xor_allOnes _
  · exact xor_allOnes _
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem sB_run (sa : AState) (C : BitVec 64)
    (hc : read64 sa.mem (at' (sa.regs "%rsp") 24) = C) :
    (runBlockA sa sB).regs "%r12" = BitVec.ofNat 64 1 - C
    ∧ (∀ r, r ≠ "%r12" → r ≠ "%r13" → r ≠ "%r15" → (runBlockA sa sB).regs r = sa.regs r)
    ∧ (runBlockA sa sB).mem = sa.mem := by
  simp only [sB, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_loadMem, eA_sub,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · simp [hc]
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem sS_run (sa : AState) (c : BitVec 64) (hc : c.toNat ≤ 1) (h12 : sa.regs "%r12" = c) :
    cfOf (runBlockA sa sS) = decide (c.toNat = 1)
    ∧ (∀ r, r ≠ "%r13" → r ≠ "%rdx" → r ≠ "%rcx" → (runBlockA sa sS).regs r = sa.regs r)
    ∧ (runBlockA sa sS).mem = sa.mem := by
  simp only [sS, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · simp only [cfOf, h12]
    rw [show (BitVec.ofNat 64 0).getLsbD 0 = false from rfl]
    simp only [Option.getD_some]
    rw [seed_cf c hc]
    rfl
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem sW_run (sa : AState) :
    (runBlockA sa sW).regs "%rax" = BitVec.ofNat 64 1 - cw (cfOf sa)
    ∧ (∀ r, r ≠ "%rax" → r ≠ "%r10" → r ≠ "%r9" → (runBlockA sa sW).regs r = sa.regs r)
    ∧ (runBlockA sa sW).mem = sa.mem := by
  simp only [sW, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_adc, eA_sub,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero]
    rfl
  · intro r h1 h2 h3
    simp [h1, h2, h3]

/-- The tail: the two stores (the second pointer reload reads the frame word the first store
    leaves), the borrow store at `24`, the index and count steps and the zero flag of the
    decremented count. -/
theorem sT_run (sa : AState) (RP : BitVec 64)
    (hrp : read64 sa.mem (at' (sa.regs "%rsp") 88) = RP)
    (hrp' : read64 (write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%rdx"))
      (at' (sa.regs "%rsp") 88) = RP) :
    (runBlockA sa sT).mem = write64 (write64 (write64 sa.mem (ix RP (sa.regs "%rsi"))
      (sa.regs "%rdx")) (ix RP (sa.regs "%r8")) (sa.regs "%rcx")) (at' (sa.regs "%rsp") 24)
        (sa.regs "%rax")
    ∧ (runBlockA sa sT).regs "%rdi" = sa.regs "%rdi" + 1
    ∧ (runBlockA sa sT).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%rdi" → r ≠ "%rbp" → (runBlockA sa sT).regs r = sa.regs r)
    ∧ (runBlockA sa sT).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0) := by
  have hsplit : sT = sT.dropLast ++ [.cmp "%rbp" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, sT, runBlockA_cons, runBlockA_nil, eA_add_imm, eA_sub_imm, eA_loadMem, eA_storeMemIdx, eA_storeMem, eA_cmp, eA_cmpMem, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hrp, hrp']
  · simp
  · simp
  · intro r h1 h2 h3
    simp [h1, h2, h3]
  · simp

/-! ## 2. Separation and the memory invariant -/

/-- The frame words of the function, by offset from the frame base. -/
def s2Offs : List Int := [-16, -8, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88]

/-- The `112` bytes of the frame: from `SP - 16` to `SP + 96` (the entry stack pointer). -/
def InFrB (SP x : BitVec 64) : Prop := (x - at' SP (-16)).toNat < 112

/-- The bytes of the first `n` words of `rp`. -/
def InOutB (RP : BitVec 64) (n : Nat) (x : BitVec 64) : Prop :=
  ∃ j, j < n ∧ InRange8 (ix RP (BitVec.ofNat 64 j)) x

/-- **Word-level separation**, as `MpnAddU2BytesValue.U2Sep` over the frame words `s2Offs`. -/
structure S2Sep (SP RP AP BP : BitVec 64) (n : Nat) : Prop where
  rr : ∀ i j, i < n → j < n → i ≠ j →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix RP (BitVec.ofNat 64 j))
  rs : ∀ i, i < n → ∀ o ∈ s2Offs, Disjoint8 (ix RP (BitVec.ofNat 64 i)) (at' SP o)
  ra : ∀ i j, i < j → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix AP (BitVec.ofNat 64 j))
  rb : ∀ i j, i < j → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix BP (BitVec.ofNat 64 j))
  as : ∀ j, j < n → ∀ o ∈ s2Offs, Disjoint8 (ix AP (BitVec.ofNat 64 j)) (at' SP o)
  bs : ∀ j, j < n → ∀ o ∈ s2Offs, Disjoint8 (ix BP (BitVec.ofNat 64 j)) (at' SP o)
  bound : n < 2 ^ 64
  fr : ∀ o ∈ s2Offs, ∀ x, InRange8 (at' SP o) x → InFrB SP x

/-- **The memory invariant at limb `k`.** The pointer words of the frame, the borrow `C` at
    `24`, the words `saved`, the words `k ≤ j < n` of `ap` and `bp`, and the accumulator `R`
    in the `n` words of `rp`. -/
structure S2Mem (SP RP AP BP : BitVec 64) (n k : Nat) (A B R : Nat → BitVec 64) (C : BitVec 64)
    (saved : List (Int × BitVec 64)) (m : AMem) : Prop where
  rp : read64 m (at' SP 88) = RP
  ap : read64 m (at' SP 80) = AP
  bp : read64 m (at' SP (-8)) = BP
  bw : read64 m (at' SP 24) = C
  saved : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2
  apw : ∀ j, k ≤ j → j < n → read64 m (ix AP (BitVec.ofNat 64 j)) = A j
  bpw : ∀ j, k ≤ j → j < n → read64 m (ix BP (BitVec.ofNat 64 j)) = B j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

/-- A store to word `k` of `rp` moves the invariant to limb `k + 1` with the accumulator
    updated at `k`. -/
theorem S2Mem.out {SP RP AP BP : BitVec 64} {n k : Nat} {A B R : Nat → BitVec 64}
    {C : BitVec 64} {saved : List (Int × BitVec 64)} (hS : S2Sep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ s2Offs) {m : AMem} (h : S2Mem SP RP AP BP n k A B R C saved m)
    (hk : k < n) (v : BitVec 64) :
    S2Mem SP RP AP BP n (k + 1) A B (fun i => if i = k then v else R i) C saved
      (write64 m (ix RP (BitVec.ofNat 64 k)) v) := by
  have far : ∀ a ∈ s2Offs, read64 (write64 m (ix RP (BitVec.ofNat 64 k)) v) (at' SP a)
      = read64 m (at' SP a) :=
    fun a ha => read64_write64_of_disjoint _ _ _ _ (hS.rs k hk a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 88 (by decide)]; exact h.rp
  · rw [far 80 (by decide)]; exact h.ap
  · rw [far (-8) (by decide)]; exact h.bp
  · rw [far 24 (by decide)]; exact h.bw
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

/-- A store to the borrow word sets the borrow of the invariant. -/
theorem S2Mem.setBw {SP RP AP BP : BitVec 64} {n k : Nat} {A B R : Nat → BitVec 64}
    {C : BitVec 64} {saved : List (Int × BitVec 64)} (hS : S2Sep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ s2Offs ∧ e.1 ≠ 24) {m : AMem}
    (h : S2Mem SP RP AP BP n k A B R C saved m) (v : BitVec 64) :
    S2Mem SP RP AP BP n k A B R v saved (write64 m (at' SP 24) v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rd_at _ _ _ 24 88 (by decide)]; exact h.rp
  · rw [rd_at _ _ _ 24 80 (by decide)]; exact h.ap
  · rw [rd_at _ _ _ 24 (-8) (by decide)]; exact h.bp
  · exact rd_at_same _ _ _ _
  · intro e he
    obtain ⟨h1, h2⟩ := hsv e he
    have hne : e.1 ≠ 24 := h2
    simp only [s2Offs, List.mem_cons, List.not_mem_nil, or_false] at h1
    rw [rd_at _ _ _ 24 e.1 (by rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 |
      h1 | h1 | h1 <;> rw [h1] <;> decide)]
    simp only [show ¬ (24 : Int) = e.1 from fun q => hne q.symm, ite_false]
    exact h.saved e he
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.as j hjn 24 (by decide)).symm]
    exact h.apw j hj hjn
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.bs j hjn 24 (by decide)).symm]
    exact h.bpw j hj hjn
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 24 (by decide)).symm]
    exact h.rpw i hi

theorem S2Mem.congr {SP RP AP BP : BitVec 64} {n k : Nat} {A B R R' : Nat → BitVec 64}
    {C : BitVec 64} {saved : List (Int × BitVec 64)} {m : AMem}
    (h : S2Mem SP RP AP BP n k A B R C saved m)
    (hR : ∀ i, i < n → R i = R' i) : S2Mem SP RP AP BP n k A B R' C saved m :=
  ⟨h.rp, h.ap, h.bp, h.bw, h.saved, h.apw, h.bpw, fun i hi => (h.rpw i hi).trans (hR i hi)⟩

/-- The memory `m'` agrees with `m` outside the frame bytes and the first `n` words of `rp`. -/
def Keeps (SP RP : BitVec 64) (n : Nat) (m m' : AMem) : Prop :=
  ∀ x, ¬ InFrB SP x → ¬ InOutB RP n x → m' x = m x

theorem Keeps.refl {SP RP : BitVec 64} {n : Nat} (m : AMem) : Keeps SP RP n m m :=
  fun _ _ _ => rfl

theorem Keeps.trans {SP RP : BitVec 64} {n : Nat} {m m' m'' : AMem} (h : Keeps SP RP n m m')
    (h' : Keeps SP RP n m' m'') : Keeps SP RP n m m'' :=
  fun x a b => (h' x a b).trans (h x a b)

theorem Keeps.slot {SP RP AP BP : BitVec 64} {n : Nat} (hS : S2Sep SP RP AP BP n)
    {m m' : AMem} (o : Int) (ho : o ∈ s2Offs) (v : BitVec 64) (h : Keeps SP RP n m m') :
    Keeps SP RP n m (write64 m' (at' SP o) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => a (hS.fr o ho x hr))]; exact h x a b

theorem Keeps.out {SP RP : BitVec 64} {n : Nat} {m m' : AMem} (p : Nat) (hp : p < n)
    (v : BitVec 64) (h : Keeps SP RP n m m') :
    Keeps SP RP n m (write64 m' (ix RP (BitVec.ofNat 64 p)) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => b ⟨p, hp, hr⟩)]; exact h x a b

/-! ## 3. One trip -/

/-- The registers a trip writes. -/
def s2TripRegs : List String :=
  ["%rsi", "%r8", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15", "%rax", "%rcx", "%rdx",
    "%rdi", "%rbp"]

/-- The two sub limbs of a trip, as the machine computes them: the complement-add of the
    first limb at the not-borrow `bw ^^^ 1`, the second at the carry bit of the first, and the
    borrow `1 - carry`. -/
theorem sub_pair (x0 y0 x1 y1 bw : BitVec 64) (hbw : bw.toNat ≤ 1) :
    let b0 := decide ((bw ^^^ 1#64).toNat = 1)
    let b1 := carryB x0 (~~~y0) b0
    (x86_ADC x0 (~~~y0) b0).word = (subLimbW x0 y0 bw).1
    ∧ (x86_ADC x1 (~~~y1) b1).word = (subLimbW x1 y1 (subLimbW x0 y0 bw).2).1
    ∧ BitVec.ofNat 64 1 - cw (carryB x1 (~~~y1) b1)
        = (subLimbW x1 y1 (subLimbW x0 y0 bw).2).2 := by
  intro b0 b1
  have hcw : cw b0 = bw ^^^ 1#64 := cw_decide _ (xor_one_le bw hbw)
  obtain ⟨w0, -, k0⟩ := adc_limb x0 (~~~y0) b0
  obtain ⟨w1, -, k1⟩ := adc_limb x1 (~~~y1) b1
  rw [hcw] at w0 k0
  have hb1 : (subLimbW x0 y0 bw).2 ^^^ 1#64 = cw b1 := by
    simp only [subLimbW]; rw [xor_one_xor_one, k0]
  refine ⟨w0, ?_, ?_⟩
  · rw [w1]; simp only [subLimbW] at hb1 ⊢; rw [hb1]
  · have hle : (cw (carryB x1 (~~~y1) b1)).toNat ≤ 1 := by
      rw [cw_toNat]; split <;> omega
    rw [one_sub_eq_xor _ hle, ← k1]
    show _ = (addLimbW x1 (~~~y1) ((subLimbW x0 y0 bw).2 ^^^ 1#64)).2 ^^^ 1#64
    rw [hb1]

/-- **One trip is two sub steps.** From a state at the head of trip `t` with `2t + 2 ≤ n`,
    the accumulator `acc` in the words of `rp` and the borrow `bw ≤ 1` in the frame word `24`,
    `runBlockA` of the trip leaves the first component of the sub steps at limbs `2t` and
    `2t + 1` in the words of `rp` and the second in the frame word `24`, moves the invariant to
    limb `2t + 2`, steps the trip index and the count, writes no register outside
    `s2TripRegs`, and sets the zero flag exactly when the decremented count is zero. -/
theorem s2_trip {SP RP AP BP : BitVec 64} {n : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : S2Sep SP RP AP BP n)
    (hsv : ∀ e ∈ saved, e.1 ∈ s2Offs ∧ e.1 ≠ 24) (t : Nat) (ht : 2 * t + 2 ≤ n)
    (acc : Fin n → BitVec 64) (bw : BitVec 64) (hbw : bw.toNat ≤ 1) (sa : AState)
    (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = BitVec.ofNat 64 t)
    (hM : S2Mem SP RP AP BP n (2 * t) A B (memGetDyn acc) bw saved sa.mem) :
    S2Mem SP RP AP BP n (2 * t + 2) A B
        (memGetDyn (subStep (arr n A) (arr n B)
          (subStep (arr n A) (arr n B) (acc, bw) (2 * t)) (2 * t + 1)).1)
        (subStep (arr n A) (arr n B) (subStep (arr n A) (arr n B) (acc, bw) (2 * t)) (2 * t + 1)).2
        saved (runBlockA sa subU2Body).mem
    ∧ (runBlockA sa subU2Body).regs "%rdi" = BitVec.ofNat 64 (t + 1)
    ∧ (runBlockA sa subU2Body).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ∉ s2TripRegs → (runBlockA sa subU2Body).regs r = sa.regs r)
    ∧ (runBlockA sa subU2Body).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa subU2Body).mem := by
  have h0 : 2 * t < n := by omega
  have h1 : 2 * t + 1 < n := by omega
  have hsv' : ∀ e ∈ saved, e.1 ∈ s2Offs := fun e he => (hsv e he).1
  rw [subU2Body_eq]
  simp only [runBlockA_append]
  obtain ⟨i6, i8, fI, mI⟩ := uI_run sa t hrdi
  generalize hs1 : runBlockA sa uI = s1 at i6 i8 fI mI
  have e1sp : s1.regs "%rsp" = SP := (fI _ (by decide) (by decide) (by decide)).trans hrsp
  obtain ⟨l9, l10, l11, l12, fL, mL⟩ := sL_run s1 AP BP (by rw [e1sp, mI]; exact hM.ap)
    (by rw [e1sp, mI]; exact hM.bp)
  generalize hs2 : runBlockA s1 sL = s2 at l9 l10 l11 l12 fL mL
  rw [i6, mI, hM.apw (2 * t) le_rfl h0] at l9
  rw [i6, mI, hM.bpw (2 * t) le_rfl h0] at l10
  rw [i8, mI, hM.apw (2 * t + 1) (by omega) h1] at l11
  rw [i8, mI, hM.bpw (2 * t + 1) (by omega) h1] at l12
  obtain ⟨n10, nax, fN, mN⟩ := sN_run s2
  generalize hs3 : runBlockA s2 sN = s3 at n10 nax fN mN
  rw [l10] at n10
  rw [l12] at nax
  have e3sp : s3.regs "%rsp" = SP :=
    (fN _ (by decide) (by decide) (by decide)).trans
      ((fL _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e1sp)
  have m3 : s3.mem = sa.mem := by rw [mN, mL, mI]
  obtain ⟨b12, fB, mB⟩ := sB_run s3 bw (by rw [e3sp, m3]; exact hM.bw)
  generalize hs4 : runBlockA s3 sB = s4 at b12 fB mB
  rw [one_sub_eq_xor bw hbw] at b12
  obtain ⟨sCf, fS, mS⟩ := sS_run s4 (bw ^^^ 1#64) (xor_one_le bw hbw) b12
  generalize hs5 : runBlockA s4 sS = s5 at sCf fS mS
  obtain ⟨a0, aCf0, fA0, mA0⟩ := uA_run s5 "%rdx" "%r9" "%r10" (by decide)
  generalize hs6 : runBlockA s5 (uA "%rdx" "%r9" "%r10") = s6 at a0 aCf0 fA0 mA0
  have e5r9 : s5.regs "%r9" = A (2 * t) := by
    rw [fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide), l9]
  have e5r10 : s5.regs "%r10" = ~~~ B (2 * t) := by
    rw [fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide), n10]
  rw [e5r9, e5r10, sCf] at a0 aCf0
  obtain ⟨a1, aCf1, fA1, mA1⟩ := uA_run s6 "%rcx" "%r11" "%rax" (by decide)
  generalize hs7 : runBlockA s6 (uA "%rcx" "%r11" "%rax") = s7 at a1 aCf1 fA1 mA1
  have e6r11 : s6.regs "%r11" = A (2 * t + 1) := by
    rw [fA0 _ (by decide), fS _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide), fN _ (by decide) (by decide) (by decide), l11]
  have e6rax : s6.regs "%rax" = ~~~ B (2 * t + 1) := by
    rw [fA0 _ (by decide), fS _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide), nax]
  rw [e6r11, e6rax, aCf0] at a1 aCf1
  obtain ⟨wax, fW, mW⟩ := sW_run s7
  generalize hs8 : runBlockA s7 sW = s8 at wax fW mW
  rw [aCf1] at wax
  obtain ⟨v0, v1, v2⟩ := sub_pair (A (2 * t)) (B (2 * t)) (A (2 * t + 1)) (B (2 * t + 1)) bw hbw
  rw [v0] at a0
  rw [v1] at a1
  rw [v2] at wax
  -- registers into the tail
  have f8 : ∀ r, r ∉ s2TripRegs → s8.regs r = sa.regs r := by
    intro r hr
    simp only [s2TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, -, -⟩ := hr
    rw [fW r q10 q4 q3, fA1 r q11, fA0 r q12, fS r q7 q12 q11, fB r q6 q7 q9, fN r q7 q10 q4,
      fL r q8 q3 q4 q5 q6, fI r q1 q2 q3]
  have e8sp : s8.regs "%rsp" = SP := (f8 _ (by decide)).trans hrsp
  have e8si : s8.regs "%rsi" = BitVec.ofNat 64 (2 * t) := by
    rw [fW _ (by decide) (by decide) (by decide), fA1 _ (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide), i6]
  have e8r8 : s8.regs "%r8" = BitVec.ofNat 64 (2 * t + 1) := by
    rw [fW _ (by decide) (by decide) (by decide), fA1 _ (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide), i8]
  have e8dx : s8.regs "%rdx" = (subLimbW (A (2 * t)) (B (2 * t)) bw).1 := by
    rw [fW _ (by decide) (by decide) (by decide), fA1 _ (by decide), a0]
  have e8cx : s8.regs "%rcx"
      = (subLimbW (A (2 * t + 1)) (B (2 * t + 1)) (subLimbW (A (2 * t)) (B (2 * t)) bw).2).1 := by
    rw [fW _ (by decide) (by decide) (by decide), a1]
  have e8di : s8.regs "%rdi" = BitVec.ofNat 64 t := by
    rw [fW _ (by decide) (by decide) (by decide), fA1 _ (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fI _ (by decide) (by decide) (by decide), hrdi]
  have e8bp : s8.regs "%rbp" = sa.regs "%rbp" := by
    rw [fW _ (by decide) (by decide) (by decide), fA1 _ (by decide), fA0 _ (by decide),
      fS _ (by decide) (by decide) (by decide), fB _ (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fI _ (by decide) (by decide) (by decide)]
  have m8 : s8.mem = sa.mem := by rw [mW, mA1, mA0, mS, mB, m3]
  have hrp1 : read64 s8.mem (at' (s8.regs "%rsp") 88) = RP := by rw [e8sp, m8]; exact hM.rp
  have hrp2 : read64 (write64 s8.mem (ix RP (s8.regs "%rsi")) (s8.regs "%rdx"))
      (at' (s8.regs "%rsp") 88) = RP := by
    rw [e8sp, m8, e8si, read64_write64_of_disjoint _ _ _ _ (hS.rs (2 * t) h0 88 (by decide))]
    exact hM.rp
  obtain ⟨tm, tdi, tbp, fT, tz⟩ := sT_run s8 RP hrp1 hrp2
  generalize hs9 : runBlockA s8 sT = s9 at tm tdi tbp fT tz
  rw [e8si, e8dx, e8r8, e8cx, m8, e8sp, wax] at tm
  have hM1 := hM.out hS hsv' h0 (subLimbW (A (2 * t)) (B (2 * t)) bw).1
  have hM2 := hM1.out hS hsv' h1
    (subLimbW (A (2 * t + 1)) (B (2 * t + 1)) (subLimbW (A (2 * t)) (B (2 * t)) bw).2).1
  have hM3 := hM2.setBw hS hsv
    (subLimbW (A (2 * t + 1)) (B (2 * t + 1)) (subLimbW (A (2 * t)) (B (2 * t)) bw).2).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tm]
    have hst : (subStep (arr n A) (arr n B) (subStep (arr n A) (arr n B) (acc, bw) (2 * t))
        (2 * t + 1)).2
        = (subLimbW (A (2 * t + 1)) (B (2 * t + 1)) (subLimbW (A (2 * t)) (B (2 * t)) bw).2).2 := by
      simp only [subStep, memGetDyn_arr n A _ h0, memGetDyn_arr n B _ h0,
        memGetDyn_arr n A _ h1, memGetDyn_arr n B _ h1]
    rw [hst]
    refine hM3.congr ?_
    intro i hi
    simp only [subStep, memGetDyn_memSetDyn _ h1 hi, memGetDyn_memSetDyn _ h0 hi,
      memGetDyn_arr n A _ h0, memGetDyn_arr n B _ h0, memGetDyn_arr n A _ h1,
      memGetDyn_arr n B _ h1]
  · rw [tdi, e8di]; simp [BitVec.ofNat_add]
  · rw [tbp, e8bp]
  · intro r hr
    have hr' := hr
    simp only [s2TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨-, -, -, -, -, -, -, q8, -, -, -, -, q13, q14⟩ := hr'
    rw [fT r q8 q13 q14]
    exact f8 r hr
  · rw [tz, e8bp]
  · rw [tm]
    exact Keeps.slot hS 24 (by decide) _
      (Keeps.out _ h1 _ (Keeps.out _ h0 _ (Keeps.refl _)))

/-! ## 4. The loop -/

theorem subU2Dec_body : subU2Dec = (subU2Pre.map RInstr.op ++ [RInstr.jcc 4 80])
      ++ subU2Body.map RInstr.op ++ ([RInstr.jcc 5 23] ++ subU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [subU2Dec, List.append_assoc]

theorem subU2Dec_pre : subU2Dec = ([] : List RInstr) ++ subU2Pre.map RInstr.op
      ++ ([RInstr.jcc 4 80] ++ subU2Body.map RInstr.op ++ [RInstr.jcc 5 23]
        ++ subU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [subU2Dec, List.append_assoc, List.nil_append]

theorem subU2Dec_post : subU2Dec = (subU2Pre.map RInstr.op ++ [RInstr.jcc 4 80]
      ++ subU2Body.map RInstr.op ++ [RInstr.jcc 5 23]) ++ subU2Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [subU2Dec, List.append_assoc]

theorem reach_body (s : AState) : Reaches aMachine subU2Dec 23 s 79 (runBlockA s subU2Body) := by
  have h := reaches_ops aMachine (subU2Pre.map RInstr.op ++ [RInstr.jcc 4 80]) subU2Body
    ([RInstr.jcc 5 23] ++ subU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← subU2Dec_body] at h
  exact h

theorem reach_pre (s : AState) : Reaches aMachine subU2Dec 0 s 22 (runBlockA s subU2Pre) := by
  have h := reaches_ops aMachine [] subU2Pre
    ([RInstr.jcc 4 80] ++ subU2Body.map RInstr.op ++ [RInstr.jcc 5 23]
      ++ subU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← subU2Dec_pre] at h
  exact h

theorem reach_post (s : AState) : Reaches aMachine subU2Dec 80 s 88 (runBlockA s subU2Post) := by
  have h := reaches_ops aMachine (subU2Pre.map RInstr.op ++ [RInstr.jcc 4 80]
      ++ subU2Body.map RInstr.op ++ [RInstr.jcc 5 23]) subU2Post [RInstr.ret] s
  rw [aMachine_runBlock, ← subU2Dec_post] at h
  exact h

theorem subU2Dec_22 : subU2Dec[22]? = some (.jcc 4 80) := rfl
theorem subU2Dec_79 : subU2Dec[79]? = some (.jcc 5 23) := rfl
theorem subU2Dec_88 : subU2Dec[88]? = some .ret := rfl

/-- The borrow of the sub fold is at most `1`. -/
theorem subFold_snd_le {NA NB NR : Nat} (ap : Fin NA → BitVec 64) (bp : Fin NB → BitVec 64)
    (o : Fin NR → BitVec 64) (j : Nat) (hj : j ≤ NR) : (subFold ap bp j (o, 0#64)).2.toNat ≤ 1 :=
  (MpnCarryIdiomsHand.subFold_val_hand ap bp o 0#64 (by decide) j hj).2

/-- **The loop is the fold `subFold` over `2k` limbs.** From index `23` with the trip index
    `0`, the count `k > 0` and the borrow `0` in the frame word `24`, the machine reaches index
    `80` with the first component of `subFold (acc, 0) (2k)` in the words of `rp` and its
    borrow in the frame word `24`. -/
theorem s2_loop {SP RP AP BP : BitVec 64} {k : Nat} {A B : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : S2Sep SP RP AP BP (2 * k))
    (hsv : ∀ e ∈ saved, e.1 ∈ s2Offs ∧ e.1 ≠ 24) (hk : 0 < k) (acc : Fin (2 * k) → BitVec 64)
    (s0 : AState) (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = BitVec.ofNat 64 0)
    (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 k)
    (hM : S2Mem SP RP AP BP (2 * k) 0 A B (memGetDyn acc) 0#64 saved s0.mem) :
    ∃ s', Reaches aMachine subU2Dec 23 s0 80 s'
      ∧ (∀ r, r ∉ s2TripRegs → s'.regs r = s0.regs r)
      ∧ S2Mem SP RP AP BP (2 * k) (2 * k) A B
          (memGetDyn (subFold (arr (2 * k) A) (arr (2 * k) B) (2 * k) (acc, 0#64)).1)
          (subFold (arr (2 * k) A) (arr (2 * k) B) (2 * k) (acc, 0#64)).2 saved s'.mem
      ∧ Keeps SP RP (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ s2TripRegs → s.regs r = s0.regs r) ∧ s.regs "%rdi" = BitVec.ofNat 64 t
      ∧ s.regs "%rbp" = BitVec.ofNat 64 (k - t)
      ∧ S2Mem SP RP AP BP (2 * k) (2 * t) A B
          (memGetDyn (subFold (arr (2 * k) A) (arr (2 * k) B) (2 * t) (acc, 0#64)).1)
          (subFold (arr (2 * k) A) (arr (2 * k) B) (2 * t) (acc, 0#64)).2 saved s.mem
      ∧ Keeps SP RP (2 * k) s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine subU2Dec 23 s 79 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, hdi, hbp, hm, hkp⟩
    have hc := subFold_snd_le (arr (2 * k) A) (arr (2 * k) B) acc (2 * t) (by omega)
    obtain ⟨M', edi, ebp, f', z', kp'⟩ := s2_trip hS hsv t (by omega) _ _ hc s
      ((hf _ (by simp [s2TripRegs])).trans hrsp) hdi hm
    have h2 : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
    have hbp' : s.regs "%rbp" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [hbp]; congr 1; omega
    refine ⟨runBlockA s subU2Body, reach_body s, ?_, ?_, edi, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s subU2Body).view.flagB (·.zf) = _
      rw [z', hbp', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [ebp, hbp', cnt_dec]; congr 1
    · rw [h2, subFold_succ, subFold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, hrdi, by simpa using hrbp, by simpa [subFold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, -, hm, hkp⟩ :=
    reaches_doWhile aMachine subU2Dec 23 79 subU2Dec_79 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hm, hkp⟩

/-! ## 5. Prologue and epilogue -/

/-- The callee-saved words the prologue stores. -/
def s2SavedOf (s0 : AState) : List (Int × BitVec 64) :=
  [(72, s0.regs "%rbx"), (64, s0.regs "%rbp"), (56, s0.regs "%r12"), (48, s0.regs "%r13"),
    (40, s0.regs "%r14"), (32, s0.regs "%r15")]

theorem s2SavedOf_offs (s0 : AState) : ∀ e ∈ s2SavedOf s0, e.1 ∈ s2Offs ∧ e.1 ≠ 24 := by
  intro e he
  simp only [s2SavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [s2Offs]

/-- The array part of the invariant at limb `0`. -/
structure ArrOK (RP AP BP : BitVec 64) (n : Nat) (A B R : Nat → BitVec 64) (m : AMem) :
    Prop where
  apw : ∀ j, j < n → read64 m (ix AP (BitVec.ofNat 64 j)) = A j
  bpw : ∀ j, j < n → read64 m (ix BP (BitVec.ofNat 64 j)) = B j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

theorem ArrOK.slot {SP RP AP BP : BitVec 64} {n : Nat} {A B R : Nat → BitVec 64} {m : AMem}
    (hS : S2Sep SP RP AP BP n) (o : Int) (ho : o ∈ s2Offs) (v : BitVec 64)
    (h : ArrOK RP AP BP n A B R m) : ArrOK RP AP BP n A B R (write64 m (at' SP o) v) where
  apw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.as j hj o ho).symm]; exact h.apw j hj
  bpw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.bs j hj o ho).symm]; exact h.bpw j hj
  rpw i hi := by rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o ho).symm]; exact h.rpw i hi

/-- **The prologue.** From the entry state, the frame base is `%rsp - 96`, `%rdi` is `0`,
    `%rbp` holds the block count `k`, the invariant at limb `0` holds with the borrow `0`, the
    entry words of `ap`, `bp`, `rp` and the callee-saved registers saved, and the zero flag
    says whether `k = 0`. -/
theorem pre_run (s0 : AState) (n k : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hS : S2Sep (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      n) :
    (runBlockA s0 subU2Pre).regs "%rsp" = at' (s0.regs "%rsp") (-96)
    ∧ (runBlockA s0 subU2Pre).regs "%rdi" = BitVec.ofNat 64 0
    ∧ (runBlockA s0 subU2Pre).regs "%rbp" = BitVec.ofNat 64 k
    ∧ S2Mem (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n 0
        (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
        (wordsOf s0.mem (s0.regs "%rdi")) (BitVec.ofNat 64 0) (s2SavedOf s0)
        (runBlockA s0 subU2Pre).mem
    ∧ (runBlockA s0 subU2Pre).view.flagB (·.zf) = decide (BitVec.ofNat 64 k = 0)
    ∧ Keeps (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") n s0.mem (runBlockA s0 subU2Pre).mem := by
  have arr0 : ArrOK (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n
      (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
      (wordsOf s0.mem (s0.regs "%rdi")) s0.mem :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hA : ArrOK (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n
      (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
      (wordsOf s0.mem (s0.regs "%rdi")) (runBlockA s0 subU2Pre).mem ∧
      Keeps (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") n s0.mem (runBlockA s0 subU2Pre).mem := by
    simp only [subU2Pre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_lea_self,
      eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
    generalize at' (s0.regs "%rsp") (-96) = SP at hS ⊢
    constructor
    · iterate 13 refine ArrOK.slot hS _ (by decide) _ ?_
      exact arr0
    · iterate 13 refine Keeps.slot hS _ (by decide) _ ?_
      exact Keeps.refl _
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, fun j _ hj => hA.1.apw j hj,
    fun j _ hj => hA.1.bpw j hj, fun i hi => hA.1.rpw i hi⟩, ?_, hA.2⟩
  all_goals
    have hsplit : subU2Pre = subU2Pre.dropLast ++ [.cmp "%rbp" (.imm 0)] := rfl
    rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil]
  all_goals try rw [cmp0_zf]
  all_goals
    simp only [List.dropLast, subU2Pre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm,
      eA_lea_self, eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply,
      String.reduceEq, ↓reduceIte]
  all_goals generalize at' (s0.regs "%rsp") (-96) = SP at hS ⊢
  all_goals first
    | (simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte, hrcx]; done)
    | (intro e he
       simp only [s2SavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte])

/-- **The epilogue.** The borrow is loaded from the frame word `24` into `%rax`, the
    callee-saved registers are reloaded from their frame words and the frame is released; the
    memory is unchanged. -/
theorem post_run (s0 s : AState) (SP : BitVec 64) (hrsp : s.regs "%rsp" = SP)
    (hsv : ∀ e ∈ s2SavedOf s0, read64 s.mem (at' SP e.1) = e.2) :
    (runBlockA s subU2Post).regs "%rsp" = at' SP 96
    ∧ (∀ R ∈ calleeSavedL, (runBlockA s subU2Post).regs R = s0.regs R)
    ∧ (runBlockA s subU2Post).regs "%rax" = read64 s.mem (at' SP 24)
    ∧ (runBlockA s subU2Post).mem = s.mem := by
  simp only [subU2Post, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_lea_self, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨by rw [hrsp], ?_, by rw [hrsp], trivial⟩
  intro R hR
  simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
  have h := fun o v (h : (o, v) ∈ s2SavedOf s0) => hsv (o, v) h
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [String.reduceEq, ↓reduceIte] <;>
    rw [hrsp] <;> exact h _ _ (by simp [s2SavedOf])

theorem at'_at' (E : BitVec 64) : at' (at' E (-96)) 96 = E := by
  simp only [at']
  rw [BitVec.add_assoc, ← BitVec.ofInt_add]
  simp

/-! ## 6. The run of the program -/

/-- **`mpn_sub_n_u2_loop_owned` halts with the sub fold in `rp` and its borrow in `%rax`.**
    From an entry state with `rp`, `ap`, `bp` and the block count `k` in `%rdi`, `%rsi`,
    `%rdx`, `%rcx` and the `2k` words separated (`S2Sep`, frame base `%rsp - 96`), the machine
    runs the decoded program to its `ret` with the `2k` words of `rp` holding the first
    component of `subFold` of the entry words from borrow `0`, `%rax` its borrow, `%rsp` and
    the callee-saved registers as at the entry, and the memory outside the frame bytes and the
    `2k` words of `rp` as at the entry. -/
theorem s2_halts (s0 : AState) (k : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hS : S2Sep (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      (2 * k)) :
    ∃ s', Halts aMachine subU2Dec 0 s0 s'
      ∧ (∀ i, i < 2 * k → wordsOf s'.mem (s0.regs "%rdi") i
          = memGetDyn (subFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).1 i)
      ∧ s'.regs "%rax" = (subFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p2, p4, pM, pz, pk⟩ := pre_run s0 (2 * k) k hrcx hS
  generalize hs1 : runBlockA s0 subU2Pre = s1 at p1 p2 p4 pM pz pk
  have hr1 : Reaches aMachine subU2Dec 0 s0 22 s1 := hs1 ▸ reach_pre s0
  have pM' := pM.congr (R' := memGetDyn (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi"))))
    (fun i hi => (memGetDyn_arr _ _ i hi).symm)
  obtain ⟨s2, hr2, e2, M2, K2⟩ : ∃ s2, Reaches aMachine subU2Dec 0 s0 80 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-96)
      ∧ S2Mem (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
          (2 * k) (2 * k) (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
          (memGetDyn (subFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).1)
          (subFold (arr (2 * k) (wordsOf s0.mem (s0.regs "%rsi")))
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdx"))) (2 * k)
              (arr (2 * k) (wordsOf s0.mem (s0.regs "%rdi")), 0#64)).2 (s2SavedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (2 * k) s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, ?_, pk⟩
      · rw [step_je aMachine subU2Dec 22 80 s1 subU2Dec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        rw [pz]; simp
      · exact ⟨pM'.rp, pM'.ap, pM'.bp, by simpa [subFold] using pM'.bw, pM'.saved,
          fun j _ hj => absurd hj (by omega), fun j _ hj => absurd hj (by omega),
          fun i hi => absurd hi (by omega)⟩
    · have hstep : RInstrSemantics.step aMachine subU2Dec 22 s1 = some (.go 23 s1) := by
        rw [step_je aMachine subU2Dec 22 80 s1 subU2Dec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, M2, K2⟩ := s2_loop hS (s2SavedOf_offs s0)
        (Nat.pos_of_ne_zero hk) _ s1 p1 p2 p4 pM'
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-96) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := post_run s0 s2 _ e2 M2.saved
  refine ⟨runBlockA s2 subU2Post, halts_of_reaches (hr2.trans (reach_post s2)) subU2Dec_88, ?_,
    by rw [q3]; exact M2.bw, by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2BytesValue
