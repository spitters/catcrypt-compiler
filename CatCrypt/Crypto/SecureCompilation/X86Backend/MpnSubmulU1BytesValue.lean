/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2BytesValue

@[expose] public section

set_option autoImplicit false

/-!
# `mpn_submul_1_u1_loop_owned` subtracts the product and returns the borrow limb

The decoded program `MpnSubmulU1Shipped.smU1Dec` has the prologue and the epilogue of the
one-limb `addmul_1` kernel (`MpnAddmulU1BytesValue`), whose invariant `AM1Mem`, prologue
`pre_run` and segments for the index, the loads and the product are reused. One trip
(`smU1Body`) is chain A of `addmul_1` (the low word plus the borrow limb `%rax`, its carry bit
into the high word, spilled to the frame word `0`), the complement of the chain-A word, chain B
`rp[t] + ~a + 1` with the not-borrow seed, and the borrow limb `hT + (1 - CF)` (`sm1_trip`).
The loop is the fold `sm1Fold` (`sm1_loop`), for every limb count (`sm1_halts`).

## Main results

* `sm1Trip_val`: `s + u · v + c = r + c' · B` for one trip (`B = 2^64`).
* `sm1_trip`: one trip of the decoded loop is `sm1Trip` on the limb.
* `sm1Fold_val`: `value(rp'[0..n)) + value(up[0..n)) · v + c₀ = value(rp[0..n)) + c · B^n`.
* `sm1_halts`: from every entry state with the words separated, the machine halts at the `ret`
  with `sm1Fold` of the entry words in `rp` and its borrow limb in `%rax`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1BytesValue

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

/-! ## 1. The word function of a trip -/

/-- The one-limb `submul_1` trip on words: the limb and the borrow limb. -/
def sm1Trip (u r v cy : BitVec 64) : BitVec 64 × BitVec 64 :=
  let a1 := waddcarry (u * v) cy false
  let b1 := waddcarry r (~~~a1.2) true
  (b1.2, mulHiW u v + cw a1.1 + (BitVec.ofNat 64 1 - cw b1.1))

/-- **The one-limb `submul_1` trip computes `r - u · v - cy`.** -/
theorem sm1Trip_val (u r v cy : BitVec 64) :
    (sm1Trip u r v cy).1.toNat + u.toNat * v.toNat + cy.toNat
      = r.toNat + (sm1Trip u r v cy).2.toNat * 2 ^ 64 := by
  simp only [sm1Trip]
  have m := mul_val u v
  have hle := mulHiW_le u v
  have a1 := waddcarry_val (u * v) cy false
  have b1 := waddcarry_val r (~~~(waddcarry (u * v) cy false).2) true
  have hT := add_cw_toNat (mulHiW u v) (waddcarry (u * v) cy false).1
    (by have := cw_le (waddcarry (u * v) cy false).1; omega)
  generalize (waddcarry (u * v) cy false) = A1 at *
  generalize (waddcarry r (~~~A1.2) true) = B1 at *
  have c0 : (cw false).toNat = 0 := rfl
  have c1 : (cw true).toNat = 1 := rfl
  rw [c0] at a1
  rw [c1] at b1
  have n0 : (~~~A1.2).toNat = 2 ^ 64 - 1 - A1.2.toNat := BitVec.toNat_not
  rw [n0] at b1
  have hu := u.isLt
  have hv := v.isLt
  have hr := r.isLt
  have hcy := cy.isLt
  have hs := B1.2.isLt
  have ht := A1.2.isLt
  have ka := cw_le A1.1
  have kb := cw_le B1.1
  have hb0 : u.toNat * v.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  generalize u.toNat * v.toNat = Q at *
  have h1 := one_sub_cw_toNat B1.1
  have htop : (mulHiW u v + cw A1.1).toNat + (BitVec.ofNat 64 1 - cw B1.1).toNat < 2 ^ 64 := by
    rw [hT, h1]; omega
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt htop, hT, h1]
  omega

/-! ## 2. The segments of the trip -/

/-- Chain A: `%r13 := lo + %rax` (seed `CF = 0`), the carry bit into `%r15 := hi + kA`, spilled
    to the frame word `0`. -/
def sA1 : List (JInstr 64) :=
  [ .mov "%r11" (.imm 0), .mov "%r13" (.reg "%r12"), .bt "%r11" (.imm 0), .adcx "%r13" (.reg "%rax")
  , .mov "%r11" (.imm 0), .mov "%r12" (.reg "%r11"), .adc "%r12" (.reg "%r11")
  , .mov "%rcx" (.reg "%r9"), .add "%rcx" (.reg "%r12"), .mov "%r15" (.reg "%rcx")
  , .storeMem "%rsp" 0 (.reg "%r15") ]

/-- The complement of the chain-A word: `%rcx := ~%r13`. -/
def sN1 : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 18446744073709551615), .mov "%r11" (.reg "%r13"), .xor_ "%r11" (.reg "%rcx")
  , .mov "%rcx" (.reg "%r11") ]

/-- Chain B: the not-borrow seed `1`, `%r11 := r + ~a + CF`. -/
def sB1 : List (JInstr 64) :=
  [ .mov "%r11" (.imm 1), .mov "%r12" (.imm 18446744073709551615), .mov "%r13" (.imm 0)
  , .mov "%r9" (.reg "%r11"), .bt "%r13" (.imm 0), .adcx "%r9" (.reg "%r12")
  , .mov "%r11" (.reg "%r10"), .adc "%r11" (.reg "%rcx") ]

/-- The borrow `1 - CF` and the borrow limb `%rcx := [0] + (1 - CF)`. -/
def sW1 : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r9" (.reg "%rcx"), .adc "%r9" (.reg "%rcx")
  , .mov "%rcx" (.imm 1), .mov "%r10" (.reg "%rcx"), .sub "%r10" (.reg "%r9")
  , .mov "%rcx" (.reg "%r10"), .loadMem "%r9" "%rsp" 0, .add "%r9" (.reg "%rcx")
  , .mov "%rcx" (.reg "%r9") ]

/-- The store, the borrow limb, the index and count steps, the invariant touches and the
    back-edge compare. -/
def sT1 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 72, .storeMemIdx "%r14" "%rsi" 8 (.reg "%r11")
  , .mov "%rax" (.reg "%rcx"), .add "%rbp" (.imm 1), .sub "%r8" (.imm 1)
  , .cmpMem "%r8" "%rsp" 8, .cmp "%r8" (.reg "%rdi"), .cmp "%r8" (.reg "%rbx")
  , .cmp "%r8" (.imm 0) ]

theorem smU1Body_eq : smU1Body = mI1 ++ mL1 ++ mP1 ++ sA1 ++ sN1 ++ sB1 ++ sW1 ++ sT1 := rfl

theorem smU1Pre_eq : smU1Pre = MpnAddmulU1Shipped.amU1Pre := rfl

theorem smU1Post_eq : smU1Post = MpnAddU2Shipped.addU2Post := rfl

theorem sA1_run (sa : AState) :
    (runBlockA sa sA1).regs "%r13" = (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).2
    ∧ (runBlockA sa sA1).regs "%r15" = sa.regs "%r9"
        + cw (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).1
    ∧ (∀ r, r ≠ "%r11" → r ≠ "%r13" → r ≠ "%r12" → r ≠ "%rcx" → r ≠ "%r15" →
        (runBlockA sa sA1).regs r = sa.regs r)
    ∧ (runBlockA sa sA1).mem = write64 sa.mem (at' (sa.regs "%rsp") 0)
        (sa.regs "%r9" + cw (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).1) := by
  simp only [sA1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_adc, eA_add, eA_storeMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero]
    simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero]
    simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl

theorem sN1_run (sa : AState) :
    (runBlockA sa sN1).regs "%rcx" = ~~~ sa.regs "%r13"
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r11" → (runBlockA sa sN1).regs r = sa.regs r)
    ∧ (runBlockA sa sN1).mem = sa.mem := by
  simp only [sN1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_xor, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · exact xor_allOnes _
  · intro r h1 h2
    simp [h1, h2]

theorem sB1_run (sa : AState) :
    (runBlockA sa sB1).regs "%r11" = (waddcarry (sa.regs "%r10") (sa.regs "%rcx") true).2
    ∧ cfOf (runBlockA sa sB1) = (waddcarry (sa.regs "%r10") (sa.regs "%rcx") true).1
    ∧ (∀ r, r ≠ "%r11" → r ≠ "%r12" → r ≠ "%r13" → r ≠ "%r9" →
        (runBlockA sa sB1).regs r = sa.regs r)
    ∧ (runBlockA sa sB1).mem = sa.mem := by
  simp only [sB1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_adc, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp only [cfOf, adc_word]
    rfl
  · simp only [cfOf, flA_adc_cf, adc_cf, upd_apply, String.reduceEq, ↓reduceIte,
      Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]

theorem sW1_run (sa : AState) (H : BitVec 64)
    (h0 : read64 sa.mem (at' (sa.regs "%rsp") 0) = H) :
    (runBlockA sa sW1).regs "%rcx" = H + (BitVec.ofNat 64 1 - cw (cfOf sa))
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r9" → r ≠ "%r10" → (runBlockA sa sW1).regs r = sa.regs r)
    ∧ (runBlockA sa sW1).mem = sa.mem := by
  simp only [sW1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_adc, eA_sub, eA_add,
    eA_loadMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero, h0]
    rfl
  · intro r h1 h2 h3
    simp [h1, h2, h3]

/-- The tail: the store, the borrow limb, the index and count steps and the zero flag of the
    decremented count. -/
theorem sT1_run (sa : AState) (RP : BitVec 64)
    (hrp : read64 sa.mem (at' (sa.regs "%rsp") 72) = RP) :
    (runBlockA sa sT1).mem = write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%r11")
    ∧ (runBlockA sa sT1).regs "%rax" = sa.regs "%rcx"
    ∧ (runBlockA sa sT1).regs "%rbp" = sa.regs "%rbp" + 1
    ∧ (runBlockA sa sT1).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%rax" → r ≠ "%rbp" → r ≠ "%r8" →
        (runBlockA sa sT1).regs r = sa.regs r)
    ∧ (runBlockA sa sT1).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0) := by
  have hsplit : sT1 = sT1.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, sT1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_add_imm,
    eA_sub_imm, eA_loadMem, eA_storeMemIdx, eA_cmp, eA_cmpMem, upd_apply, String.reduceEq,
    ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hrp]
  · simp
  · simp
  · simp
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]
  · simp

/-! ## 3. Separation -/

/-- The frame words of the function: those of the `addmul_1` kernel and the spill word `0`. -/
def sm1Offs : List Int := [-128, -16, -8, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72]

/-- **Word-level separation**, as `AM1Sep` over the frame words `sm1Offs`. -/
structure SM1Sep (SP RP UP : BitVec 64) (n : Nat) : Prop where
  rr : ∀ i j, i < n → j < n → i ≠ j →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix RP (BitVec.ofNat 64 j))
  rs : ∀ i, i < n → ∀ o ∈ sm1Offs, Disjoint8 (ix RP (BitVec.ofNat 64 i)) (at' SP o)
  ru : ∀ i j, i < n → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix UP (BitVec.ofNat 64 j))
  us : ∀ j, j < n → ∀ o ∈ sm1Offs, Disjoint8 (ix UP (BitVec.ofNat 64 j)) (at' SP o)
  bound : n < 2 ^ 64
  fr : ∀ o ∈ sm1Offs, ∀ x, InRange8 (at' SP o) x → InFrB SP x

theorem am1Offs_sub : ∀ o ∈ am1Offs, o ∈ sm1Offs := by decide

theorem SM1Sep.toAM1 {SP RP UP : BitVec 64} {n : Nat} (h : SM1Sep SP RP UP n) :
    AM1Sep SP RP UP n :=
  ⟨h.rr, fun i hi o ho => h.rs i hi o (am1Offs_sub o ho), h.ru,
    fun j hj o ho => h.us j hj o (am1Offs_sub o ho), h.bound,
    fun o ho => h.fr o (am1Offs_sub o ho)⟩

theorem spill0 {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : SM1Sep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : AM1Mem SP RP UP n R U saved m) (w : BitVec 64) :
    AM1Mem SP RP UP n R U saved (write64 m (at' SP 0) w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rd_at _ _ _ 0 72 (by decide)]; simpa using h.rp
  · rw [rd_at _ _ _ 0 64 (by decide)]; simpa using h.up
  · intro e he
    have := h.saved e he
    rcases hsv e he with q | q | q | q | q | q <;> rw [q] at this ⊢ <;>
      rw [rd_at _ _ _ _ _ (by decide)] <;> simpa using this
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj 0 (by decide)).symm]
    exact h.upw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 0 (by decide)).symm]
    exact h.rpw i hi

theorem Keeps.slot {SP RP UP : BitVec 64} {n : Nat} (hS : SM1Sep SP RP UP n)
    {m m' : AMem} (o : Int) (ho : o ∈ sm1Offs) (v : BitVec 64) (h : Keeps SP RP n m m') :
    Keeps SP RP n m (write64 m' (at' SP o) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => a (hS.fr o ho x hr))]; exact h x a b

/-! ## 4. One trip -/

/-- **One trip is `sm1Trip` on the limb**, with the multiplier `V` in `%rdi` and the borrow
    limb `C` in `%rax`. -/
theorem sm1_trip {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : SM1Sep SP RP UP n) (hsv : SavedOK saved) (t : Nat)
    (ht : t < n) (sa : AState) (hrsp : sa.regs "%rsp" = SP)
    (hrbp : sa.regs "%rbp" = BitVec.ofNat 64 t) (hrdi : sa.regs "%rdi" = V)
    (hrax : sa.regs "%rax" = C) (hM : AM1Mem SP RP UP n R U saved sa.mem) :
    AM1Mem SP RP UP n (upd1 R t (sm1Trip (U t) (R t) V C).1) U saved (runBlockA sa smU1Body).mem
    ∧ (runBlockA sa smU1Body).regs "%rax" = (sm1Trip (U t) (R t) V C).2
    ∧ (runBlockA sa smU1Body).regs "%rbp" = BitVec.ofNat 64 (t + 1)
    ∧ (runBlockA sa smU1Body).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ∉ am1TripRegs → (runBlockA sa smU1Body).regs r = sa.regs r)
    ∧ (runBlockA sa smU1Body).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa smU1Body).mem := by
  rw [smU1Body_eq]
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
  obtain ⟨a13, a15, fA, mA⟩ := sA1_run s3
  generalize hs4 : runBlockA s3 sA1 = s4 at a13 a15 fA mA
  rw [p12, e3ax] at a13 a15 mA
  rw [p9] at a15 mA
  rw [e3sp] at mA
  -- complement
  obtain ⟨n_cx, fN, mN⟩ := sN1_run s4
  generalize hs5 : runBlockA s4 sN1 = s5 at n_cx fN mN
  rw [a13] at n_cx
  -- chain B
  obtain ⟨b11, bCf, fB, mB⟩ := sB1_run s5
  generalize hs6 : runBlockA s5 sB1 = s6 at b11 bCf fB mB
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
  obtain ⟨w_cx, fW, mW⟩ := sW1_run s6 (mulHiW (U t) V + cw (waddcarry (U t * V) C false).1)
    (by rw [e6sp, m6, mA, rd_at_same])
  generalize hs7 : runBlockA s6 sW1 = s7 at w_cx fW mW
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

/-! ## 5. The word model of the loop -/

/-- One trip of the model on `(accumulator, borrow limb)`. -/
def sm1Step (U : Nat → BitVec 64) (V : BitVec 64) (st : (Nat → BitVec 64) × BitVec 64) (t : Nat) :
    (Nat → BitVec 64) × BitVec 64 :=
  (upd1 st.1 t (sm1Trip (U t) (st.1 t) V st.2).1, (sm1Trip (U t) (st.1 t) V st.2).2)

/-- `k` trips of the model. -/
def sm1Fold (U : Nat → BitVec 64) (V : BitVec 64) (k : Nat) (st : (Nat → BitVec 64) × BitVec 64) :
    (Nat → BitVec 64) × BitVec 64 :=
  (List.range k).foldl (sm1Step U V) st

theorem sm1Fold_succ (U : Nat → BitVec 64) (V : BitVec 64) (k : Nat)
    (st : (Nat → BitVec 64) × BitVec 64) :
    sm1Fold U V (k + 1) st = sm1Step U V (sm1Fold U V k st) k := by
  simp [sm1Fold, List.range_succ, List.foldl_append]

/-- **The value of the model.** After `k` trips from `(R0, C0)`, the words `≥ k` are those of
    `R0`, and `value(R[0..k)) + value(U[0..k)) · V + C0 = value(R0[0..k)) + C · B^k`. -/
theorem sm1Fold_val (U R0 : Nat → BitVec 64) (V C0 : BitVec 64) :
    ∀ k, (∀ i, k ≤ i → (sm1Fold U V k (R0, C0)).1 i = R0 i)
      ∧ bignumVal ((List.range k).map (sm1Fold U V k (R0, C0)).1)
          + bignumVal ((List.range k).map U) * V.toNat + C0.toNat
        = bignumVal ((List.range k).map R0)
          + (sm1Fold U V k (R0, C0)).2.toNat * (2 ^ 64) ^ k := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ => rfl, by simp [sm1Fold, bignumVal]⟩
  | succ k ih =>
      obtain ⟨hf, hv⟩ := ih
      rw [sm1Fold_succ]
      generalize sm1Fold U V k (R0, C0) = st at hf hv
      have e0 := hf k le_rfl
      have hq := sm1Trip_val (U k) (st.1 k) V st.2
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [sm1Step, upd1, show ¬ (i = k) from by omega, ite_false]
        exact hf i (by omega)
      · simp only [sm1Step]
        rw [bignumVal_range_succ, bignumVal_range_succ, bignumVal_range_succ]
        rw [bignumVal_congr (upd1 st.1 k _) st.1 k (fun i hi => by
          simp only [upd1, show ¬ (i = k) from by omega, ite_false])]
        simp only [upd1, ite_true]
        rw [e0] at hq ⊢
        generalize sm1Trip (U k) (R0 k) V st.2 = q at hq ⊢
        have hp1 : ((2 : Nat) ^ 64) ^ (k + 1) = ((2 : Nat) ^ 64) ^ k * 2 ^ 64 := pow_succ _ _
        rw [hp1]
        generalize ((2 : Nat) ^ 64) ^ k = P at hv ⊢
        generalize (2 : Nat) ^ 64 = B at hq hv ⊢
        linear_combination hv + P * hq

/-! ## 6. The loop -/

theorem smU1Dec_body : smU1Dec = (smU1Pre.map RInstr.op ++ [RInstr.jcc 4 83])
      ++ smU1Body.map RInstr.op ++ ([RInstr.jcc 5 22] ++ smU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [smU1Dec, List.append_assoc]

theorem smU1Dec_pre : smU1Dec = ([] : List RInstr) ++ smU1Pre.map RInstr.op
      ++ ([RInstr.jcc 4 83] ++ smU1Body.map RInstr.op ++ [RInstr.jcc 5 22]
        ++ smU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [smU1Dec, List.append_assoc, List.nil_append]

theorem smU1Dec_post : smU1Dec = (smU1Pre.map RInstr.op ++ [RInstr.jcc 4 83]
      ++ smU1Body.map RInstr.op ++ [RInstr.jcc 5 22]) ++ smU1Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [smU1Dec, List.append_assoc]

theorem reach_body (s : AState) : Reaches aMachine smU1Dec 22 s 82 (runBlockA s smU1Body) := by
  have h := reaches_ops aMachine (smU1Pre.map RInstr.op ++ [RInstr.jcc 4 83]) smU1Body
    ([RInstr.jcc 5 22] ++ smU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← smU1Dec_body] at h
  exact h

theorem reach_pre (s : AState) : Reaches aMachine smU1Dec 0 s 21 (runBlockA s smU1Pre) := by
  have h := reaches_ops aMachine [] smU1Pre
    ([RInstr.jcc 4 83] ++ smU1Body.map RInstr.op ++ [RInstr.jcc 5 22]
      ++ smU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← smU1Dec_pre] at h
  exact h

theorem reach_post (s : AState) : Reaches aMachine smU1Dec 83 s 90 (runBlockA s smU1Post) := by
  have h := reaches_ops aMachine (smU1Pre.map RInstr.op ++ [RInstr.jcc 4 83]
      ++ smU1Body.map RInstr.op ++ [RInstr.jcc 5 22]) smU1Post [RInstr.ret] s
  rw [aMachine_runBlock, ← smU1Dec_post] at h
  exact h

theorem smU1Dec_21 : smU1Dec[21]? = some (.jcc 4 83) := rfl
theorem smU1Dec_82 : smU1Dec[82]? = some (.jcc 5 22) := rfl
theorem smU1Dec_90 : smU1Dec[90]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips**, as `MpnAddmulU1BytesValue.am1_loop`. -/
theorem sm1_loop {SP RP UP V : BitVec 64} {k : Nat} {R0 U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : SM1Sep SP RP UP k) (hsv : SavedOK saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = V)
    (hr8 : s0.regs "%r8" = BitVec.ofNat 64 k) (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 0)
    (hrax : s0.regs "%rax" = BitVec.ofNat 64 0)
    (hM : AM1Mem SP RP UP k R0 U saved s0.mem) :
    ∃ s', Reaches aMachine smU1Dec 22 s0 83 s'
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
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine smU1Dec 22 s 82 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, h8, hbp, hax, hm, hkp⟩
    obtain ⟨M', eax, ebp, e8, f', z', kp'⟩ := sm1_trip hS hsv t ht s
      ((hf _ (by simp [am1TripRegs])).trans hrsp) hbp ((hf _ (by simp [am1TripRegs])).trans hrdi)
      hax hm
    have h8' : s.regs "%r8" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [h8]; congr 1; omega
    refine ⟨runBlockA s smU1Body, reach_body s, ?_, ?_, ?_, ebp, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s smU1Body).view.flagB (·.zf) = _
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
    reaches_doWhile aMachine smU1Dec 22 82 smU1Dec_82 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hax, hm, hkp⟩

/-! ## 7. The run of the program -/

/-- **`mpn_submul_1_u1_loop_owned` halts with the model fold in `rp` and its borrow limb in
    `%rax`.** From an entry state with `rp`, `up`, the limb count `k` and `v` in `%rdi`, `%rsi`,
    `%rdx`, `%rcx` and the `k` words separated (`SM1Sep`, frame base `%rsp - 80`), the machine
    runs the decoded program to its `ret` with the `k` words of `rp` holding `sm1Fold` of the
    entry words from borrow `0`, `%rax` its borrow limb, `%rsp` and the callee-saved registers as
    at the entry, and the memory outside the frame bytes and the `k` words of `rp` as at the
    entry. -/
theorem sm1_halts (s0 : AState) (k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : SM1Sep (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") k) :
    ∃ s', Halts aMachine smU1Dec 0 s0 s'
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
  have hr1 : Reaches aMachine smU1Dec 0 s0 21 s1 := hs1 ▸ reach_pre s0
  obtain ⟨s2, hr2, e2, e2ax, M2, K2⟩ : ∃ s2, Reaches aMachine smU1Dec 0 s0 83 s2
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
      rw [step_je aMachine smU1Dec 21 83 s1 smU1Dec_21]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine smU1Dec 21 s1 = some (.go 22 s1) := by
        rw [step_je aMachine smU1Dec 21 83 s1 smU1Dec_21]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, e2ax, M2, K2⟩ := sm1_loop hS (savedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 pdi p8 pbp pax pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-80) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, e2ax, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := MpnAddU2BytesValue.post_run s0 s2 _ e2 M2.saved
  rw [← smU1Post_eq] at q1 q2 q3 q4
  refine ⟨runBlockA s2 smU1Post, halts_of_reaches (hr2.trans (reach_post s2)) smU1Dec_90, ?_,
    by rw [q3, e2ax], by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1BytesValue
