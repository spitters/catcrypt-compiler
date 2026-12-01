/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU4FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU4FBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FBytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The four-limb `sub_n` without the `ADC` rewrite on the address machine

The decoded program `MpnSubU4FShipped.subU4FDec` is run on the address machine `aMachine`.
One trip subtracts the limbs `b₀…b₃` of `bp` from `a₀…a₃` of `ap` at `4t`…`4t + 3` with the
borrow `c ≤ 1` kept in the frame word `72`: the complements `~bⱼ`, the not-borrow seed `adcx
(1 - c), 2^64 - 1` at carry-in `0`, one `adcx` chain of four windows (`subTrip4`), and the borrow
`1 - kB`. The words of `ap` and `bp` are read before the trip stores, so `rp` may coincide with
`ap` or `bp`, as in `MpnAddU4FBytesValue`.

## Main results

* `subTrip4_val`: `w + b + c = a + c'·B⁴` on the four limbs, `c' ≤ 1`.
* `sb4_trip`: one trip of the decoded loop is `subTrip4` on the four limbs.
* `sb4_halts`: from every entry state with the words separated, the machine halts at the `ret`
  with the fold `sb4Fold` of the entry words in `rp` and its borrow in `%rax`.
* `sb4Fold_val`: `value(rp'[0..4k)) + value(bp[0..4k)) = value(ap[0..4k)) + c·B^(4k)`.

Elaborating this module takes about 16 s: the segment lemmas execute the 104 instructions of the
trip symbolically with `simp`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU4FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx cw_decide)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_add eA_add_imm eA_sub eA_sub_imm eA_imul
   eA_xor xor_allOnes eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx
   cmp0_zf rd_at_ne rd_at_same)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal bignumVal_snoc)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
  (waddcarry_val cw_le eA_storeMem_imm eA_adcxMem x86_ADCX_eq bignumVal_range_succ
   bignumVal_congr InOutB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FBytesValue
  (ofNat_mul_four waddcarry_zero upd4)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU4FBytesValue (seedW)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FBytesValue (one_sub_cw_toNat)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU4FShipped

/-! ## 1. The word function of a trip -/

/-- The four-limb sub trip on words: the limbs `(w₀, w₁, w₂, w₃)` and the borrow word, from the
    borrow word `c`. -/
def subTrip4 (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let x1 := waddcarry a0 (~~~b0) (decide ((BitVec.ofNat 64 1 - c).toNat = 1))
  let x2 := waddcarry a1 (~~~b1) x1.1
  let x3 := waddcarry a2 (~~~b2) x2.1
  let x4 := waddcarry a3 (~~~b3) x3.1
  (x1.2, x2.2, x3.2, x4.2, BitVec.ofNat 64 1 - cw x4.1)

theorem one_sub_toNat (c : BitVec 64) (hc : c.toNat ≤ 1) :
    (BitVec.ofNat 64 1 - c).toNat = 1 - c.toNat := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h | h
  · have : c = 0#64 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; rfl
  · have : c = 1#64 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; rfl

/-- **The four-limb sub trip computes `a - b - c`.** -/
theorem subTrip4_val (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) (hc : c.toNat ≤ 1) :
    let q := subTrip4 a0 a1 a2 a3 b0 b1 b2 b3 c
    q.1.toNat + q.2.1.toNat * 2 ^ 64 + q.2.2.1.toNat * (2 ^ 64) ^ 2
        + q.2.2.2.1.toNat * (2 ^ 64) ^ 3
        + (b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * (2 ^ 64) ^ 2 + b3.toNat * (2 ^ 64) ^ 3)
        + c.toNat
      = a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * (2 ^ 64) ^ 2 + a3.toNat * (2 ^ 64) ^ 3
        + q.2.2.2.2.toNat * (2 ^ 64) ^ 4
    ∧ q.2.2.2.2.toNat ≤ 1 := by
  intro q
  simp only [q, subTrip4]
  have h1c := one_sub_toNat c hc
  have x1 := waddcarry_val a0 (~~~b0) (decide ((BitVec.ofNat 64 1 - c).toNat = 1))
  rw [cw_decide (BitVec.ofNat 64 1 - c) (by omega)] at x1
  generalize waddcarry a0 (~~~b0) (decide ((BitVec.ofNat 64 1 - c).toNat = 1)) = X1 at *
  rw [h1c] at x1
  have x2 := waddcarry_val a1 (~~~b1) X1.1
  generalize waddcarry a1 (~~~b1) X1.1 = X2 at *
  have x3 := waddcarry_val a2 (~~~b2) X2.1
  generalize waddcarry a2 (~~~b2) X2.1 = X3 at *
  have x4 := waddcarry_val a3 (~~~b3) X3.1
  generalize waddcarry a3 (~~~b3) X3.1 = X4 at *
  have n0 : (~~~b0).toNat + b0.toNat = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_not]; have := b0.isLt; omega
  have n1 : (~~~b1).toNat + b1.toNat = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_not]; have := b1.isLt; omega
  have n2 : (~~~b2).toNat + b2.toNat = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_not]; have := b2.isLt; omega
  have n3 : (~~~b3).toNat + b3.toNat = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_not]; have := b3.isLt; omega
  generalize (~~~b0).toNat = N0 at *
  generalize (~~~b1).toNat = N1 at *
  generalize (~~~b2).toNat = N2 at *
  generalize (~~~b3).toNat = N3 at *
  have h1 := one_sub_cw_toNat X4.1
  have kb := cw_le X4.1
  have hk : (1 - (cw X4.1).toNat) + (cw X4.1).toNat = 1 := by omega
  rw [h1]
  generalize 1 - (cw X4.1).toNat = K at *
  refine ⟨?_, by omega⟩
  norm_num only at x1 x2 x3 x4 n0 n1 n2 n3 ⊢
  omega

/-! ## 2. The segments of the trip -/

/-- The indices: `%rsi := 4t`, and `4t + j` into the frame words `32`, `40`, `56` (indices `23`–`41`). -/
def bI4 : List (JInstr 64) :=
  [ .mov "%rsi" (.imm 4)
  , .loadMem "%r8" "%rsp" 64
  , .imul "%r8" (.reg "%rsi")
  , .mov "%rsi" (.reg "%r8")
  , .mov "%r8" (.imm 1)
  , .mov "%r9" (.reg "%rsi")
  , .add "%r9" (.reg "%r8")
  , .mov "%r15" (.reg "%r9")
  , .storeMem "%rsp" 32 (.reg "%r15")
  , .mov "%r9" (.imm 2)
  , .mov "%r10" (.reg "%rsi")
  , .add "%r10" (.reg "%r9")
  , .mov "%r15" (.reg "%r10")
  , .storeMem "%rsp" 40 (.reg "%r15")
  , .mov "%r10" (.imm 3)
  , .mov "%r11" (.reg "%rsi")
  , .add "%r11" (.reg "%r10")
  , .mov "%r15" (.reg "%r11")
  , .storeMem "%rsp" 56 (.reg "%r15") ]

/-- The loads, the complements, the not-borrow seed and the chain (indices `42`–`106`). -/
def bC4 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 128
  , .loadMemIdx "%r11" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" (-8)
  , .loadMemIdx "%r12" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" 128
  , .loadMem "%r15" "%rsp" 32
  , .loadMemIdx "%r13" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" (-8)
  , .loadMem "%r15" "%rsp" 32
  , .loadMemIdx "%rax" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 128
  , .loadMem "%r15" "%rsp" 40
  , .loadMemIdx "%r15" "%r14" "%r15" 8
  , .storeMem "%rsp" 24 (.reg "%r15")
  , .loadMem "%r14" "%rsp" (-8)
  , .loadMem "%r15" "%rsp" 40
  , .loadMemIdx "%r10" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 128
  , .loadMem "%r15" "%rsp" 56
  , .loadMemIdx "%r15" "%r14" "%r15" 8
  , .storeMem "%rsp" 48 (.reg "%r15")
  , .loadMem "%r14" "%rsp" (-8)
  , .loadMem "%r15" "%rsp" 56
  , .loadMemIdx "%r9" "%r14" "%r15" 8
  , .mov "%r8" (.imm 18446744073709551615)
  , .mov "%rdi" (.reg "%r12")
  , .xor_ "%rdi" (.reg "%r8")
  , .mov "%r8" (.reg "%rdi")
  , .mov "%rdi" (.imm 18446744073709551615)
  , .mov "%r12" (.reg "%rax")
  , .xor_ "%r12" (.reg "%rdi")
  , .mov "%rax" (.reg "%r12")
  , .mov "%rdi" (.imm 18446744073709551615)
  , .mov "%r12" (.reg "%r10")
  , .xor_ "%r12" (.reg "%rdi")
  , .mov "%rdi" (.reg "%r12")
  , .mov "%r10" (.imm 18446744073709551615)
  , .mov "%r12" (.reg "%r9")
  , .xor_ "%r12" (.reg "%r10")
  , .mov "%r9" (.reg "%r12")
  , .mov "%r10" (.imm 1)
  , .mov "%r12" (.reg "%r10")
  , .loadMem "%r15" "%rsp" 72
  , .sub "%r12" (.reg "%r15")
  , .mov "%r10" (.reg "%r12")
  , .mov "%r12" (.imm 18446744073709551615)
  , .mov "%rdx" (.imm 0)
  , .mov "%rcx" (.reg "%r10")
  , .bt "%rdx" (.imm 0)
  , .adcx "%rcx" (.reg "%r12")
  , .mov "%rdx" (.reg "%r11")
  , .adcx "%rdx" (.reg "%r8")
  , .mov "%rcx" (.reg "%r13")
  , .adcx "%rcx" (.reg "%rax")
  , .loadMem "%rax" "%rsp" 24
  , .adcx "%rax" (.reg "%rdi")
  , .loadMem "%rdi" "%rsp" 48
  , .adcx "%rdi" (.reg "%r9")
  , .mov "%r9" (.imm 0)
  , .mov "%r10" (.reg "%r9")
  , .adcx "%r10" (.reg "%r9")
  , .mov "%r8" (.imm 1)
  , .mov "%r9" (.reg "%r8")
  , .sub "%r9" (.reg "%r10")
  , .mov "%r8" (.reg "%r9") ]

/-- The four stores, the borrow and index steps, the count step and the compares (indices `107`–`126`). -/
def bT4 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 136
  , .storeMemIdx "%r14" "%rsi" 8 (.reg "%rdx")
  , .loadMem "%r14" "%rsp" 136
  , .loadMem "%r15" "%rsp" 32
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%rcx")
  , .loadMem "%r14" "%rsp" 136
  , .loadMem "%r15" "%rsp" 40
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%rax")
  , .loadMem "%r14" "%rsp" 136
  , .loadMem "%r15" "%rsp" 56
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%rdi")
  , .storeMem "%rsp" 72 (.reg "%r8")
  , .loadMem "%r15" "%rsp" 64
  , .add "%r15" (.imm 1)
  , .storeMem "%rsp" 64 (.reg "%r15")
  , .sub "%rbp" (.imm 1)
  , .cmpMem "%rbp" "%rsp" 8
  , .cmpMem "%rbp" "%rsp" 16
  , .cmp "%rbp" (.reg "%rbx")
  , .cmp "%rbp" (.imm 0) ]

theorem subU4FBody_eq : subU4FBody = bI4 ++ bC4 ++ bT4 := by
  kernel_rfl

theorem bI4_run (sa : AState) (t : Nat)
    (h64 : read64 sa.mem (at' (sa.regs "%rsp") 64) = BitVec.ofNat 64 t) :
    (runBlockA sa bI4).regs "%rsi" = BitVec.ofNat 64 (4 * t)
    ∧ (runBlockA sa bI4).mem = write64 (write64 (write64 sa.mem
      (at' (sa.regs "%rsp") 32) (BitVec.ofNat 64 (4 * t + 1))) (at' (sa.regs "%rsp") 40)
      (BitVec.ofNat 64 (4 * t + 2))) (at' (sa.regs "%rsp") 56) (BitVec.ofNat 64 (4 * t + 3))
    ∧ (∀ r, r ≠ "%rsi" → r ≠ "%r8" → r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r15" →
        (runBlockA sa bI4).regs r = sa.regs r) := by
  simp only [bI4, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_imul, eA_add,
    eA_loadMem, eA_storeMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · rw [h64, ofNat_mul_four]
  · rw [h64, ofNat_mul_four]
    simp only [BitVec.ofNat_add]
  · intro r h1 h2 h3 h4 h5 h6
    simp [h1, h2, h3, h4, h5, h6]

theorem bC4_run (sa : AState) (AP BP X1 X2 X3 C a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (hc : C.toNat ≤ 1)
    (h128 : read64 sa.mem (at' (sa.regs "%rsp") 128) = AP)
    (hm8 : read64 sa.mem (at' (sa.regs "%rsp") (-8)) = BP)
    (h32 : read64 sa.mem (at' (sa.regs "%rsp") 32) = X1)
    (h40 : read64 sa.mem (at' (sa.regs "%rsp") 40) = X2)
    (h56 : read64 sa.mem (at' (sa.regs "%rsp") 56) = X3)
    (h72 : read64 sa.mem (at' (sa.regs "%rsp") 72) = C)
    (ha0 : read64 sa.mem (ix AP (sa.regs "%rsi")) = a0)
    (hb0 : read64 sa.mem (ix BP (sa.regs "%rsi")) = b0)
    (ha1 : read64 sa.mem (ix AP X1) = a1) (hb1 : read64 sa.mem (ix BP X1) = b1)
    (ha2 : read64 sa.mem (ix AP X2) = a2) (hb2 : read64 sa.mem (ix BP X2) = b2)
    (ha3 : read64 sa.mem (ix AP X3) = a3) (hb3 : read64 sa.mem (ix BP X3) = b3)
    (hD : ∀ x ∈ [ix BP X2, ix AP X3, ix BP X3], ∀ o ∈ ([24, 48] : List Int),
      Disjoint8 (at' (sa.regs "%rsp") o) x) :
    (runBlockA sa bC4).regs "%rdx" = (subTrip4 a0 a1 a2 a3 b0 b1 b2 b3 C).1
    ∧ (runBlockA sa bC4).regs "%rcx" = (subTrip4 a0 a1 a2 a3 b0 b1 b2 b3 C).2.1
    ∧ (runBlockA sa bC4).regs "%rax" = (subTrip4 a0 a1 a2 a3 b0 b1 b2 b3 C).2.2.1
    ∧ (runBlockA sa bC4).regs "%rdi" = (subTrip4 a0 a1 a2 a3 b0 b1 b2 b3 C).2.2.2.1
    ∧ (runBlockA sa bC4).regs "%r8" = (subTrip4 a0 a1 a2 a3 b0 b1 b2 b3 C).2.2.2.2
    ∧ (∀ r, r ∉ ["%r14", "%r15", "%r11", "%r12", "%r13", "%rdi", "%rax", "%r10", "%r9", "%rdx",
        "%rcx", "%r8"] → (runBlockA sa bC4).regs r = sa.regs r)
    ∧ (runBlockA sa bC4).mem
        = write64 (write64 sa.mem (at' (sa.regs "%rsp") 24) a2) (at' (sa.regs "%rsp") 48) a3 := by
  have w : ∀ x ∈ [ix BP X2, ix AP X3, ix BP X3],
      ∀ (m : AMem) (o : Int) (v : BitVec 64), o ∈ ([24, 48] : List Int) →
        read64 (write64 m (at' (sa.regs "%rsp") o) v) x = read64 m x :=
    fun x hx m o v ho => read64_write64_of_disjoint _ _ _ _ (hD x hx o ho)
  have wb2 := w (ix BP X2) (by simp)
  have wa3 := w (ix AP X3) (by simp)
  have wb3 := w (ix BP X3) (by simp)
  have h1c : (BitVec.ofNat 64 1 - C).toNat ≤ 1 := by
    rw [one_sub_toNat C hc]; omega
  simp only [bC4, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_sub, eA_xor,
    eA_loadMem, eA_loadMemIdx, eA_storeMem, eA_bt0, eA_adcx, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte,
    wb2, wa3, wb3, h128, hm8, h32, h40, h56, h72]
  all_goals try simp only [ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3]
  rotate_left 5
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hr
    simp [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12]
  all_goals simp only [subTrip4, cfOf, x86_ADCX_eq, Option.getD_some, BitVec.getLsbD_zero,
    waddcarry_zero, xor_allOnes, seedW _ h1c]

/-- The tail: the four stores into `rp`, the borrow store, the index step, the count step and
    the zero flag of the decremented count. -/
theorem bT4_run (sa : AState) (RP X1 X2 X3 T : BitVec 64)
    (h136 : read64 sa.mem (at' (sa.regs "%rsp") 136) = RP)
    (h32 : read64 sa.mem (at' (sa.regs "%rsp") 32) = X1)
    (h40 : read64 sa.mem (at' (sa.regs "%rsp") 40) = X2)
    (h56 : read64 sa.mem (at' (sa.regs "%rsp") 56) = X3)
    (h64 : read64 sa.mem (at' (sa.regs "%rsp") 64) = T)
    (hD : ∀ x ∈ [ix RP (sa.regs "%rsi"), ix RP X1, ix RP X2, ix RP X3],
      ∀ o ∈ ([136, 32, 40, 56, 64] : List Int), Disjoint8 x (at' (sa.regs "%rsp") o)) :
    (runBlockA sa bT4).mem = write64 (write64 (write64 (write64 (write64 (write64 sa.mem
      (ix RP (sa.regs "%rsi")) (sa.regs "%rdx")) (ix RP X1) (sa.regs "%rcx")) (ix RP X2)
      (sa.regs "%rax")) (ix RP X3) (sa.regs "%rdi")) (at' (sa.regs "%rsp") 72) (sa.regs "%r8"))
      (at' (sa.regs "%rsp") 64) (T + 1)
    ∧ (runBlockA sa bT4).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r15" → r ≠ "%rbp" → (runBlockA sa bT4).regs r = sa.regs r)
    ∧ (runBlockA sa bT4).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0) := by
  have w : ∀ x ∈ [ix RP (sa.regs "%rsi"), ix RP X1, ix RP X2, ix RP X3],
      ∀ (m : AMem) (o : Int) (v : BitVec 64), o ∈ ([136, 32, 40, 56, 64] : List Int) →
        read64 (write64 m x v) (at' (sa.regs "%rsp") o) = read64 m (at' (sa.regs "%rsp") o) :=
    fun x hx m o v ho => read64_write64_of_disjoint _ _ _ _ (hD x hx o ho)
  have w0 := w (ix RP (sa.regs "%rsi")) (by simp)
  have w1 := w (ix RP X1) (by simp)
  have w2 := w (ix RP X2) (by simp)
  have w3 := w (ix RP X3) (by simp)
  have hsplit : bT4 = bT4.dropLast ++ [.cmp "%rbp" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, bT4, runBlockA_cons, runBlockA_nil, eA_add_imm, eA_sub_imm,
    eA_loadMem, eA_storeMemIdx, eA_storeMem, eA_cmp, eA_cmpMem, upd_apply, String.reduceEq,
    ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte, w0, w1, w2, w3, h136, h32,
      h40, h56, h64]
    rfl
  · simp
  · intro r q1 q2 q3
    simp [q1, q2, q3]
  · simp

/-! ## 3. Separation and the memory invariant -/

/-- The frame words of the function, by offset from the frame base. -/
def subOffs4 : List Int :=
  [-16, -8, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136]

/-- The frame words the trip may overwrite. -/
def scrOffsB : List Int := [-16, 8, 16, 24, 32, 40, 48, 56]

/-- The frame words the invariant reads. -/
def keepOffsB : List Int := [-8, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136]

/-- The `160` bytes of the frame: from `SP - 16` to `SP + 144` (the entry stack pointer). -/
def InFrBS (SP x : BitVec 64) : Prop := (x - at' SP (-16)).toNat < 160

/-- **Word-level separation.** The `n` words of `rp` are pairwise disjoint and disjoint from
    the frame words; word `i` of `rp` is disjoint from the words `j > i` of `ap` and `bp`; the
    words of `ap` and `bp` are disjoint from the frame words. -/
structure SubSep4 (SP RP AP BP : BitVec 64) (n : Nat) : Prop where
  rr : ∀ i j, i < n → j < n → i ≠ j →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix RP (BitVec.ofNat 64 j))
  rs : ∀ i, i < n → ∀ o ∈ subOffs4, Disjoint8 (ix RP (BitVec.ofNat 64 i)) (at' SP o)
  ra : ∀ i j, i < j → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix AP (BitVec.ofNat 64 j))
  rb : ∀ i j, i < j → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix BP (BitVec.ofNat 64 j))
  as : ∀ j, j < n → ∀ o ∈ subOffs4, Disjoint8 (ix AP (BitVec.ofNat 64 j)) (at' SP o)
  bs : ∀ j, j < n → ∀ o ∈ subOffs4, Disjoint8 (ix BP (BitVec.ofNat 64 j)) (at' SP o)
  bound : n < 2 ^ 64
  fr : ∀ o ∈ subOffs4, ∀ x, InRange8 (at' SP o) x → InFrBS SP x

/-- **The memory invariant at limb `k`.** The pointer words, the borrow `C` at `72`, the trip
    index `T` at `64`, the words `saved`, the words `k ≤ j < n` of `ap` and `bp`, and the
    accumulator `R` in the `n` words of `rp`. -/
structure SubMem4 (SP RP AP BP : BitVec 64) (n k : Nat) (A B R : Nat → BitVec 64)
    (C T : BitVec 64) (saved : List (Int × BitVec 64)) (m : AMem) : Prop where
  rp : read64 m (at' SP 136) = RP
  ap : read64 m (at' SP 128) = AP
  bp : read64 m (at' SP (-8)) = BP
  cy : read64 m (at' SP 72) = C
  ti : read64 m (at' SP 64) = T
  saved : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2
  apw : ∀ j, k ≤ j → j < n → read64 m (ix AP (BitVec.ofNat 64 j)) = A j
  bpw : ∀ j, k ≤ j → j < n → read64 m (ix BP (BitVec.ofNat 64 j)) = B j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

/-- The saved words lie at the callee-saved offsets `80`–`120`. -/
def SavedOKB (saved : List (Int × BitVec 64)) : Prop :=
  ∀ e ∈ saved, e.1 ∈ ([80, 88, 96, 104, 112, 120] : List Int)

theorem scrB_far (m : AMem) (SP w : BitVec 64) (o o' : Int) (ho : o ∈ scrOffsB)
    (ho' : o' ∈ keepOffsB) : read64 (write64 m (at' SP o) w) (at' SP o') = read64 m (at' SP o') := by
  have key : ∀ o ∈ scrOffsB, ∀ o' ∈ keepOffsB,
      8 ≤ (o - o').natAbs ∧ (o - o').natAbs ≤ 2 ^ 64 - 8 := by decide
  exact rd_at_ne _ _ _ _ _ (key o ho o' ho').1 (key o ho o' ho').2

theorem scrB_mem {o : Int} (h : o ∈ scrOffsB) : o ∈ subOffs4 := by
  simp only [scrOffsB, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem savedB_keep {saved : List (Int × BitVec 64)} (hsv : SavedOKB saved) :
    ∀ e ∈ saved, e.1 ∈ keepOffsB := by
  intro e he
  have := hsv e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with q | q | q | q | q | q <;> rw [q] <;> decide

theorem savedB_offs {saved : List (Int × BitVec 64)} (hsv : SavedOKB saved) :
    ∀ e ∈ saved, e.1 ∈ subOffs4 := by
  intro e he
  have := hsv e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with q | q | q | q | q | q <;> rw [q] <;> decide

/-- A store to a scratch frame word keeps the invariant. -/
theorem SubMem4.scratch {SP RP AP BP : BitVec 64} {n k : Nat} {A B R : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} (hS : SubSep4 SP RP AP BP n)
    (hsv : SavedOKB saved) {m : AMem} (h : SubMem4 SP RP AP BP n k A B R C T saved m) (o : Int)
    (ho : o ∈ scrOffsB) (w : BitVec 64) :
    SubMem4 SP RP AP BP n k A B R C T saved (write64 m (at' SP o) w) := by
  have hm := scrB_mem ho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrB_far _ _ _ _ _ ho (by decide)]; exact h.rp
  · rw [scrB_far _ _ _ _ _ ho (by decide)]; exact h.ap
  · rw [scrB_far _ _ _ _ _ ho (by decide)]; exact h.bp
  · rw [scrB_far _ _ _ _ _ ho (by decide)]; exact h.cy
  · rw [scrB_far _ _ _ _ _ ho (by decide)]; exact h.ti
  · intro e he
    rw [scrB_far _ _ _ _ _ ho (savedB_keep hsv e he)]; exact h.saved e he
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.as j hjn o hm).symm]
    exact h.apw j hj hjn
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.bs j hjn o hm).symm]
    exact h.bpw j hj hjn
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o hm).symm]
    exact h.rpw i hi

/-- A store to word `p` of `rp` updates the accumulator at `p` and moves the invariant to any
    limb `k' > p`. -/
theorem SubMem4.out {SP RP AP BP : BitVec 64} {n k : Nat} {A B R : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} (hS : SubSep4 SP RP AP BP n)
    (hsv : SavedOKB saved) {m : AMem} (h : SubMem4 SP RP AP BP n k A B R C T saved m)
    {p k' : Nat} (hp : p < n) (hpk : p < k') (hk : k ≤ k') (w : BitVec 64) :
    SubMem4 SP RP AP BP n k' A B (fun i => if i = p then w else R i) C T saved
      (write64 m (ix RP (BitVec.ofNat 64 p)) w) := by
  have far : ∀ a ∈ subOffs4, read64 (write64 m (ix RP (BitVec.ofNat 64 p)) w) (at' SP a)
      = read64 m (at' SP a) :=
    fun a ha => read64_write64_of_disjoint _ _ _ _ (hS.rs p hp a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 136 (by decide)]; exact h.rp
  · rw [far 128 (by decide)]; exact h.ap
  · rw [far (-8) (by decide)]; exact h.bp
  · rw [far 72 (by decide)]; exact h.cy
  · rw [far 64 (by decide)]; exact h.ti
  · intro e he; rw [far e.1 (savedB_offs hsv e he)]; exact h.saved e he
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.ra p j (by omega) hjn)]
    exact h.apw j (by omega) hjn
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rb p j (by omega) hjn)]
    exact h.bpw j (by omega) hjn
  · intro i hi
    by_cases hik : i = p
    · subst hik; simp [read64_write64_same]
    · rw [read64_write64_of_disjoint _ _ _ _ (hS.rr p i hp hi (Ne.symm hik))]
      simp [hik, h.rpw i hi]

/-- A store to the borrow word sets the borrow; a store to the index word sets the index. -/
theorem SubMem4.setCT {SP RP AP BP : BitVec 64} {n k : Nat} {A B R : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} (hS : SubSep4 SP RP AP BP n)
    (hsv : SavedOKB saved) {m : AMem} (h : SubMem4 SP RP AP BP n k A B R C T saved m)
    (c t : BitVec 64) :
    SubMem4 SP RP AP BP n k A B R c t saved (write64 (write64 m (at' SP 72) c) (at' SP 64) t) := by
  refine ⟨?_, ?_, ?_, ?_, rd_at_same _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)]
    exact h.rp
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)]
    exact h.ap
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)]
    exact h.bp
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_same]
  · intro e he
    have := hsv e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with q | q | q | q | q | q <;> rw [q] <;>
      rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)] <;>
      rw [← q] <;> exact h.saved e he
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.as j hjn 64 (by decide)).symm,
      read64_write64_of_disjoint _ _ _ _ (hS.as j hjn 72 (by decide)).symm]
    exact h.apw j hj hjn
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.bs j hjn 64 (by decide)).symm,
      read64_write64_of_disjoint _ _ _ _ (hS.bs j hjn 72 (by decide)).symm]
    exact h.bpw j hj hjn
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 64 (by decide)).symm,
      read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 72 (by decide)).symm]
    exact h.rpw i hi

theorem SubMem4.congr {SP RP AP BP : BitVec 64} {n k : Nat} {A B R R' : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} {m : AMem}
    (h : SubMem4 SP RP AP BP n k A B R C T saved m) (hR : ∀ i, i < n → R i = R' i) :
    SubMem4 SP RP AP BP n k A B R' C T saved m :=
  ⟨h.rp, h.ap, h.bp, h.cy, h.ti, h.saved, h.apw, h.bpw, fun i hi => (h.rpw i hi).trans (hR i hi)⟩

/-- The memory `m'` agrees with `m` outside the frame bytes and the first `n` words of `rp`. -/
def KeepsB (SP RP : BitVec 64) (n : Nat) (m m' : AMem) : Prop :=
  ∀ x, ¬ InFrBS SP x → ¬ InOutB RP n x → m' x = m x

theorem KeepsB.refl {SP RP : BitVec 64} {n : Nat} (m : AMem) : KeepsB SP RP n m m :=
  fun _ _ _ => rfl

theorem KeepsB.trans {SP RP : BitVec 64} {n : Nat} {m m' m'' : AMem} (h : KeepsB SP RP n m m')
    (h' : KeepsB SP RP n m' m'') : KeepsB SP RP n m m'' :=
  fun x a b => (h' x a b).trans (h x a b)

theorem KeepsB.slot {SP RP AP BP : BitVec 64} {n : Nat} (hS : SubSep4 SP RP AP BP n)
    {m m' : AMem} (o : Int) (ho : o ∈ subOffs4) (v : BitVec 64) (h : KeepsB SP RP n m m') :
    KeepsB SP RP n m (write64 m' (at' SP o) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => a (hS.fr o ho x hr))]; exact h x a b

theorem KeepsB.out {SP RP : BitVec 64} {n : Nat} {m m' : AMem} (p : Nat) (hp : p < n)
    (v : BitVec 64) (h : KeepsB SP RP n m m') :
    KeepsB SP RP n m (write64 m' (ix RP (BitVec.ofNat 64 p)) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => b ⟨p, hp, hr⟩)]; exact h x a b

/-! ## 4. One trip -/

/-- The registers a trip writes. -/
def sbTripRegs4 : List String :=
  ["%rsi", "%r8", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15", "%rdi", "%rax", "%rdx",
    "%rcx", "%rbp"]

/-- The trip's word function at trip `t` of the operands `A`, `B` from the borrow `C`. -/
def bq4 (A B : Nat → BitVec 64) (C : BitVec 64) (t : Nat) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  subTrip4 (A (4 * t)) (A (4 * t + 1)) (A (4 * t + 2)) (A (4 * t + 3))
    (B (4 * t)) (B (4 * t + 1)) (B (4 * t + 2)) (B (4 * t + 3)) C

/-- **One trip is `subTrip4` on the four limbs.** From a state at the head of trip `t` with
    `4t + 4 ≤ n`, the invariant at limb `4t`, the borrow `C ≤ 1` in the frame word `72` and the
    trip index `t` in the frame word `64`, `runBlockA` of the trip writes the four limbs of
    `subTrip4` at `4t`…`4t + 3`, its borrow at `72` and `t + 1` at `64`, moves the invariant to
    limb `4t + 4`, steps the count, writes no register outside `sbTripRegs4`, and sets the zero
    flag exactly when the decremented count is zero. -/
theorem sb4_trip {SP RP AP BP : BitVec 64} {n : Nat} {A B R : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : SubSep4 SP RP AP BP n) (hsv : SavedOKB saved)
    (t : Nat) (ht : 4 * t + 4 ≤ n) (hc : C.toNat ≤ 1) (sa : AState) (hrsp : sa.regs "%rsp" = SP)
    (hM : SubMem4 SP RP AP BP n (4 * t) A B R C (BitVec.ofNat 64 t) saved sa.mem) :
    SubMem4 SP RP AP BP n (4 * t + 4) A B
        (upd4 R t (bq4 A B C t).1 (bq4 A B C t).2.1 (bq4 A B C t).2.2.1 (bq4 A B C t).2.2.2.1)
        (bq4 A B C t).2.2.2.2 (BitVec.ofNat 64 (t + 1)) saved (runBlockA sa subU4FBody).mem
    ∧ (runBlockA sa subU4FBody).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ∉ sbTripRegs4 → (runBlockA sa subU4FBody).regs r = sa.regs r)
    ∧ (runBlockA sa subU4FBody).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0)
    ∧ KeepsB SP RP n sa.mem (runBlockA sa subU4FBody).mem := by
  have h0 : 4 * t < n := by omega
  have h1 : 4 * t + 1 < n := by omega
  have h2 : 4 * t + 2 < n := by omega
  have h3 : 4 * t + 3 < n := by omega
  rw [subU4FBody_eq]
  simp only [runBlockA_append]
  -- indices
  obtain ⟨iSi, iM, fI⟩ := bI4_run sa t (by rw [hrsp]; exact hM.ti)
  generalize hs1 : runBlockA sa bI4 = s1 at iSi iM fI
  rw [hrsp] at iM
  have e1sp : s1.regs "%rsp" = SP :=
    (fI _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrsp
  have e1bp : s1.regs "%rbp" = sa.regs "%rbp" :=
    fI _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have M1 : SubMem4 SP RP AP BP n (4 * t) A B R C (BitVec.ofNat 64 t) saved s1.mem := by
    rw [iM]
    iterate 3 refine SubMem4.scratch hS hsv ?_ _ (by decide) _
    exact hM
  have r32 : read64 s1.mem (at' SP 32) = BitVec.ofNat 64 (4 * t + 1) := by
    rw [iM]; simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte]
  have r40 : read64 s1.mem (at' SP 40) = BitVec.ofNat 64 (4 * t + 2) := by
    rw [iM]; simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte]
  have r56 : read64 s1.mem (at' SP 56) = BitVec.ofNat 64 (4 * t + 3) := by
    rw [iM]; simp (disch := decide) only [rd_at, ↓reduceIte]
  have K1 : KeepsB SP RP n sa.mem s1.mem := by
    rw [iM]
    iterate 3 refine KeepsB.slot hS _ (by decide) _ ?_
    exact KeepsB.refl _
  -- compute
  obtain ⟨cDx, cCx, cAx, cDi, c8, fC, mC⟩ := bC4_run s1 AP BP (BitVec.ofNat 64 (4 * t + 1))
    (BitVec.ofNat 64 (4 * t + 2)) (BitVec.ofNat 64 (4 * t + 3)) C
    (A (4 * t)) (A (4 * t + 1)) (A (4 * t + 2)) (A (4 * t + 3))
    (B (4 * t)) (B (4 * t + 1)) (B (4 * t + 2)) (B (4 * t + 3)) hc
    (by rw [e1sp]; exact M1.ap) (by rw [e1sp]; exact M1.bp) (by rw [e1sp]; exact r32)
    (by rw [e1sp]; exact r40) (by rw [e1sp]; exact r56) (by rw [e1sp]; exact M1.cy)
    (by rw [iSi]; exact M1.apw _ le_rfl h0) (by rw [iSi]; exact M1.bpw _ le_rfl h0)
    (M1.apw _ (by omega) h1) (M1.bpw _ (by omega) h1) (M1.apw _ (by omega) h2)
    (M1.bpw _ (by omega) h2) (M1.apw _ (by omega) h3) (M1.bpw _ (by omega) h3)
    (by
      intro x hx o ho
      have hm : o ∈ subOffs4 := by revert ho; decide +revert
      rw [e1sp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hS.bs _ h2 o hm).symm
      · exact (hS.as _ h3 o hm).symm
      · exact (hS.bs _ h3 o hm).symm)
  generalize hs2 : runBlockA s1 bC4 = s2 at cDx cCx cAx cDi c8 fC mC
  rw [e1sp] at mC
  have M2 := mC ▸ (M1.scratch hS hsv 24 (by decide) (A (4 * t + 2))).scratch hS hsv 48 (by decide)
    (A (4 * t + 3))
  have K2 : KeepsB SP RP n sa.mem s2.mem := by
    rw [mC]; exact KeepsB.slot hS 48 (by decide) _ (KeepsB.slot hS 24 (by decide) _ K1)
  have e2sp : s2.regs "%rsp" = SP := (fC _ (by decide)).trans e1sp
  have e2si : s2.regs "%rsi" = BitVec.ofNat 64 (4 * t) := (fC _ (by decide)).trans iSi
  have e2bp : s2.regs "%rbp" = sa.regs "%rbp" := (fC _ (by decide)).trans e1bp
  have rd2 : ∀ o', o' ∈ ([32, 40, 56] : List Int) →
      read64 s2.mem (at' SP o') = read64 s1.mem (at' SP o') := by
    intro o' ho'
    rw [mC, rd_at_ne _ _ _ _ _ (by revert o'; decide) (by revert o'; decide)]
    exact rd_at_ne _ _ _ _ _ (by revert o'; decide) (by revert o'; decide)
  -- tail
  obtain ⟨tm, tbp, fT, tz⟩ := bT4_run s2 RP (BitVec.ofNat 64 (4 * t + 1))
    (BitVec.ofNat 64 (4 * t + 2)) (BitVec.ofNat 64 (4 * t + 3)) (BitVec.ofNat 64 t)
    (by rw [e2sp]; exact M2.rp) (by rw [e2sp, rd2 32 (by decide)]; exact r32)
    (by rw [e2sp, rd2 40 (by decide)]; exact r40) (by rw [e2sp, rd2 56 (by decide)]; exact r56)
    (by rw [e2sp]; exact M2.ti)
    (by
      intro x hx o ho
      have hm : o ∈ subOffs4 := by revert ho; decide +revert
      rw [e2sp]
      rw [e2si] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hS.rs _ h0 o hm
      · exact hS.rs _ h1 o hm
      · exact hS.rs _ h2 o hm
      · exact hS.rs _ h3 o hm)
  generalize hs3 : runBlockA s2 bT4 = s3 at tm tbp fT tz
  rw [e2sp, e2si] at tm
  have hq : bq4 A B C t
      = (s2.regs "%rdx", s2.regs "%rcx", s2.regs "%rax", s2.regs "%rdi", s2.regs "%r8") := by
    rw [cDx, cCx, cAx, cDi, c8]; rfl
  rw [hq]
  have e1 : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by simp [BitVec.ofNat_add]
  refine ⟨?_, by rw [tbp, e2bp], ?_, by rw [tz, e2bp], ?_⟩
  · rw [tm, e1]
    refine (((((M2.out hS hsv h0 (by omega) (by omega) _).out hS hsv h1 (by omega) le_rfl _).out
      hS hsv h2 (by omega) le_rfl _).out hS hsv h3 (by omega) le_rfl _).setCT hS hsv
      _ _).congr ?_
    intro i hi
    simp only [upd4]
  · intro r hr
    have hr' := hr
    simp only [sbTripRegs4, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨q1, q2, q3, q4', q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ := hr'
    rw [fT r q8 q9 q14, fC r (by simp [q2, q3, q4', q5, q6, q7, q8, q9, q10, q11, q12, q13]),
      fI r q1 q2 q3 q4' q5 q9]
  · rw [tm]
    exact KeepsB.slot hS 64 (by decide) _ (KeepsB.slot hS 72 (by decide) _
      (KeepsB.out _ h3 _ (KeepsB.out _ h2 _ (KeepsB.out _ h1 _ (KeepsB.out _ h0 _ K2)))))

/-! ## 5. The word model of the loop -/

/-- One trip of the model on `(accumulator, borrow)`. -/
def sb4Step (A B : Nat → BitVec 64) (st : (Nat → BitVec 64) × BitVec 64) (t : Nat) :
    (Nat → BitVec 64) × BitVec 64 :=
  (upd4 st.1 t (bq4 A B st.2 t).1 (bq4 A B st.2 t).2.1 (bq4 A B st.2 t).2.2.1
      (bq4 A B st.2 t).2.2.2.1,
    (bq4 A B st.2 t).2.2.2.2)

/-- `k` trips of the model. -/
def sb4Fold (A B : Nat → BitVec 64) (k : Nat) (st : (Nat → BitVec 64) × BitVec 64) :
    (Nat → BitVec 64) × BitVec 64 :=
  (List.range k).foldl (sb4Step A B) st

theorem sb4Fold_succ (A B : Nat → BitVec 64) (k : Nat) (st : (Nat → BitVec 64) × BitVec 64) :
    sb4Fold A B (k + 1) st = sb4Step A B (sb4Fold A B k st) k := by
  simp [sb4Fold, List.range_succ, List.foldl_append]

/-- **The value of the model.** After `k` trips from `(R0, C0)` with `C0 ≤ 1`, the words `≥ 4k`
    are those of `R0`, `value(R[0..4k)) + value(B[0..4k)) + C0 = value(A[0..4k)) + C · B^(4k)`,
    and `C ≤ 1`. -/
theorem sb4Fold_val (A B R0 : Nat → BitVec 64) (C0 : BitVec 64) (hc0 : C0.toNat ≤ 1) :
    ∀ k, (∀ i, 4 * k ≤ i → (sb4Fold A B k (R0, C0)).1 i = R0 i)
      ∧ bignumVal ((List.range (4 * k)).map (sb4Fold A B k (R0, C0)).1)
          + bignumVal ((List.range (4 * k)).map B) + C0.toNat
        = bignumVal ((List.range (4 * k)).map A)
          + (sb4Fold A B k (R0, C0)).2.toNat * (2 ^ 64) ^ (4 * k)
      ∧ (sb4Fold A B k (R0, C0)).2.toNat ≤ 1 := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ => rfl, by simp [sb4Fold, bignumVal], by simpa [sb4Fold] using hc0⟩
  | succ k ih =>
      obtain ⟨hf, hv, hc⟩ := ih
      rw [sb4Fold_succ]
      generalize sb4Fold A B k (R0, C0) = st at hf hv hc
      obtain ⟨hq, hq1⟩ := subTrip4_val (A (4 * k)) (A (4 * k + 1)) (A (4 * k + 2))
        (A (4 * k + 3)) (B (4 * k)) (B (4 * k + 1)) (B (4 * k + 2)) (B (4 * k + 3)) st.2 hc
      refine ⟨?_, ?_, hq1⟩
      · intro i hi
        simp only [sb4Step, upd4, show ¬ (i = 4 * k + 3) from by omega,
          show ¬ (i = 4 * k + 2) from by omega, show ¬ (i = 4 * k + 1) from by omega,
          show ¬ (i = 4 * k) from by omega, ite_false]
        exact hf i (by omega)
      · have h4 : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by omega
        simp only [sb4Step]
        rw [h4]
        simp only [bignumVal_range_succ]
        rw [bignumVal_congr (upd4 st.1 k _ _ _ _) st.1 (4 * k) (fun i hi => by
          simp only [upd4, show ¬ (i = 4 * k + 3) from by omega,
            show ¬ (i = 4 * k + 2) from by omega, show ¬ (i = 4 * k + 1) from by omega,
            show ¬ (i = 4 * k) from by omega, ite_false])]
        simp only [upd4, show ¬ (4 * k = 4 * k + 3) from by omega,
          show ¬ (4 * k = 4 * k + 2) from by omega, show ¬ (4 * k = 4 * k + 1) from by omega,
          show ¬ (4 * k + 1 = 4 * k + 3) from by omega, show ¬ (4 * k + 1 = 4 * k + 2) from by omega,
          show ¬ (4 * k + 2 = 4 * k + 3) from by omega, ite_false, ite_true]
        simp only [bq4]
        generalize (subTrip4 (A (4 * k)) (A (4 * k + 1)) (A (4 * k + 2)) (A (4 * k + 3))
          (B (4 * k)) (B (4 * k + 1)) (B (4 * k + 2)) (B (4 * k + 3)) st.2) = q at hq ⊢
        have hp : ∀ j, ((2 : Nat) ^ 64) ^ (4 * k + j) = ((2 : Nat) ^ 64) ^ (4 * k) * (2 ^ 64) ^ j :=
          fun j => pow_add _ _ _
        rw [show 4 * k + 1 + 1 = 4 * k + 2 by omega, show 4 * k + 2 + 1 = 4 * k + 3 by omega,
          show 4 * k + 3 + 1 = 4 * k + 4 by omega, hp 1, hp 2, hp 3, hp 4]
        generalize ((2 : Nat) ^ 64) ^ (4 * k) = P at hv ⊢
        generalize (2 : Nat) ^ 64 = W at hq hv ⊢
        linear_combination hv + P * hq

/-! ## 6. The loop -/

theorem subU4FDec_body : subU4FDec = (subU4FPre.map RInstr.op ++ [RInstr.jcc 4 128])
      ++ subU4FBody.map RInstr.op ++ ([RInstr.jcc 5 23] ++ subU4FPost.map RInstr.op ++ [RInstr.ret]) := by
  kernel_rfl

theorem subU4FDec_pre : subU4FDec = ([] : List RInstr) ++ subU4FPre.map RInstr.op
      ++ ([RInstr.jcc 4 128] ++ subU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]
        ++ subU4FPost.map RInstr.op ++ [RInstr.ret]) := by
  simp only [subU4FDec, List.append_assoc, List.nil_append]

theorem subU4FDec_post : subU4FDec = (subU4FPre.map RInstr.op ++ [RInstr.jcc 4 128]
      ++ subU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]) ++ subU4FPost.map RInstr.op ++ [RInstr.ret] := by
  kernel_rfl

theorem reachB_body (s : AState) :
    Reaches aMachine subU4FDec 23 s 127 (runBlockA s subU4FBody) := by
  have h := reaches_ops aMachine (subU4FPre.map RInstr.op ++ [RInstr.jcc 4 128]) subU4FBody
    ([RInstr.jcc 5 23] ++ subU4FPost.map RInstr.op ++ [RInstr.ret]) s
  have l1 : (subU4FPre.map RInstr.op ++ [RInstr.jcc 4 128]).length = 23 := by kernel_rfl
  have l2 : subU4FBody.length = 104 := by kernel_rfl
  rw [aMachine_runBlock, ← subU4FDec_body, l1, l2] at h
  exact h

theorem reachB_pre (s : AState) : Reaches aMachine subU4FDec 0 s 22 (runBlockA s subU4FPre) := by
  have h := reaches_ops aMachine [] subU4FPre
    ([RInstr.jcc 4 128] ++ subU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]
      ++ subU4FPost.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← subU4FDec_pre] at h
  exact h

theorem reachB_post (s : AState) :
    Reaches aMachine subU4FDec 128 s 136 (runBlockA s subU4FPost) := by
  have h := reaches_ops aMachine (subU4FPre.map RInstr.op ++ [RInstr.jcc 4 128]
      ++ subU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]) subU4FPost [RInstr.ret] s
  have l1 : (subU4FPre.map RInstr.op ++ [RInstr.jcc 4 128] ++ subU4FBody.map RInstr.op
      ++ [RInstr.jcc 5 23]).length = 128 := by kernel_rfl
  have l2 : subU4FPost.length = 8 := by kernel_rfl
  rw [aMachine_runBlock, ← subU4FDec_post, l1, l2] at h
  exact h

theorem subU4FDec_22 : subU4FDec[22]? = some (.jcc 4 128) := rfl
theorem subU4FDec_127 : subU4FDec[127]? = some (.jcc 5 23) := rfl
theorem subU4FDec_136 : subU4FDec[136]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips.** From index `23` with the count `k > 0`, the
    carry `0` and the trip index `0` in the frame, the machine reaches index `128` with `sb4Fold`
    in the words of `rp` and its borrow at `72`. -/
theorem sb4_loop {SP RP AP BP : BitVec 64} {k : Nat} {A B R0 : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : SubSep4 SP RP AP BP (4 * k)) (hsv : SavedOKB saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP)
    (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 k)
    (hM : SubMem4 SP RP AP BP (4 * k) 0 A B R0 0#64 (BitVec.ofNat 64 0) saved s0.mem) :
    ∃ s', Reaches aMachine subU4FDec 23 s0 128 s'
      ∧ (∀ r, r ∉ sbTripRegs4 → s'.regs r = s0.regs r)
      ∧ SubMem4 SP RP AP BP (4 * k) (4 * k) A B (sb4Fold A B k (R0, 0#64)).1
          (sb4Fold A B k (R0, 0#64)).2 (BitVec.ofNat 64 k) saved s'.mem
      ∧ KeepsB SP RP (4 * k) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ sbTripRegs4 → s.regs r = s0.regs r) ∧ s.regs "%rbp" = BitVec.ofNat 64 (k - t)
      ∧ SubMem4 SP RP AP BP (4 * k) (4 * t) A B (sb4Fold A B t (R0, 0#64)).1
          (sb4Fold A B t (R0, 0#64)).2 (BitVec.ofNat 64 t) saved s.mem
      ∧ KeepsB SP RP (4 * k) s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine subU4FDec 23 s 127 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, hbp, hm, hkp⟩
    have hc := (sb4Fold_val A B R0 0#64 (by decide) t).2.2
    obtain ⟨M', ebp, f', z', kp'⟩ := sb4_trip hS hsv t (by omega) hc s
      ((hf _ (by simp [sbTripRegs4])).trans hrsp) hm
    have hbp' : s.regs "%rbp" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [hbp]; exact congrArg _ (by omega)
    refine ⟨runBlockA s subU4FBody, reachB_body s, ?_, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s subU4FBody).view.flagB (·.zf) = _
      rw [z', hbp', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [ebp, hbp', cnt_dec]; congr 1
    · rw [sb4Fold_succ, show 4 * (t + 1) = 4 * t + 4 by omega]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, by simpa using hrbp, by simpa [sb4Fold] using hM, KeepsB.refl _⟩
  obtain ⟨s', hr, hf, -, hm, hkp⟩ :=
    reaches_doWhile aMachine subU4FDec 23 127 subU4FDec_127 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hm, hkp⟩

/-! ## 7. Prologue and epilogue -/

/-- The callee-saved words the prologue stores. -/
def sb4SavedOf (s0 : AState) : List (Int × BitVec 64) :=
  [(120, s0.regs "%rbx"), (112, s0.regs "%rbp"), (104, s0.regs "%r12"), (96, s0.regs "%r13"),
    (88, s0.regs "%r14"), (80, s0.regs "%r15")]

theorem sb4SavedOf_ok (s0 : AState) : SavedOKB (sb4SavedOf s0) := by
  intro e he
  simp only [sb4SavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The array part of the invariant at the entry. -/
structure ArrOKB (RP AP BP : BitVec 64) (n : Nat) (R A B : Nat → BitVec 64) (m : AMem) : Prop where
  apw : ∀ j, j < n → read64 m (ix AP (BitVec.ofNat 64 j)) = A j
  bpw : ∀ j, j < n → read64 m (ix BP (BitVec.ofNat 64 j)) = B j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

theorem ArrOKB.slot {SP RP AP BP : BitVec 64} {n : Nat} {R A B : Nat → BitVec 64} {m : AMem}
    (hS : SubSep4 SP RP AP BP n) (o : Int) (ho : o ∈ subOffs4) (v : BitVec 64)
    (h : ArrOKB RP AP BP n R A B m) : ArrOKB RP AP BP n R A B (write64 m (at' SP o) v) where
  apw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.as j hj o ho).symm]; exact h.apw j hj
  bpw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.bs j hj o ho).symm]; exact h.bpw j hj
  rpw i hi := by rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o ho).symm]; exact h.rpw i hi

/-- **The prologue.** From the entry state, the frame base is `%rsp - 144`, `%rbp` holds the
    block count `k`, the invariant holds at limb `0` with the carry `0`, the trip index `0`, the
    entry words and the callee-saved registers saved, and the zero flag says whether `k = 0`. -/
theorem preB_run (s0 : AState) (n k : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hS : SubSep4 (at' (s0.regs "%rsp") (-144)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      n) :
    (runBlockA s0 subU4FPre).regs "%rsp" = at' (s0.regs "%rsp") (-144)
    ∧ (runBlockA s0 subU4FPre).regs "%rbp" = BitVec.ofNat 64 k
    ∧ SubMem4 (at' (s0.regs "%rsp") (-144)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n 0
        (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
        (wordsOf s0.mem (s0.regs "%rdi")) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (sb4SavedOf s0)
        (runBlockA s0 subU4FPre).mem
    ∧ (runBlockA s0 subU4FPre).view.flagB (·.zf) = decide (BitVec.ofNat 64 k = 0)
    ∧ KeepsB (at' (s0.regs "%rsp") (-144)) (s0.regs "%rdi") n s0.mem
        (runBlockA s0 subU4FPre).mem := by
  have arr0 : ArrOKB (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi"))
      (wordsOf s0.mem (s0.regs "%rdx")) s0.mem :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hA : ArrOKB (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi"))
      (wordsOf s0.mem (s0.regs "%rdx")) (runBlockA s0 subU4FPre).mem ∧
      KeepsB (at' (s0.regs "%rsp") (-144)) (s0.regs "%rdi") n s0.mem
        (runBlockA s0 subU4FPre).mem := by
    simp only [subU4FPre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_lea_self,
      eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
    generalize at' (s0.regs "%rsp") (-144) = SP at hS ⊢
    constructor
    · iterate 14 refine ArrOKB.slot hS _ (by decide) _ ?_
      exact arr0
    · iterate 14 refine KeepsB.slot hS _ (by decide) _ ?_
      exact KeepsB.refl _
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j _ hj => hA.1.apw j hj,
    fun j _ hj => hA.1.bpw j hj, fun i hi => hA.1.rpw i hi⟩, ?_, hA.2⟩
  all_goals
    have hsplit : subU4FPre = subU4FPre.dropLast ++ [.cmp "%rbp" (.imm 0)] := rfl
    rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil]
  all_goals try rw [cmp0_zf]
  all_goals
    simp only [List.dropLast, subU4FPre, runBlockA_cons, runBlockA_nil, eA_mov_reg,
      eA_lea_self, eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply,
      String.reduceEq, ↓reduceIte]
  all_goals generalize at' (s0.regs "%rsp") (-144) = SP at hS ⊢
  all_goals first
    | (simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte, hrcx]; done)
    | (intro e he
       simp only [sb4SavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte])

/-- **The epilogue.** The borrow is loaded from the frame word `72` into `%rax`, the
    callee-saved registers are reloaded and the frame is released; the memory is unchanged. -/
theorem postB_run (s0 s : AState) (SP : BitVec 64) (hrsp : s.regs "%rsp" = SP)
    (hsv : ∀ e ∈ sb4SavedOf s0, read64 s.mem (at' SP e.1) = e.2) :
    (runBlockA s subU4FPost).regs "%rsp" = at' SP 144
    ∧ (∀ R ∈ calleeSavedL, (runBlockA s subU4FPost).regs R = s0.regs R)
    ∧ (runBlockA s subU4FPost).regs "%rax" = read64 s.mem (at' SP 72)
    ∧ (runBlockA s subU4FPost).mem = s.mem := by
  simp only [subU4FPost, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_lea_self, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨by rw [hrsp], ?_, by rw [hrsp], trivial⟩
  intro R hR
  simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
  have h := fun o v (h : (o, v) ∈ sb4SavedOf s0) => hsv (o, v) h
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [String.reduceEq, ↓reduceIte] <;>
    rw [hrsp] <;> exact h _ _ (by simp [sb4SavedOf])

theorem at'_at'144 (E : BitVec 64) : at' (at' E (-144)) 144 = E := by
  simp only [at']
  rw [BitVec.add_assoc, ← BitVec.ofInt_add]
  simp

/-! ## 8. The run of the program -/

/-- **`mpn_sub_n_u4_loop_owned` halts with the sub fold in `rp` and its borrow in `%rax`.** From
    an entry state with `rp`, `ap`, `bp` and the block count `k` in `%rdi`, `%rsi`, `%rdx`,
    `%rcx` and the `4k` words separated (`SubSep4`, frame base `%rsp - 144`), the machine runs the
    decoded program to its `ret` with the `4k` words of `rp` holding `sb4Fold` of the entry words
    from borrow `0`, `%rax` its borrow, `%rsp` and the callee-saved registers as at the entry, and
    the memory outside the frame bytes and the `4k` words of `rp` as at the entry. -/
theorem sb4_halts (s0 : AState) (k : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hS : SubSep4 (at' (s0.regs "%rsp") (-144)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      (4 * k)) :
    ∃ s', Halts aMachine subU4FDec 0 s0 s'
      ∧ (∀ i, i < 4 * k → wordsOf s'.mem (s0.regs "%rdi") i
          = (sb4Fold (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx")) k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 i)
      ∧ s'.regs "%rax" = (sb4Fold (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
              k (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ KeepsB (at' (s0.regs "%rsp") (-144)) (s0.regs "%rdi") (4 * k) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, pbp, pM, pz, pk⟩ := preB_run s0 (4 * k) k hrcx hS
  generalize hs1 : runBlockA s0 subU4FPre = s1 at p1 pbp pM pz pk
  have hr1 : Reaches aMachine subU4FDec 0 s0 22 s1 := hs1 ▸ reachB_pre s0
  obtain ⟨s2, hr2, e2, M2, K2⟩ : ∃ s2, Reaches aMachine subU4FDec 0 s0 128 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-144)
      ∧ SubMem4 (at' (s0.regs "%rsp") (-144)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
          (4 * k) (4 * k) (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
          (sb4Fold (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx")) k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1
          (sb4Fold (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx")) k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2 (BitVec.ofNat 64 k) (sb4SavedOf s0)
          s2.mem
      ∧ KeepsB (at' (s0.regs "%rsp") (-144)) (s0.regs "%rdi") (4 * k) s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [sb4Fold] using pM, pk⟩
      rw [step_je aMachine subU4FDec 22 128 s1 subU4FDec_22]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine subU4FDec 22 s1 = some (.go 23 s1) := by
        rw [step_je aMachine subU4FDec 22 128 s1 subU4FDec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, M2, K2⟩ := sb4_loop hS (sb4SavedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 pbp pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-144) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4'⟩ := postB_run s0 s2 _ e2 M2.saved
  refine ⟨runBlockA s2 subU4FPost, halts_of_reaches (hr2.trans (reachB_post s2)) subU4FDec_136,
    ?_, by rw [q3]; exact M2.cy, by rw [q1, at'_at'144], q2, by rw [q4']; exact K2⟩
  intro i hi
  rw [wordsOf, q4']
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU4FBytesValue
