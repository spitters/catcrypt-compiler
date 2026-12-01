/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU4FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FBytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The four-limb `add_n` without the `ADC` rewrite on the address machine

The decoded program `MpnAddU4FShipped.addU4FDec` is run on the address machine `aMachine`.
One trip adds the limbs `a₀…a₃` of `ap` and `b₀…b₃` of `bp` at `4t`…`4t + 3` with the carry
`c ≤ 1` kept in the frame word `48`: the seed `adcx c, 2^64 - 1` at carry-in `0` sets the carry
flag to `c = 1`, one `adcx` chain of four windows gives the sum limbs (`addTrip4`), and `adcx` of
two zero words gives the carry word. The words of `ap` and `bp` are read before the trip stores,
so `rp` may coincide with `ap` or `bp` (the separation asks `rp[i]` apart from `ap[j]`, `bp[j]`
only for `i < j`, as run 1's `MpnAddU2BytesValue.U2Sep`).

## Main results

* `addTrip4_val`: `w₀ + w₁B + w₂B² + w₃B³ + c'·B⁴ = a + b + c` on the four limbs, `c' ≤ 1`.
* `ad4_trip`: one trip of the decoded loop is `addTrip4` on the four limbs.
* `ad4_halts`: from every entry state with the words separated, the machine halts at the `ret`
  with the fold `ad4Fold` of the entry words in `rp` and its carry in `%rax`.
* `ad4Fold_val`: `value(rp'[0..4k)) + c·B^(4k) = value(ap[0..4k)) + value(bp[0..4k))`.

Elaborating this module takes about 21 s: the segment lemmas execute the 78 instructions of the
trip symbolically with `simp`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU4FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx seed_cf cw_decide)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_add eA_add_imm eA_sub_imm eA_imul
   eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf rd_at_ne
   rd_at_same)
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
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU4FShipped

/-! ## 1. The word function of a trip -/

/-- The four-limb add trip on words: the limbs `(w₀, w₁, w₂, w₃)` and the carry word, from the
    carry word `c`. -/
def addTrip4 (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let x1 := waddcarry a0 b0 (decide (c.toNat = 1))
  let x2 := waddcarry a1 b1 x1.1
  let x3 := waddcarry a2 b2 x2.1
  let x4 := waddcarry a3 b3 x3.1
  (x1.2, x2.2, x3.2, x4.2, cw x4.1)

/-- **The four-limb add trip computes `a + b + c`.** -/
theorem addTrip4_val (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64) (hc : c.toNat ≤ 1) :
    let q := addTrip4 a0 a1 a2 a3 b0 b1 b2 b3 c
    q.1.toNat + q.2.1.toNat * 2 ^ 64 + q.2.2.1.toNat * (2 ^ 64) ^ 2
        + q.2.2.2.1.toNat * (2 ^ 64) ^ 3 + q.2.2.2.2.toNat * (2 ^ 64) ^ 4
      = a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * (2 ^ 64) ^ 2 + a3.toNat * (2 ^ 64) ^ 3
        + (b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * (2 ^ 64) ^ 2 + b3.toNat * (2 ^ 64) ^ 3)
        + c.toNat
    ∧ q.2.2.2.2.toNat ≤ 1 := by
  intro q
  simp only [q, addTrip4]
  have x1 := waddcarry_val a0 b0 (decide (c.toNat = 1))
  rw [cw_decide c hc] at x1
  generalize waddcarry a0 b0 (decide (c.toNat = 1)) = X1 at *
  have x2 := waddcarry_val a1 b1 X1.1
  generalize waddcarry a1 b1 X1.1 = X2 at *
  have x3 := waddcarry_val a2 b2 X2.1
  generalize waddcarry a2 b2 X2.1 = X3 at *
  have x4 := waddcarry_val a3 b3 X3.1
  generalize waddcarry a3 b3 X3.1 = X4 at *
  refine ⟨?_, cw_le _⟩
  norm_num at *
  omega

/-- The seed: `adcx` of a carry word `c ≤ 1` with `2^64 - 1` at carry-in `0` carries exactly when
    `c = 1`. -/
theorem seedW (c : BitVec 64) (hc : c.toNat ≤ 1) :
    (waddcarry c (BitVec.ofNat 64 18446744073709551615) false).1 = decide (c.toNat = 1) := by
  have h := seed_cf c hc
  rw [x86_ADCX_eq] at h
  exact Option.some.inj h

/-! ## 2. The segments of the trip -/

/-- The indices: `%rsi := 4t`, and `4t + j` into the frame words `24`, `32`, `40` (indices `23`–`41`). -/
def dI4 : List (JInstr 64) :=
  [ .mov "%rsi" (.imm 4)
  , .loadMem "%r8" "%rsp" 56
  , .imul "%r8" (.reg "%rsi")
  , .mov "%rsi" (.reg "%r8")
  , .mov "%r8" (.imm 1)
  , .mov "%r9" (.reg "%rsi")
  , .add "%r9" (.reg "%r8")
  , .mov "%r15" (.reg "%r9")
  , .storeMem "%rsp" 24 (.reg "%r15")
  , .mov "%r9" (.imm 2)
  , .mov "%r10" (.reg "%rsi")
  , .add "%r10" (.reg "%r9")
  , .mov "%r15" (.reg "%r10")
  , .storeMem "%rsp" 32 (.reg "%r15")
  , .mov "%r10" (.imm 3)
  , .mov "%r11" (.reg "%rsi")
  , .add "%r11" (.reg "%r10")
  , .mov "%r15" (.reg "%r11")
  , .storeMem "%rsp" 40 (.reg "%r15") ]

/-- The loads, the carry seed and the chain (indices `42`–`80`). -/
def dC4 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 112
  , .loadMemIdx "%r11" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" (-8)
  , .loadMemIdx "%r12" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" 112
  , .loadMem "%r15" "%rsp" 24
  , .loadMemIdx "%r13" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" (-8)
  , .loadMem "%r15" "%rsp" 24
  , .loadMemIdx "%rdi" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 112
  , .loadMem "%r15" "%rsp" 32
  , .loadMemIdx "%rax" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" (-8)
  , .loadMem "%r15" "%rsp" 32
  , .loadMemIdx "%r10" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 112
  , .loadMem "%r15" "%rsp" 40
  , .loadMemIdx "%r9" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" (-8)
  , .loadMem "%r15" "%rsp" 40
  , .loadMemIdx "%r15" "%r14" "%r15" 8
  , .storeMem "%rsp" 0 (.reg "%r15")
  , .mov "%rdx" (.imm 18446744073709551615)
  , .mov "%rcx" (.imm 0)
  , .loadMem "%r8" "%rsp" 48
  , .bt "%rcx" (.imm 0)
  , .adcx "%r8" (.reg "%rdx")
  , .mov "%rcx" (.reg "%r11")
  , .adcx "%rcx" (.reg "%r12")
  , .mov "%r8" (.reg "%r13")
  , .adcx "%r8" (.reg "%rdi")
  , .mov "%rdx" (.reg "%rax")
  , .adcx "%rdx" (.reg "%r10")
  , .mov "%rax" (.reg "%r9")
  , .adcxMem "%rax" "%rsp" 0
  , .mov "%rdi" (.imm 0)
  , .mov "%r9" (.reg "%rdi")
  , .adcx "%r9" (.reg "%rdi") ]

/-- The four stores, the carry and index steps, the count step and the compares (indices `81`–`100`). -/
def dT4 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 120
  , .storeMemIdx "%r14" "%rsi" 8 (.reg "%rcx")
  , .loadMem "%r14" "%rsp" 120
  , .loadMem "%r15" "%rsp" 24
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%r8")
  , .loadMem "%r14" "%rsp" 120
  , .loadMem "%r15" "%rsp" 32
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%rdx")
  , .loadMem "%r14" "%rsp" 120
  , .loadMem "%r15" "%rsp" 40
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%rax")
  , .storeMem "%rsp" 48 (.reg "%r9")
  , .loadMem "%r15" "%rsp" 56
  , .add "%r15" (.imm 1)
  , .storeMem "%rsp" 56 (.reg "%r15")
  , .sub "%rbp" (.imm 1)
  , .cmpMem "%rbp" "%rsp" 8
  , .cmpMem "%rbp" "%rsp" 16
  , .cmp "%rbp" (.reg "%rbx")
  , .cmp "%rbp" (.imm 0) ]

theorem addU4FBody_eq : addU4FBody = dI4 ++ dC4 ++ dT4 := by
  kernel_rfl

theorem dI4_run (sa : AState) (t : Nat)
    (h56 : read64 sa.mem (at' (sa.regs "%rsp") 56) = BitVec.ofNat 64 t) :
    (runBlockA sa dI4).regs "%rsi" = BitVec.ofNat 64 (4 * t)
    ∧ (runBlockA sa dI4).mem = write64 (write64 (write64 sa.mem
      (at' (sa.regs "%rsp") 24) (BitVec.ofNat 64 (4 * t + 1))) (at' (sa.regs "%rsp") 32)
      (BitVec.ofNat 64 (4 * t + 2))) (at' (sa.regs "%rsp") 40) (BitVec.ofNat 64 (4 * t + 3))
    ∧ (∀ r, r ≠ "%rsi" → r ≠ "%r8" → r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r15" →
        (runBlockA sa dI4).regs r = sa.regs r) := by
  simp only [dI4, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_imul, eA_add,
    eA_loadMem, eA_storeMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · rw [h56, ofNat_mul_four]
  · rw [h56, ofNat_mul_four]
    simp only [BitVec.ofNat_add]
  · intro r h1 h2 h3 h4 h5 h6
    simp [h1, h2, h3, h4, h5, h6]

theorem dC4_run (sa : AState) (AP BP X1 X2 X3 C a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (hc : C.toNat ≤ 1)
    (h112 : read64 sa.mem (at' (sa.regs "%rsp") 112) = AP)
    (hm8 : read64 sa.mem (at' (sa.regs "%rsp") (-8)) = BP)
    (h24 : read64 sa.mem (at' (sa.regs "%rsp") 24) = X1)
    (h32 : read64 sa.mem (at' (sa.regs "%rsp") 32) = X2)
    (h40 : read64 sa.mem (at' (sa.regs "%rsp") 40) = X3)
    (h48 : read64 sa.mem (at' (sa.regs "%rsp") 48) = C)
    (ha0 : read64 sa.mem (ix AP (sa.regs "%rsi")) = a0)
    (hb0 : read64 sa.mem (ix BP (sa.regs "%rsi")) = b0)
    (ha1 : read64 sa.mem (ix AP X1) = a1) (hb1 : read64 sa.mem (ix BP X1) = b1)
    (ha2 : read64 sa.mem (ix AP X2) = a2) (hb2 : read64 sa.mem (ix BP X2) = b2)
    (ha3 : read64 sa.mem (ix AP X3) = a3) (hb3 : read64 sa.mem (ix BP X3) = b3) :
    (runBlockA sa dC4).regs "%rcx" = (addTrip4 a0 a1 a2 a3 b0 b1 b2 b3 C).1
    ∧ (runBlockA sa dC4).regs "%r8" = (addTrip4 a0 a1 a2 a3 b0 b1 b2 b3 C).2.1
    ∧ (runBlockA sa dC4).regs "%rdx" = (addTrip4 a0 a1 a2 a3 b0 b1 b2 b3 C).2.2.1
    ∧ (runBlockA sa dC4).regs "%rax" = (addTrip4 a0 a1 a2 a3 b0 b1 b2 b3 C).2.2.2.1
    ∧ (runBlockA sa dC4).regs "%r9" = (addTrip4 a0 a1 a2 a3 b0 b1 b2 b3 C).2.2.2.2
    ∧ (∀ r, r ∉ ["%r14", "%r15", "%r11", "%r12", "%r13", "%rdi", "%rax", "%r10", "%r9", "%rdx",
        "%rcx", "%r8"] → (runBlockA sa dC4).regs r = sa.regs r)
    ∧ (runBlockA sa dC4).mem = write64 sa.mem (at' (sa.regs "%rsp") 0) b3 := by
  simp only [dC4, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm,
    eA_loadMem, eA_loadMemIdx, eA_storeMem, eA_bt0, eA_adcx, eA_adcxMem, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte,
    h112, hm8, h24, h32, h40, h48]
  all_goals try simp only [ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3]
  rotate_left 5
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hr
    simp [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12]
  all_goals simp only [addTrip4, cfOf, x86_ADCX_eq, Option.getD_some, BitVec.getLsbD_zero,
    waddcarry_zero, seedW C hc]

/-- The tail: the four stores into `rp`, the carry store, the index step, the count step and the
    zero flag of the decremented count. -/
theorem dT4_run (sa : AState) (RP X1 X2 X3 T : BitVec 64)
    (h120 : read64 sa.mem (at' (sa.regs "%rsp") 120) = RP)
    (h24 : read64 sa.mem (at' (sa.regs "%rsp") 24) = X1)
    (h32 : read64 sa.mem (at' (sa.regs "%rsp") 32) = X2)
    (h40 : read64 sa.mem (at' (sa.regs "%rsp") 40) = X3)
    (h56 : read64 sa.mem (at' (sa.regs "%rsp") 56) = T)
    (hD : ∀ x ∈ [ix RP (sa.regs "%rsi"), ix RP X1, ix RP X2, ix RP X3],
      ∀ o ∈ ([120, 24, 32, 40, 56] : List Int), Disjoint8 x (at' (sa.regs "%rsp") o)) :
    (runBlockA sa dT4).mem = write64 (write64 (write64 (write64 (write64 (write64 sa.mem
      (ix RP (sa.regs "%rsi")) (sa.regs "%rcx")) (ix RP X1) (sa.regs "%r8")) (ix RP X2)
      (sa.regs "%rdx")) (ix RP X3) (sa.regs "%rax")) (at' (sa.regs "%rsp") 48) (sa.regs "%r9"))
      (at' (sa.regs "%rsp") 56) (T + 1)
    ∧ (runBlockA sa dT4).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r15" → r ≠ "%rbp" → (runBlockA sa dT4).regs r = sa.regs r)
    ∧ (runBlockA sa dT4).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0) := by
  have w : ∀ x ∈ [ix RP (sa.regs "%rsi"), ix RP X1, ix RP X2, ix RP X3],
      ∀ (m : AMem) (o : Int) (v : BitVec 64), o ∈ ([120, 24, 32, 40, 56] : List Int) →
        read64 (write64 m x v) (at' (sa.regs "%rsp") o) = read64 m (at' (sa.regs "%rsp") o) :=
    fun x hx m o v ho => read64_write64_of_disjoint _ _ _ _ (hD x hx o ho)
  have w0 := w (ix RP (sa.regs "%rsi")) (by simp)
  have w1 := w (ix RP X1) (by simp)
  have w2 := w (ix RP X2) (by simp)
  have w3 := w (ix RP X3) (by simp)
  have hsplit : dT4 = dT4.dropLast ++ [.cmp "%rbp" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, dT4, runBlockA_cons, runBlockA_nil, eA_add_imm, eA_sub_imm,
    eA_loadMem, eA_storeMemIdx, eA_storeMem, eA_cmp, eA_cmpMem, upd_apply, String.reduceEq,
    ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte, w0, w1, w2, w3, h120, h24,
      h32, h40, h56]
    rfl
  · simp
  · intro r q1 q2 q3
    simp [q1, q2, q3]
  · simp

/-! ## 3. Separation and the memory invariant -/

/-- The frame words of the function, by offset from the frame base. -/
def addOffs4 : List Int :=
  [-16, -8, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120]

/-- The frame words the trip may overwrite. -/
def scrOffsA : List Int := [-16, 0, 8, 16, 24, 32, 40]

/-- The frame words the invariant reads. -/
def keepOffsA : List Int := [-8, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120]

/-- The `144` bytes of the frame: from `SP - 16` to `SP + 128` (the entry stack pointer). -/
def InFrBA (SP x : BitVec 64) : Prop := (x - at' SP (-16)).toNat < 144

/-- **Word-level separation.** The `n` words of `rp` are pairwise disjoint and disjoint from
    the frame words; word `i` of `rp` is disjoint from the words `j > i` of `ap` and `bp`; the
    words of `ap` and `bp` are disjoint from the frame words. -/
structure AddSep4 (SP RP AP BP : BitVec 64) (n : Nat) : Prop where
  rr : ∀ i j, i < n → j < n → i ≠ j →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix RP (BitVec.ofNat 64 j))
  rs : ∀ i, i < n → ∀ o ∈ addOffs4, Disjoint8 (ix RP (BitVec.ofNat 64 i)) (at' SP o)
  ra : ∀ i j, i < j → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix AP (BitVec.ofNat 64 j))
  rb : ∀ i j, i < j → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix BP (BitVec.ofNat 64 j))
  as : ∀ j, j < n → ∀ o ∈ addOffs4, Disjoint8 (ix AP (BitVec.ofNat 64 j)) (at' SP o)
  bs : ∀ j, j < n → ∀ o ∈ addOffs4, Disjoint8 (ix BP (BitVec.ofNat 64 j)) (at' SP o)
  bound : n < 2 ^ 64
  fr : ∀ o ∈ addOffs4, ∀ x, InRange8 (at' SP o) x → InFrBA SP x

/-- **The memory invariant at limb `k`.** The pointer words, the carry `C` at `48`, the trip
    index `T` at `56`, the words `saved`, the words `k ≤ j < n` of `ap` and `bp`, and the
    accumulator `R` in the `n` words of `rp`. -/
structure AddMem4 (SP RP AP BP : BitVec 64) (n k : Nat) (A B R : Nat → BitVec 64)
    (C T : BitVec 64) (saved : List (Int × BitVec 64)) (m : AMem) : Prop where
  rp : read64 m (at' SP 120) = RP
  ap : read64 m (at' SP 112) = AP
  bp : read64 m (at' SP (-8)) = BP
  cy : read64 m (at' SP 48) = C
  ti : read64 m (at' SP 56) = T
  saved : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2
  apw : ∀ j, k ≤ j → j < n → read64 m (ix AP (BitVec.ofNat 64 j)) = A j
  bpw : ∀ j, k ≤ j → j < n → read64 m (ix BP (BitVec.ofNat 64 j)) = B j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

/-- The saved words lie at the callee-saved offsets `64`–`104`. -/
def SavedOKA (saved : List (Int × BitVec 64)) : Prop :=
  ∀ e ∈ saved, e.1 ∈ ([64, 72, 80, 88, 96, 104] : List Int)

theorem scrA_far (m : AMem) (SP w : BitVec 64) (o o' : Int) (ho : o ∈ scrOffsA)
    (ho' : o' ∈ keepOffsA) : read64 (write64 m (at' SP o) w) (at' SP o') = read64 m (at' SP o') := by
  have key : ∀ o ∈ scrOffsA, ∀ o' ∈ keepOffsA,
      8 ≤ (o - o').natAbs ∧ (o - o').natAbs ≤ 2 ^ 64 - 8 := by decide
  exact rd_at_ne _ _ _ _ _ (key o ho o' ho').1 (key o ho o' ho').2

theorem scrA_mem {o : Int} (h : o ∈ scrOffsA) : o ∈ addOffs4 := by
  simp only [scrOffsA, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h <;> subst h <;> decide

theorem savedA_keep {saved : List (Int × BitVec 64)} (hsv : SavedOKA saved) :
    ∀ e ∈ saved, e.1 ∈ keepOffsA := by
  intro e he
  have := hsv e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with q | q | q | q | q | q <;> rw [q] <;> decide

theorem savedA_offs {saved : List (Int × BitVec 64)} (hsv : SavedOKA saved) :
    ∀ e ∈ saved, e.1 ∈ addOffs4 := by
  intro e he
  have := hsv e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with q | q | q | q | q | q <;> rw [q] <;> decide

/-- A store to a scratch frame word keeps the invariant. -/
theorem AddMem4.scratch {SP RP AP BP : BitVec 64} {n k : Nat} {A B R : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} (hS : AddSep4 SP RP AP BP n)
    (hsv : SavedOKA saved) {m : AMem} (h : AddMem4 SP RP AP BP n k A B R C T saved m) (o : Int)
    (ho : o ∈ scrOffsA) (w : BitVec 64) :
    AddMem4 SP RP AP BP n k A B R C T saved (write64 m (at' SP o) w) := by
  have hm := scrA_mem ho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrA_far _ _ _ _ _ ho (by decide)]; exact h.rp
  · rw [scrA_far _ _ _ _ _ ho (by decide)]; exact h.ap
  · rw [scrA_far _ _ _ _ _ ho (by decide)]; exact h.bp
  · rw [scrA_far _ _ _ _ _ ho (by decide)]; exact h.cy
  · rw [scrA_far _ _ _ _ _ ho (by decide)]; exact h.ti
  · intro e he
    rw [scrA_far _ _ _ _ _ ho (savedA_keep hsv e he)]; exact h.saved e he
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
theorem AddMem4.out {SP RP AP BP : BitVec 64} {n k : Nat} {A B R : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} (hS : AddSep4 SP RP AP BP n)
    (hsv : SavedOKA saved) {m : AMem} (h : AddMem4 SP RP AP BP n k A B R C T saved m)
    {p k' : Nat} (hp : p < n) (hpk : p < k') (hk : k ≤ k') (w : BitVec 64) :
    AddMem4 SP RP AP BP n k' A B (fun i => if i = p then w else R i) C T saved
      (write64 m (ix RP (BitVec.ofNat 64 p)) w) := by
  have far : ∀ a ∈ addOffs4, read64 (write64 m (ix RP (BitVec.ofNat 64 p)) w) (at' SP a)
      = read64 m (at' SP a) :=
    fun a ha => read64_write64_of_disjoint _ _ _ _ (hS.rs p hp a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 120 (by decide)]; exact h.rp
  · rw [far 112 (by decide)]; exact h.ap
  · rw [far (-8) (by decide)]; exact h.bp
  · rw [far 48 (by decide)]; exact h.cy
  · rw [far 56 (by decide)]; exact h.ti
  · intro e he; rw [far e.1 (savedA_offs hsv e he)]; exact h.saved e he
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

/-- A store to the carry word sets the carry; a store to the index word sets the index. -/
theorem AddMem4.setCT {SP RP AP BP : BitVec 64} {n k : Nat} {A B R : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} (hS : AddSep4 SP RP AP BP n)
    (hsv : SavedOKA saved) {m : AMem} (h : AddMem4 SP RP AP BP n k A B R C T saved m)
    (c t : BitVec 64) :
    AddMem4 SP RP AP BP n k A B R c t saved (write64 (write64 m (at' SP 48) c) (at' SP 56) t) := by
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
    rw [read64_write64_of_disjoint _ _ _ _ (hS.as j hjn 56 (by decide)).symm,
      read64_write64_of_disjoint _ _ _ _ (hS.as j hjn 48 (by decide)).symm]
    exact h.apw j hj hjn
  · intro j hj hjn
    rw [read64_write64_of_disjoint _ _ _ _ (hS.bs j hjn 56 (by decide)).symm,
      read64_write64_of_disjoint _ _ _ _ (hS.bs j hjn 48 (by decide)).symm]
    exact h.bpw j hj hjn
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 56 (by decide)).symm,
      read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 48 (by decide)).symm]
    exact h.rpw i hi

theorem AddMem4.congr {SP RP AP BP : BitVec 64} {n k : Nat} {A B R R' : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} {m : AMem}
    (h : AddMem4 SP RP AP BP n k A B R C T saved m) (hR : ∀ i, i < n → R i = R' i) :
    AddMem4 SP RP AP BP n k A B R' C T saved m :=
  ⟨h.rp, h.ap, h.bp, h.cy, h.ti, h.saved, h.apw, h.bpw, fun i hi => (h.rpw i hi).trans (hR i hi)⟩

/-- The memory `m'` agrees with `m` outside the frame bytes and the first `n` words of `rp`. -/
def KeepsA (SP RP : BitVec 64) (n : Nat) (m m' : AMem) : Prop :=
  ∀ x, ¬ InFrBA SP x → ¬ InOutB RP n x → m' x = m x

theorem KeepsA.refl {SP RP : BitVec 64} {n : Nat} (m : AMem) : KeepsA SP RP n m m :=
  fun _ _ _ => rfl

theorem KeepsA.trans {SP RP : BitVec 64} {n : Nat} {m m' m'' : AMem} (h : KeepsA SP RP n m m')
    (h' : KeepsA SP RP n m' m'') : KeepsA SP RP n m m'' :=
  fun x a b => (h' x a b).trans (h x a b)

theorem KeepsA.slot {SP RP AP BP : BitVec 64} {n : Nat} (hS : AddSep4 SP RP AP BP n)
    {m m' : AMem} (o : Int) (ho : o ∈ addOffs4) (v : BitVec 64) (h : KeepsA SP RP n m m') :
    KeepsA SP RP n m (write64 m' (at' SP o) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => a (hS.fr o ho x hr))]; exact h x a b

theorem KeepsA.out {SP RP : BitVec 64} {n : Nat} {m m' : AMem} (p : Nat) (hp : p < n)
    (v : BitVec 64) (h : KeepsA SP RP n m m') :
    KeepsA SP RP n m (write64 m' (ix RP (BitVec.ofNat 64 p)) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => b ⟨p, hp, hr⟩)]; exact h x a b

/-! ## 4. One trip -/

/-- The registers a trip writes. -/
def adTripRegs4 : List String :=
  ["%rsi", "%r8", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15", "%rdi", "%rax", "%rdx",
    "%rcx", "%rbp"]

/-- The trip's word function at trip `t` of the operands `A`, `B` from the carry `C`. -/
def dq4 (A B : Nat → BitVec 64) (C : BitVec 64) (t : Nat) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  addTrip4 (A (4 * t)) (A (4 * t + 1)) (A (4 * t + 2)) (A (4 * t + 3))
    (B (4 * t)) (B (4 * t + 1)) (B (4 * t + 2)) (B (4 * t + 3)) C

/-- **One trip is `addTrip4` on the four limbs.** From a state at the head of trip `t` with
    `4t + 4 ≤ n`, the invariant at limb `4t`, the carry `C ≤ 1` in the frame word `48` and the
    trip index `t` in the frame word `56`, `runBlockA` of the trip writes the four limbs of
    `addTrip4` at `4t`…`4t + 3`, its carry at `48` and `t + 1` at `56`, moves the invariant to
    limb `4t + 4`, steps the count, writes no register outside `adTripRegs4`, and sets the zero
    flag exactly when the decremented count is zero. -/
theorem ad4_trip {SP RP AP BP : BitVec 64} {n : Nat} {A B R : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AddSep4 SP RP AP BP n) (hsv : SavedOKA saved)
    (t : Nat) (ht : 4 * t + 4 ≤ n) (hc : C.toNat ≤ 1) (sa : AState) (hrsp : sa.regs "%rsp" = SP)
    (hM : AddMem4 SP RP AP BP n (4 * t) A B R C (BitVec.ofNat 64 t) saved sa.mem) :
    AddMem4 SP RP AP BP n (4 * t + 4) A B
        (upd4 R t (dq4 A B C t).1 (dq4 A B C t).2.1 (dq4 A B C t).2.2.1 (dq4 A B C t).2.2.2.1)
        (dq4 A B C t).2.2.2.2 (BitVec.ofNat 64 (t + 1)) saved (runBlockA sa addU4FBody).mem
    ∧ (runBlockA sa addU4FBody).regs "%rbp" = sa.regs "%rbp" - 1
    ∧ (∀ r, r ∉ adTripRegs4 → (runBlockA sa addU4FBody).regs r = sa.regs r)
    ∧ (runBlockA sa addU4FBody).view.flagB (·.zf) = decide (sa.regs "%rbp" - 1 = 0)
    ∧ KeepsA SP RP n sa.mem (runBlockA sa addU4FBody).mem := by
  have h0 : 4 * t < n := by omega
  have h1 : 4 * t + 1 < n := by omega
  have h2 : 4 * t + 2 < n := by omega
  have h3 : 4 * t + 3 < n := by omega
  rw [addU4FBody_eq]
  simp only [runBlockA_append]
  -- indices
  obtain ⟨iSi, iM, fI⟩ := dI4_run sa t (by rw [hrsp]; exact hM.ti)
  generalize hs1 : runBlockA sa dI4 = s1 at iSi iM fI
  rw [hrsp] at iM
  have e1sp : s1.regs "%rsp" = SP :=
    (fI _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrsp
  have e1bp : s1.regs "%rbp" = sa.regs "%rbp" :=
    fI _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have M1 : AddMem4 SP RP AP BP n (4 * t) A B R C (BitVec.ofNat 64 t) saved s1.mem := by
    rw [iM]
    iterate 3 refine AddMem4.scratch hS hsv ?_ _ (by decide) _
    exact hM
  have r24 : read64 s1.mem (at' SP 24) = BitVec.ofNat 64 (4 * t + 1) := by
    rw [iM]; simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte]
  have r32 : read64 s1.mem (at' SP 32) = BitVec.ofNat 64 (4 * t + 2) := by
    rw [iM]; simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte]
  have r40 : read64 s1.mem (at' SP 40) = BitVec.ofNat 64 (4 * t + 3) := by
    rw [iM]; simp (disch := decide) only [rd_at, ↓reduceIte]
  have K1 : KeepsA SP RP n sa.mem s1.mem := by
    rw [iM]
    iterate 3 refine KeepsA.slot hS _ (by decide) _ ?_
    exact KeepsA.refl _
  -- compute
  obtain ⟨cCx, c8, cDx, cAx, c9, fC, mC⟩ := dC4_run s1 AP BP (BitVec.ofNat 64 (4 * t + 1))
    (BitVec.ofNat 64 (4 * t + 2)) (BitVec.ofNat 64 (4 * t + 3)) C
    (A (4 * t)) (A (4 * t + 1)) (A (4 * t + 2)) (A (4 * t + 3))
    (B (4 * t)) (B (4 * t + 1)) (B (4 * t + 2)) (B (4 * t + 3)) hc
    (by rw [e1sp]; exact M1.ap) (by rw [e1sp]; exact M1.bp) (by rw [e1sp]; exact r24)
    (by rw [e1sp]; exact r32) (by rw [e1sp]; exact r40) (by rw [e1sp]; exact M1.cy)
    (by rw [iSi]; exact M1.apw _ le_rfl h0) (by rw [iSi]; exact M1.bpw _ le_rfl h0)
    (M1.apw _ (by omega) h1) (M1.bpw _ (by omega) h1) (M1.apw _ (by omega) h2)
    (M1.bpw _ (by omega) h2) (M1.apw _ (by omega) h3) (M1.bpw _ (by omega) h3)
  generalize hs2 : runBlockA s1 dC4 = s2 at cCx c8 cDx cAx c9 fC mC
  rw [e1sp] at mC
  have M2 := mC ▸ M1.scratch hS hsv 0 (by decide) (B (4 * t + 3))
  have K2 : KeepsA SP RP n sa.mem s2.mem := by
    rw [mC]; exact KeepsA.slot hS 0 (by decide) _ K1
  have e2sp : s2.regs "%rsp" = SP := (fC _ (by decide)).trans e1sp
  have e2si : s2.regs "%rsi" = BitVec.ofNat 64 (4 * t) := (fC _ (by decide)).trans iSi
  have e2bp : s2.regs "%rbp" = sa.regs "%rbp" := (fC _ (by decide)).trans e1bp
  have rd2 : ∀ o', o' ∈ ([24, 32, 40] : List Int) →
      read64 s2.mem (at' SP o') = read64 s1.mem (at' SP o') := by
    intro o' ho'
    rw [mC]
    exact rd_at_ne _ _ _ _ _ (by revert o'; decide) (by revert o'; decide)
  -- tail
  obtain ⟨tm, tbp, fT, tz⟩ := dT4_run s2 RP (BitVec.ofNat 64 (4 * t + 1))
    (BitVec.ofNat 64 (4 * t + 2)) (BitVec.ofNat 64 (4 * t + 3)) (BitVec.ofNat 64 t)
    (by rw [e2sp]; exact M2.rp) (by rw [e2sp, rd2 24 (by decide)]; exact r24)
    (by rw [e2sp, rd2 32 (by decide)]; exact r32) (by rw [e2sp, rd2 40 (by decide)]; exact r40)
    (by rw [e2sp]; exact M2.ti)
    (by
      intro x hx o ho
      have hm : o ∈ addOffs4 := by revert ho; decide +revert
      rw [e2sp]
      rw [e2si] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hS.rs _ h0 o hm
      · exact hS.rs _ h1 o hm
      · exact hS.rs _ h2 o hm
      · exact hS.rs _ h3 o hm)
  generalize hs3 : runBlockA s2 dT4 = s3 at tm tbp fT tz
  rw [e2sp, e2si] at tm
  have hq : dq4 A B C t
      = (s2.regs "%rcx", s2.regs "%r8", s2.regs "%rdx", s2.regs "%rax", s2.regs "%r9") := by
    rw [cCx, c8, cDx, cAx, c9]; rfl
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
    simp only [adTripRegs4, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨q1, q2, q3, q4', q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ := hr'
    rw [fT r q8 q9 q14, fC r (by simp [q2, q3, q4', q5, q6, q7, q8, q9, q10, q11, q12, q13]),
      fI r q1 q2 q3 q4' q5 q9]
  · rw [tm]
    exact KeepsA.slot hS 56 (by decide) _ (KeepsA.slot hS 48 (by decide) _
      (KeepsA.out _ h3 _ (KeepsA.out _ h2 _ (KeepsA.out _ h1 _ (KeepsA.out _ h0 _ K2)))))

/-! ## 5. The word model of the loop -/

/-- One trip of the model on `(accumulator, carry)`. -/
def ad4Step (A B : Nat → BitVec 64) (st : (Nat → BitVec 64) × BitVec 64) (t : Nat) :
    (Nat → BitVec 64) × BitVec 64 :=
  (upd4 st.1 t (dq4 A B st.2 t).1 (dq4 A B st.2 t).2.1 (dq4 A B st.2 t).2.2.1
      (dq4 A B st.2 t).2.2.2.1,
    (dq4 A B st.2 t).2.2.2.2)

/-- `k` trips of the model. -/
def ad4Fold (A B : Nat → BitVec 64) (k : Nat) (st : (Nat → BitVec 64) × BitVec 64) :
    (Nat → BitVec 64) × BitVec 64 :=
  (List.range k).foldl (ad4Step A B) st

theorem ad4Fold_succ (A B : Nat → BitVec 64) (k : Nat) (st : (Nat → BitVec 64) × BitVec 64) :
    ad4Fold A B (k + 1) st = ad4Step A B (ad4Fold A B k st) k := by
  simp [ad4Fold, List.range_succ, List.foldl_append]

/-- **The value of the model.** After `k` trips from `(R0, C0)` with `C0 ≤ 1`, the words `≥ 4k`
    are those of `R0`, `value(R[0..4k)) + C · B^(4k) = value(A[0..4k)) + value(B[0..4k)) + C0`,
    and `C ≤ 1`. -/
theorem ad4Fold_val (A B R0 : Nat → BitVec 64) (C0 : BitVec 64) (hc0 : C0.toNat ≤ 1) :
    ∀ k, (∀ i, 4 * k ≤ i → (ad4Fold A B k (R0, C0)).1 i = R0 i)
      ∧ bignumVal ((List.range (4 * k)).map (ad4Fold A B k (R0, C0)).1)
          + (ad4Fold A B k (R0, C0)).2.toNat * (2 ^ 64) ^ (4 * k)
        = bignumVal ((List.range (4 * k)).map A) + bignumVal ((List.range (4 * k)).map B)
          + C0.toNat
      ∧ (ad4Fold A B k (R0, C0)).2.toNat ≤ 1 := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ => rfl, by simp [ad4Fold, bignumVal], by simpa [ad4Fold] using hc0⟩
  | succ k ih =>
      obtain ⟨hf, hv, hc⟩ := ih
      rw [ad4Fold_succ]
      generalize ad4Fold A B k (R0, C0) = st at hf hv hc
      obtain ⟨hq, hq1⟩ := addTrip4_val (A (4 * k)) (A (4 * k + 1)) (A (4 * k + 2))
        (A (4 * k + 3)) (B (4 * k)) (B (4 * k + 1)) (B (4 * k + 2)) (B (4 * k + 3)) st.2 hc
      refine ⟨?_, ?_, hq1⟩
      · intro i hi
        simp only [ad4Step, upd4, show ¬ (i = 4 * k + 3) from by omega,
          show ¬ (i = 4 * k + 2) from by omega, show ¬ (i = 4 * k + 1) from by omega,
          show ¬ (i = 4 * k) from by omega, ite_false]
        exact hf i (by omega)
      · have h4 : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by omega
        simp only [ad4Step]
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
        simp only [dq4]
        generalize (addTrip4 (A (4 * k)) (A (4 * k + 1)) (A (4 * k + 2)) (A (4 * k + 3))
          (B (4 * k)) (B (4 * k + 1)) (B (4 * k + 2)) (B (4 * k + 3)) st.2) = q at hq ⊢
        have hp : ∀ j, ((2 : Nat) ^ 64) ^ (4 * k + j) = ((2 : Nat) ^ 64) ^ (4 * k) * (2 ^ 64) ^ j :=
          fun j => pow_add _ _ _
        rw [show 4 * k + 1 + 1 = 4 * k + 2 by omega, show 4 * k + 2 + 1 = 4 * k + 3 by omega,
          show 4 * k + 3 + 1 = 4 * k + 4 by omega, hp 1, hp 2, hp 3, hp 4]
        generalize ((2 : Nat) ^ 64) ^ (4 * k) = P at hv ⊢
        generalize (2 : Nat) ^ 64 = W at hq hv ⊢
        linear_combination hv + P * hq

/-! ## 6. The loop -/

theorem addU4FDec_body : addU4FDec = (addU4FPre.map RInstr.op ++ [RInstr.jcc 4 102])
      ++ addU4FBody.map RInstr.op ++ ([RInstr.jcc 5 23] ++ addU4FPost.map RInstr.op ++ [RInstr.ret]) := by
  kernel_rfl

theorem addU4FDec_pre : addU4FDec = ([] : List RInstr) ++ addU4FPre.map RInstr.op
      ++ ([RInstr.jcc 4 102] ++ addU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]
        ++ addU4FPost.map RInstr.op ++ [RInstr.ret]) := by
  simp only [addU4FDec, List.append_assoc, List.nil_append]

theorem addU4FDec_post : addU4FDec = (addU4FPre.map RInstr.op ++ [RInstr.jcc 4 102]
      ++ addU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]) ++ addU4FPost.map RInstr.op ++ [RInstr.ret] := by
  kernel_rfl

theorem reachA_body (s : AState) :
    Reaches aMachine addU4FDec 23 s 101 (runBlockA s addU4FBody) := by
  have h := reaches_ops aMachine (addU4FPre.map RInstr.op ++ [RInstr.jcc 4 102]) addU4FBody
    ([RInstr.jcc 5 23] ++ addU4FPost.map RInstr.op ++ [RInstr.ret]) s
  have l1 : (addU4FPre.map RInstr.op ++ [RInstr.jcc 4 102]).length = 23 := by kernel_rfl
  have l2 : addU4FBody.length = 78 := by kernel_rfl
  rw [aMachine_runBlock, ← addU4FDec_body, l1, l2] at h
  exact h

theorem reachA_pre (s : AState) : Reaches aMachine addU4FDec 0 s 22 (runBlockA s addU4FPre) := by
  have h := reaches_ops aMachine [] addU4FPre
    ([RInstr.jcc 4 102] ++ addU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]
      ++ addU4FPost.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← addU4FDec_pre] at h
  exact h

theorem reachA_post (s : AState) :
    Reaches aMachine addU4FDec 102 s 110 (runBlockA s addU4FPost) := by
  have h := reaches_ops aMachine (addU4FPre.map RInstr.op ++ [RInstr.jcc 4 102]
      ++ addU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]) addU4FPost [RInstr.ret] s
  have l1 : (addU4FPre.map RInstr.op ++ [RInstr.jcc 4 102] ++ addU4FBody.map RInstr.op
      ++ [RInstr.jcc 5 23]).length = 102 := by kernel_rfl
  have l2 : addU4FPost.length = 8 := by kernel_rfl
  rw [aMachine_runBlock, ← addU4FDec_post, l1, l2] at h
  exact h

theorem addU4FDec_22 : addU4FDec[22]? = some (.jcc 4 102) := rfl
theorem addU4FDec_101 : addU4FDec[101]? = some (.jcc 5 23) := rfl
theorem addU4FDec_110 : addU4FDec[110]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips.** From index `23` with the count `k > 0`, the
    carry `0` and the trip index `0` in the frame, the machine reaches index `102` with `ad4Fold`
    in the words of `rp` and its carry at `48`. -/
theorem ad4_loop {SP RP AP BP : BitVec 64} {k : Nat} {A B R0 : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AddSep4 SP RP AP BP (4 * k)) (hsv : SavedOKA saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP)
    (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 k)
    (hM : AddMem4 SP RP AP BP (4 * k) 0 A B R0 0#64 (BitVec.ofNat 64 0) saved s0.mem) :
    ∃ s', Reaches aMachine addU4FDec 23 s0 102 s'
      ∧ (∀ r, r ∉ adTripRegs4 → s'.regs r = s0.regs r)
      ∧ AddMem4 SP RP AP BP (4 * k) (4 * k) A B (ad4Fold A B k (R0, 0#64)).1
          (ad4Fold A B k (R0, 0#64)).2 (BitVec.ofNat 64 k) saved s'.mem
      ∧ KeepsA SP RP (4 * k) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ adTripRegs4 → s.regs r = s0.regs r) ∧ s.regs "%rbp" = BitVec.ofNat 64 (k - t)
      ∧ AddMem4 SP RP AP BP (4 * k) (4 * t) A B (ad4Fold A B t (R0, 0#64)).1
          (ad4Fold A B t (R0, 0#64)).2 (BitVec.ofNat 64 t) saved s.mem
      ∧ KeepsA SP RP (4 * k) s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine addU4FDec 23 s 101 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, hbp, hm, hkp⟩
    have hc := (ad4Fold_val A B R0 0#64 (by decide) t).2.2
    obtain ⟨M', ebp, f', z', kp'⟩ := ad4_trip hS hsv t (by omega) hc s
      ((hf _ (by simp [adTripRegs4])).trans hrsp) hm
    have hbp' : s.regs "%rbp" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [hbp]; exact congrArg _ (by omega)
    refine ⟨runBlockA s addU4FBody, reachA_body s, ?_, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s addU4FBody).view.flagB (·.zf) = _
      rw [z', hbp', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [ebp, hbp', cnt_dec]; congr 1
    · rw [ad4Fold_succ, show 4 * (t + 1) = 4 * t + 4 by omega]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, by simpa using hrbp, by simpa [ad4Fold] using hM, KeepsA.refl _⟩
  obtain ⟨s', hr, hf, -, hm, hkp⟩ :=
    reaches_doWhile aMachine addU4FDec 23 101 addU4FDec_101 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hm, hkp⟩

/-! ## 7. Prologue and epilogue -/

/-- The callee-saved words the prologue stores. -/
def ad4SavedOf (s0 : AState) : List (Int × BitVec 64) :=
  [(104, s0.regs "%rbx"), (96, s0.regs "%rbp"), (88, s0.regs "%r12"), (80, s0.regs "%r13"),
    (72, s0.regs "%r14"), (64, s0.regs "%r15")]

theorem ad4SavedOf_ok (s0 : AState) : SavedOKA (ad4SavedOf s0) := by
  intro e he
  simp only [ad4SavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The array part of the invariant at the entry. -/
structure ArrOKA (RP AP BP : BitVec 64) (n : Nat) (R A B : Nat → BitVec 64) (m : AMem) : Prop where
  apw : ∀ j, j < n → read64 m (ix AP (BitVec.ofNat 64 j)) = A j
  bpw : ∀ j, j < n → read64 m (ix BP (BitVec.ofNat 64 j)) = B j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

theorem ArrOKA.slot {SP RP AP BP : BitVec 64} {n : Nat} {R A B : Nat → BitVec 64} {m : AMem}
    (hS : AddSep4 SP RP AP BP n) (o : Int) (ho : o ∈ addOffs4) (v : BitVec 64)
    (h : ArrOKA RP AP BP n R A B m) : ArrOKA RP AP BP n R A B (write64 m (at' SP o) v) where
  apw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.as j hj o ho).symm]; exact h.apw j hj
  bpw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.bs j hj o ho).symm]; exact h.bpw j hj
  rpw i hi := by rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o ho).symm]; exact h.rpw i hi

/-- **The prologue.** From the entry state, the frame base is `%rsp - 128`, `%rbp` holds the
    block count `k`, the invariant holds at limb `0` with the carry `0`, the trip index `0`, the
    entry words and the callee-saved registers saved, and the zero flag says whether `k = 0`. -/
theorem preA_run (s0 : AState) (n k : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hS : AddSep4 (at' (s0.regs "%rsp") (-128)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      n) :
    (runBlockA s0 addU4FPre).regs "%rsp" = at' (s0.regs "%rsp") (-128)
    ∧ (runBlockA s0 addU4FPre).regs "%rbp" = BitVec.ofNat 64 k
    ∧ AddMem4 (at' (s0.regs "%rsp") (-128)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n 0
        (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
        (wordsOf s0.mem (s0.regs "%rdi")) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) (ad4SavedOf s0)
        (runBlockA s0 addU4FPre).mem
    ∧ (runBlockA s0 addU4FPre).view.flagB (·.zf) = decide (BitVec.ofNat 64 k = 0)
    ∧ KeepsA (at' (s0.regs "%rsp") (-128)) (s0.regs "%rdi") n s0.mem
        (runBlockA s0 addU4FPre).mem := by
  have arr0 : ArrOKA (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi"))
      (wordsOf s0.mem (s0.regs "%rdx")) s0.mem :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hA : ArrOKA (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi"))
      (wordsOf s0.mem (s0.regs "%rdx")) (runBlockA s0 addU4FPre).mem ∧
      KeepsA (at' (s0.regs "%rsp") (-128)) (s0.regs "%rdi") n s0.mem
        (runBlockA s0 addU4FPre).mem := by
    simp only [addU4FPre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_lea_self,
      eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
    generalize at' (s0.regs "%rsp") (-128) = SP at hS ⊢
    constructor
    · iterate 14 refine ArrOKA.slot hS _ (by decide) _ ?_
      exact arr0
    · iterate 14 refine KeepsA.slot hS _ (by decide) _ ?_
      exact KeepsA.refl _
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j _ hj => hA.1.apw j hj,
    fun j _ hj => hA.1.bpw j hj, fun i hi => hA.1.rpw i hi⟩, ?_, hA.2⟩
  all_goals
    have hsplit : addU4FPre = addU4FPre.dropLast ++ [.cmp "%rbp" (.imm 0)] := rfl
    rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil]
  all_goals try rw [cmp0_zf]
  all_goals
    simp only [List.dropLast, addU4FPre, runBlockA_cons, runBlockA_nil, eA_mov_reg,
      eA_lea_self, eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply,
      String.reduceEq, ↓reduceIte]
  all_goals generalize at' (s0.regs "%rsp") (-128) = SP at hS ⊢
  all_goals first
    | (simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte, hrcx]; done)
    | (intro e he
       simp only [ad4SavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte])

/-- **The epilogue.** The carry is loaded from the frame word `48` into `%rax`, the
    callee-saved registers are reloaded and the frame is released; the memory is unchanged. -/
theorem postA_run (s0 s : AState) (SP : BitVec 64) (hrsp : s.regs "%rsp" = SP)
    (hsv : ∀ e ∈ ad4SavedOf s0, read64 s.mem (at' SP e.1) = e.2) :
    (runBlockA s addU4FPost).regs "%rsp" = at' SP 128
    ∧ (∀ R ∈ calleeSavedL, (runBlockA s addU4FPost).regs R = s0.regs R)
    ∧ (runBlockA s addU4FPost).regs "%rax" = read64 s.mem (at' SP 48)
    ∧ (runBlockA s addU4FPost).mem = s.mem := by
  simp only [addU4FPost, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_lea_self, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨by rw [hrsp], ?_, by rw [hrsp], trivial⟩
  intro R hR
  simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
  have h := fun o v (h : (o, v) ∈ ad4SavedOf s0) => hsv (o, v) h
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [String.reduceEq, ↓reduceIte] <;>
    rw [hrsp] <;> exact h _ _ (by simp [ad4SavedOf])

theorem at'_at'128 (E : BitVec 64) : at' (at' E (-128)) 128 = E := by
  simp only [at']
  rw [BitVec.add_assoc, ← BitVec.ofInt_add]
  simp

/-! ## 8. The run of the program -/

/-- **`mpn_add_n_u4_loop_owned` halts with the add fold in `rp` and its carry in `%rax`.** From
    an entry state with `rp`, `ap`, `bp` and the block count `k` in `%rdi`, `%rsi`, `%rdx`,
    `%rcx` and the `4k` words separated (`AddSep4`, frame base `%rsp - 128`), the machine runs the
    decoded program to its `ret` with the `4k` words of `rp` holding `ad4Fold` of the entry words
    from carry `0`, `%rax` its carry, `%rsp` and the callee-saved registers as at the entry, and
    the memory outside the frame bytes and the `4k` words of `rp` as at the entry. -/
theorem ad4_halts (s0 : AState) (k : Nat) (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 k)
    (hS : AddSep4 (at' (s0.regs "%rsp") (-128)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      (4 * k)) :
    ∃ s', Halts aMachine addU4FDec 0 s0 s'
      ∧ (∀ i, i < 4 * k → wordsOf s'.mem (s0.regs "%rdi") i
          = (ad4Fold (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx")) k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 i)
      ∧ s'.regs "%rax" = (ad4Fold (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
              k (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ KeepsA (at' (s0.regs "%rsp") (-128)) (s0.regs "%rdi") (4 * k) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, pbp, pM, pz, pk⟩ := preA_run s0 (4 * k) k hrcx hS
  generalize hs1 : runBlockA s0 addU4FPre = s1 at p1 pbp pM pz pk
  have hr1 : Reaches aMachine addU4FDec 0 s0 22 s1 := hs1 ▸ reachA_pre s0
  obtain ⟨s2, hr2, e2, M2, K2⟩ : ∃ s2, Reaches aMachine addU4FDec 0 s0 102 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-128)
      ∧ AddMem4 (at' (s0.regs "%rsp") (-128)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
          (4 * k) (4 * k) (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx"))
          (ad4Fold (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx")) k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1
          (ad4Fold (wordsOf s0.mem (s0.regs "%rsi")) (wordsOf s0.mem (s0.regs "%rdx")) k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2 (BitVec.ofNat 64 k) (ad4SavedOf s0)
          s2.mem
      ∧ KeepsA (at' (s0.regs "%rsp") (-128)) (s0.regs "%rdi") (4 * k) s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [ad4Fold] using pM, pk⟩
      rw [step_je aMachine addU4FDec 22 102 s1 addU4FDec_22]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine addU4FDec 22 s1 = some (.go 23 s1) := by
        rw [step_je aMachine addU4FDec 22 102 s1 addU4FDec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, M2, K2⟩ := ad4_loop hS (ad4SavedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 pbp pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-128) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4'⟩ := postA_run s0 s2 _ e2 M2.saved
  refine ⟨runBlockA s2 addU4FPost, halts_of_reaches (hr2.trans (reachA_post s2)) addU4FDec_110,
    ?_, by rw [q3]; exact M2.cy, by rw [q1, at'_at'128], q2, by rw [q4']; exact K2⟩
  intro i hi
  rw [wordsOf, q4']
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU4FBytesValue
