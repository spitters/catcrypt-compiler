/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The inner trip of `mpn_mul_basecase_am` on the address machine

The inner trip `MpnMulAmShipped.amInner` (one `addmul_1` position of the basecase product),
run by `runBlockA`, as six straight segments: the flush mask (`MpnMulTrip.tS1`, the same
instructions as in the plain-route basecase), the loads and the product (`aS2`), the carry
cell (`aS3`), chain A (`aS4`), chain B (`aS5`) and the carry limb with the stores (`aS6`).
Each chain is `bt $0` (carry flag `0`), an `adcx` of the two summands and an `adcx` of two
zero registers that reads the carry-out; `adcx_pair` identifies the two words with the sum
and the `bSltu` carry word of the front.

## Main results

* `amInner_eq`: the inner trip is `tS1 ++ aS2 ++ … ++ aS6`.
* `adcx_pair`: the sum word and the carry word of a seeded `adcx` pair.
* `aS2_run` … `aS6_run`: the segments' effects on the registers and the memory.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmTrip

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue (eA_bt0 eA_adcx cfOf)
open CatCrypt.Crypto.SecureCompilation.FieldReduceIdioms (bSltu)

/-! ## 1. The segments -/

/-- Indices `67`–`85` of the decoded program. -/
def aS2 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 96
  , .loadMemIdx "%r9" "%r14" "%r12" 8
  , .mov "%r12" (.reg "%r9")
  , .and_ "%r12" (.reg "%rsi")
  , .mov "%rsi" (.reg "%r12")
  , .loadMem "%r14" "%rsp" (-8)
  , .loadMem "%r15" "%rsp" 0
  , .loadMemIdx "%r9" "%r14" "%r15" 8
  , .mov "%r12" (.reg "%rsi")
  , .imul "%r12" (.reg "%r9")
  , .mov "%r13" (.reg "%r12")
  , .mov "%r15" (.reg "%rdx")
  , .mov "%rdx" (.reg "%rsi")
  , .storeMem "%rsp" (-128) (.reg "%rcx")
  , .mulx "%r12" "%rcx" (.reg "%rdx") (.reg "%r9")
  , .loadMem "%rcx" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15")
  , .mov "%r15" (.reg "%r12")
  , .storeMem "%rsp" 16 (.reg "%r15") ]

/-- Indices `86`–`91` of the decoded program. -/
def aS3 : List (JInstr 64) :=
  [ .mov "%r9" (.reg "%rdi")
  , .loadMem "%r15" "%rsp" 24
  , .add "%r9" (.reg "%r15")
  , .mov "%r12" (.reg "%r9")
  , .loadMem "%r14" "%rsp" 104
  , .loadMemIdx "%r9" "%r14" "%r12" 8 ]

/-- Indices `92`–`98` of the decoded program. -/
def aS4 : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0)
  , .mov "%rbp" (.reg "%r13")
  , .bt "%rcx" (.imm 0)
  , .adcx "%rbp" (.reg "%r9")
  , .mov "%rcx" (.imm 0)
  , .mov "%r9" (.reg "%rcx")
  , .adcx "%r9" (.reg "%rcx") ]

/-- Indices `99`–`113` of the decoded program. -/
def aS5 : List (JInstr 64) :=
  [ .loadMem "%rcx" "%rsp" 0
  , .add "%rcx" (.reg "%r10")
  , .mov "%rsi" (.reg "%rcx")
  , .loadMem "%r14" "%rsp" 104
  , .loadMemIdx "%rcx" "%r14" "%rsi" 8
  , .mov "%r13" (.imm 0)
  , .bt "%r13" (.imm 0)
  , .storeMem "%rsp" (-128) (.reg "%rax")
  , .mov "%rax" (.reg "%rbp")
  , .adcx "%rax" (.reg "%rcx")
  , .storeMem "%rsp" 8 (.reg "%rax")
  , .loadMem "%rax" "%rsp" (-128)
  , .mov "%rcx" (.imm 0)
  , .mov "%rbp" (.reg "%rcx")
  , .adcx "%rbp" (.reg "%rcx") ]

/-- Indices `114`–`127` of the decoded program. -/
def aS6 : List (JInstr 64) :=
  [ .loadMem "%rax" "%rsp" 16
  , .add "%rax" (.reg "%r9")
  , .mov "%rcx" (.reg "%rax")
  , .add "%rcx" (.reg "%rbp")
  , .mov "%rax" (.reg "%rcx")
  , .loadMem "%r14" "%rsp" 104
  , .loadMem "%r15" "%rsp" 8
  , .storeMemIdx "%r14" "%rsi" 8 (.reg "%r15")
  , .loadMem "%r14" "%rsp" 104
  , .storeMemIdx "%r14" "%r12" 8 (.reg "%rax")
  , .mov "%rbx" (.reg "%rbx")
  , .add "%r10" (.imm 1)
  , .sub "%r11" (.imm 1)
  , .cmp "%r11" (.imm 0) ]

theorem amInner_eq : amInner = tS1 ++ aS2 ++ aS3 ++ aS4 ++ aS5 ++ aS6 := by
  simp only [amInner, tS1, aS2, aS3, aS4, aS5, aS6, List.cons_append, List.nil_append]

/-! ## 2. The seeded `adcx` pair -/

/-- **A seeded `adcx` pair.** At carry-in `0`, `adcx` of `x` and `y` writes `x + y`, and the
    following `adcx` of two zero words writes the carry word `bSltu (x + y) x`. -/
theorem adcx_pair (x y : BitVec 64) :
    (x86_ADCX x y false).2 = x + y
    ∧ (x86_ADCX 0#64 0#64 ((x86_ADCX x y false).1.getD false)).2 = bSltu (x + y) x := by
  have hx := x.isLt
  have hy := y.isLt
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp [x86_ADCX, waddcarry, BitVec.toNat_add]
  · rw [MpnCarryIdiomsHand.bSltu_eq_hand]
    apply BitVec.eq_of_toNat_eq
    simp only [x86_ADCX, waddcarry, BitVec.ult, BitVec.toNat_add, Option.getD_some]
    by_cases h : 18446744073709551616 ≤ x.toNat + y.toNat
    · have hl : (x.toNat + y.toNat) % 18446744073709551616 < x.toNat := by omega
      simp [h, hl]
    · have hl : ¬ (x.toNat + y.toNat) % 18446744073709551616 < x.toNat := by omega
      simp [h, hl]

/-! ## 3. The segments' effects -/

/-- The masked multiplicand limb `a`, the row scalar `vp[jd]` (the row index in the frame
    word `0`), the low product in `%r13`, the high product spilled to `16(%rsp)`; `%rcx` is
    saved at `-128(%rsp)` around the `mulx` and restored. -/
theorem aS2_run (sa : AState) (UP VP JD : BitVec 64)
    (hup : read64 sa.mem (at' (sa.regs "%rsp") 96) = UP)
    (hvp : read64 sa.mem (at' (sa.regs "%rsp") (-8)) = VP)
    (hjd : read64 sa.mem (at' (sa.regs "%rsp") 0) = JD) :
    (runBlockA sa aS2).regs "%rsi" = read64 sa.mem (ix UP (sa.regs "%r12")) &&& sa.regs "%rsi"
    ∧ (runBlockA sa aS2).regs "%r13" = (read64 sa.mem (ix UP (sa.regs "%r12")) &&& sa.regs "%rsi")
        * read64 sa.mem (ix VP JD)
    ∧ (∀ r, r ≠ "%r9" → r ≠ "%r12" → r ≠ "%r13" → r ≠ "%rsi" → r ≠ "%r14" → r ≠ "%r15" →
        (runBlockA sa aS2).regs r = sa.regs r)
    ∧ (runBlockA sa aS2).mem = write64 (write64 sa.mem (at' (sa.regs "%rsp") (-128)) (sa.regs "%rcx"))
        (at' (sa.regs "%rsp") 16)
        (x86_MULX_lo_hi (read64 sa.mem (ix UP (sa.regs "%r12")) &&& sa.regs "%rsi")
          (read64 sa.mem (ix VP JD))).2 := by
  simp only [aS2, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_and, eA_imul, eA_mulx,
    eA_loadMem, eA_loadMemIdx, eA_storeMem, upd_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hup]
  · simp [hup, hvp, hjd]
  · intro r h1 h2 h3 h4 h5 h6
    by_cases hd : r = "%rdx"
    · subst hd; simp
    · by_cases hc : r = "%rcx"
      · subst hc; simp [rd_at_same]
      · simp [h1, h2, h3, h4, h5, h6, hd, hc]
  · simp [hup, hvp, hjd]

/-- The scratch index `un + vn` in `%r12` and the carry word `rp[un + vn]` in `%r9`. -/
theorem aS3_run (sa : AState) (VN RP : BitVec 64)
    (hvn : read64 sa.mem (at' (sa.regs "%rsp") 24) = VN)
    (hrp : read64 sa.mem (at' (sa.regs "%rsp") 104) = RP) :
    (runBlockA sa aS3).regs "%r9" = read64 sa.mem (ix RP (sa.regs "%rdi" + VN))
    ∧ (runBlockA sa aS3).regs "%r12" = sa.regs "%rdi" + VN
    ∧ (∀ r, r ≠ "%r9" → r ≠ "%r12" → r ≠ "%r14" → r ≠ "%r15" →
        (runBlockA sa aS3).regs r = sa.regs r)
    ∧ (runBlockA sa aS3).mem = sa.mem := by
  simp only [aS3, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_add, eA_loadMem, eA_loadMemIdx,
    upd_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hvn, hrp]
  · simp [hvn]
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]
  · simp

/-- Chain A: `%rbp := lo + cy` and `%r9 := bSltu (lo + cy) lo`. -/
theorem aS4_run (sa : AState) :
    (runBlockA sa aS4).regs "%rbp" = sa.regs "%r13" + sa.regs "%r9"
    ∧ (runBlockA sa aS4).regs "%r9" = bSltu (sa.regs "%r13" + sa.regs "%r9") (sa.regs "%r13")
    ∧ (∀ r, r ≠ "%r9" → r ≠ "%rcx" → r ≠ "%rbp" → (runBlockA sa aS4).regs r = sa.regs r)
    ∧ (runBlockA sa aS4).mem = sa.mem := by
  obtain ⟨p1, p2⟩ := adcx_pair (sa.regs "%r13") (sa.regs "%r9")
  simp only [aS4, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx, cfOf,
    upd_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [p1]
  · simpa using p2
  · intro r h1 h2 h3
    simp [h1, h2, h3]
  · simp

/-- Chain B: the output index `jd + t` in `%rsi`, the second sum `s1 + rp[jd + t]` spilled to
    `8(%rsp)` and its carry word in `%rbp`; `%rax` is saved at `-128(%rsp)` and restored. -/
theorem aS5_run (sa : AState) (JD RP : BitVec 64)
    (hjd : read64 sa.mem (at' (sa.regs "%rsp") 0) = JD)
    (hrp : read64 sa.mem (at' (sa.regs "%rsp") 104) = RP) :
    (runBlockA sa aS5).regs "%rsi" = JD + sa.regs "%r10"
    ∧ (runBlockA sa aS5).regs "%rbp"
        = bSltu (sa.regs "%rbp" + read64 sa.mem (ix RP (JD + sa.regs "%r10"))) (sa.regs "%rbp")
    ∧ (∀ r, r ≠ "%rsi" → r ≠ "%rcx" → r ≠ "%r13" → r ≠ "%r14" → r ≠ "%rbp" →
        (runBlockA sa aS5).regs r = sa.regs r)
    ∧ (runBlockA sa aS5).mem = write64 (write64 sa.mem (at' (sa.regs "%rsp") (-128)) (sa.regs "%rax"))
        (at' (sa.regs "%rsp") 8) (sa.regs "%rbp" + read64 sa.mem (ix RP (JD + sa.regs "%r10"))) := by
  obtain ⟨p1, p2⟩ := adcx_pair (sa.regs "%rbp") (read64 sa.mem (ix RP (JD + sa.regs "%r10")))
  simp only [aS5, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_add, eA_bt0, eA_adcx,
    cfOf, eA_loadMem, eA_loadMemIdx, eA_storeMem, upd_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hjd]
  · simpa [hjd, hrp] using p2
  · intro r h1 h2 h3 h4 h5
    by_cases ha : r = "%rax"
    · subst ha; simp [rd_at_ne _ _ _ 8 (-128) (by decide) (by decide), rd_at_same]
    · simp [h1, h2, h3, h4, h5, ha]
  · simp [hjd, hrp, p1]

/-- The carry limb `hi + k1 + k2` in `%rax`, the two output stores, the index and count steps. -/
theorem aS6_run (sa : AState) (HI RP S2 : BitVec 64)
    (hhi : read64 sa.mem (at' (sa.regs "%rsp") 16) = HI)
    (hrp : read64 sa.mem (at' (sa.regs "%rsp") 104) = RP)
    (hs2 : read64 sa.mem (at' (sa.regs "%rsp") 8) = S2)
    (hd1 : Disjoint8 (ix RP (sa.regs "%rsi")) (at' (sa.regs "%rsp") 104)) :
    (runBlockA sa aS6).regs "%r10" = sa.regs "%r10" + 1
    ∧ (runBlockA sa aS6).regs "%r11" = sa.regs "%r11" - 1
    ∧ (∀ r, r ≠ "%rax" → r ≠ "%rcx" → r ≠ "%r14" → r ≠ "%r15" → r ≠ "%r10" → r ≠ "%r11" →
        (runBlockA sa aS6).regs r = sa.regs r)
    ∧ (runBlockA sa aS6).mem = write64 (write64 sa.mem (ix RP (sa.regs "%rsi")) S2)
        (ix RP (sa.regs "%r12")) (HI + sa.regs "%r9" + sa.regs "%rbp")
    ∧ (runBlockA sa aS6).view.flagB (·.zf) = decide (sa.regs "%r11" - 1 = 0) := by
  have hsplit : aS6 = aS6.dropLast ++ [.cmp "%r11" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, aS6, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_add, eA_add_imm,
    eA_sub_imm, eA_loadMem, eA_storeMemIdx, eA_cmp, upd_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro r h1 h2 h3 h4 h5 h6
    simp only [h1, h2, h3, h4, h5, h6, String.reduceEq, ↓reduceIte]
    split <;> simp_all
  · simp [hhi, hrp, hs2, read64_write64_of_disjoint _ _ _ _ hd1]
  · simp

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmTrip
