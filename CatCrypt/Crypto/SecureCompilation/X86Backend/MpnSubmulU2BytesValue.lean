/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb-per-trip `mpn_submul_1_u2_loop_owned` on its decoded bytes

The decoded program `MpnSubmulU2Shipped.smU2Dec` is run on the address machine `aMachine`.
One trip (`smU2Body`) computes, for the limbs `u0, u1` of `up`, `r0, r1` of `rp`, the multiplier
`v` (kept in `%rdi`) and the borrow limb `cy` (kept in the frame word `24`), the word function
`smTrip`: the products and the product row as in `MpnAddmulU2BytesValue` (chain A, top word
`hT`), the complements of the row, chain B as the complement-add `r + ~t` from the not-borrow
`1`, and the borrow limb `hT + (1 - kB2)` (`smTrip_val`:
`s0 + s1·B + (u0 + u1·B)·v + cy = r0 + r1·B + cy'·B²`, `B = 2^64`).

## Main results

* `smTrip_val`: the value of the trip's word function.
* `sm_trip`: one trip of the decoded loop is `smTrip` on the two limbs.
* `smFold_val`: `value(rp'[0..2k)) + value(up[0..2k))·v = value(rp[0..2k)) + cy·B^(2k)`.
* `sm_halts`: from every entry state with the words separated, the machine halts at the `ret`
  with the fold `smFold` of the entry words in `rp` and its borrow limb in `%rax`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2BytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx eA_adc flA_adc_cf adc_zero two_mul_ofNat)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
  (waddcarry_val mul_val mulHiW_le cw_le add_cw_toNat eA_storeMem_imm eA_adcxMem x86_ADCX_eq
   adc_word adc_cf mI mI_run amOffs InFrB InOutB AMSep SavedOK savedOK_mem upd2 Keeps
   Keeps.refl Keeps.trans Keeps.slot Keeps.out bignumVal_range_succ bignumVal_congr amSavedOf
   amSavedOf_ok ArrOK ArrOK.slot at'_at')
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_xor eA_add eA_add_imm eA_sub eA_sub_imm
   eA_imul eA_mulx eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf
   rd_at_ne rd_at_same xor_allOnes)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (mulHiW)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal bignumVal_snoc)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

/-! ## 1. The word function of a trip -/

/-- The two-limb `submul_1` trip on words: the limbs `(s0, s1)` and the borrow limb. -/
def smTrip (u0 u1 r0 r1 v cy : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let a1 := waddcarry (u0 * v) cy false
  let a2 := waddcarry (u1 * v) (mulHiW u0 v) a1.1
  let hT := mulHiW u1 v + cw a2.1
  let b1 := waddcarry r0 (~~~a1.2) true
  let b2 := waddcarry r1 (~~~a2.2) b1.1
  (b1.2, b2.2, hT + (BitVec.ofNat 64 1 - cw b2.1))

theorem one_sub_cw_toNat (b : Bool) : (BitVec.ofNat 64 1 - cw b).toNat = 1 - (cw b).toNat := by
  cases b <;> rfl

/-- **The two-limb `submul_1` trip computes `r - u · v - cy`.** -/
theorem smTrip_val (u0 u1 r0 r1 v cy : BitVec 64) :
    (smTrip u0 u1 r0 r1 v cy).1.toNat + (smTrip u0 u1 r0 r1 v cy).2.1.toNat * 2 ^ 64
        + (u0.toNat + u1.toNat * 2 ^ 64) * v.toNat + cy.toNat
      = r0.toNat + r1.toNat * 2 ^ 64 + (smTrip u0 u1 r0 r1 v cy).2.2.toNat * (2 ^ 64) ^ 2 := by
  simp only [smTrip]
  have m0 := mul_val u0 v
  have m1 := mul_val u1 v
  have h1le := mulHiW_le u1 v
  have a1 := waddcarry_val (u0 * v) cy false
  have a2 := waddcarry_val (u1 * v) (mulHiW u0 v) (waddcarry (u0 * v) cy false).1
  have b1 := waddcarry_val r0 (~~~(waddcarry (u0 * v) cy false).2) true
  have b2 := waddcarry_val r1 (~~~(waddcarry (u1 * v) (mulHiW u0 v) (waddcarry (u0 * v) cy false).1).2)
    (waddcarry r0 (~~~(waddcarry (u0 * v) cy false).2) true).1
  have hT := add_cw_toNat (mulHiW u1 v) (waddcarry (u1 * v) (mulHiW u0 v) (waddcarry (u0 * v) cy false).1).1
    (by have := cw_le (waddcarry (u1 * v) (mulHiW u0 v) (waddcarry (u0 * v) cy false).1).1; omega)
  generalize (waddcarry (u0 * v) cy false) = A1 at *
  generalize (waddcarry (u1 * v) (mulHiW u0 v) A1.1) = A2 at *
  generalize (waddcarry r0 (~~~A1.2) true) = B1 at *
  generalize (waddcarry r1 (~~~A2.2) B1.1) = B2 at *
  have c0 : (cw false).toNat = 0 := rfl
  have c1 : (cw true).toNat = 1 := rfl
  rw [c0] at a1
  rw [c1] at b1
  have n0 : (~~~A1.2).toNat = 2 ^ 64 - 1 - A1.2.toNat := BitVec.toNat_not
  have n1 : (~~~A2.2).toNat = 2 ^ 64 - 1 - A2.2.toNat := BitVec.toNat_not
  rw [n0] at b1
  rw [n1] at b2
  have hu0 := u0.isLt
  have hu1 := u1.isLt
  have hv := v.isLt
  have hr0 := r0.isLt
  have hr1 := r1.isLt
  have hcy := cy.isLt
  have hs0 := B1.2.isLt
  have hs1 := B2.2.isLt
  have ht0 := A1.2.isLt
  have ht1 := A2.2.isLt
  have kb := cw_le B2.1
  have ka := cw_le B1.1
  have hP : (u0.toNat + u1.toNat * 2 ^ 64) * v.toNat
      = u0.toNat * v.toNat + u1.toNat * v.toNat * 2 ^ 64 := by ring
  have hb0 : (u0.toNat + u1.toNat * 2 ^ 64) * v.toNat ≤ (2 ^ 128 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hP] at hb0 ⊢
  generalize u0.toNat * v.toNat = Q0 at *
  generalize u1.toNat * v.toNat = Q1 at *
  have h1 := one_sub_cw_toNat B2.1
  have htop : (mulHiW u1 v + cw A2.1).toNat + (BitVec.ofNat 64 1 - cw B2.1).toNat < 2 ^ 64 := by
    rw [hT, h1]; omega
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt htop, hT, h1]
  omega

/-! ## 2. The segments of the trip -/

/-- The four loads, `rp[2t+1]` spilled to `8`. -/
def sL : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 96, .loadMemIdx "%r10" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" 104, .loadMemIdx "%r11" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" 96, .loadMem "%r15" "%rsp" 16, .loadMemIdx "%r12" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 104, .loadMem "%r15" "%rsp" 16, .loadMemIdx "%r15" "%r14" "%r15" 8
  , .storeMem "%rsp" 8 (.reg "%r15") ]

/-- One product of `x` with `%rdi`: the low word into `L` by `imul`, the high word into `x` by
    `mulx` (`%rdx` saved in `%r15`, `%rsi` at `-128`). -/
def sP (x L : String) : List (JInstr 64) :=
  [ .mov "%rcx" (.reg x), .imul "%rcx" (.reg "%rdi"), .mov L (.reg "%rcx")
  , .mov "%r15" (.reg "%rdx"), .mov "%rdx" (.reg x), .storeMem "%rsp" (-128) (.reg "%rsi")
  , .mulx "%rcx" "%rsi" (.reg "%rdx") (.reg "%rdi"), .loadMem "%rsi" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15"), .mov x (.reg "%rcx") ]

/-- Chain A, the top word into `%rbp`. -/
def sA : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r9" (.reg "%rbp"), .bt "%rcx" (.imm 0), .adcxMem "%r9" "%rsp" 24
  , .mov "%rcx" (.reg "%rax"), .adc "%rcx" (.reg "%r10"), .mov "%rax" (.imm 0)
  , .mov "%r10" (.reg "%rax"), .adc "%r10" (.reg "%rax"), .mov "%rax" (.reg "%r12")
  , .add "%rax" (.reg "%r10"), .mov "%rbp" (.reg "%rax") ]

/-- The complements of the row: `%rax := ~%r9`, `%rcx := ~%rcx`. -/
def sN : List (JInstr 64) :=
  [ .mov "%rax" (.imm 18446744073709551615), .mov "%r10" (.reg "%r9"), .xor_ "%r10" (.reg "%rax")
  , .mov "%rax" (.reg "%r10"), .mov "%r9" (.imm 18446744073709551615), .mov "%r10" (.reg "%rcx")
  , .xor_ "%r10" (.reg "%r9"), .mov "%rcx" (.reg "%r10") ]

/-- Chain B: the not-borrow seed `1`, `%r9 := r0 + ~t0 + CF`, `%rax := [8] + ~t1 + CF`. -/
def sB : List (JInstr 64) :=
  [ .mov "%r9" (.imm 1), .mov "%r10" (.imm 18446744073709551615), .mov "%r12" (.imm 0)
  , .mov "%r13" (.reg "%r9"), .bt "%r12" (.imm 0), .adcx "%r13" (.reg "%r10")
  , .mov "%r9" (.reg "%r11"), .adc "%r9" (.reg "%rax"), .loadMem "%rax" "%rsp" 8
  , .adc "%rax" (.reg "%rcx") ]

/-- The borrow `1 - CF` and the borrow limb `%rcx := %rbp + (1 - CF)`. -/
def sW : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r10" (.reg "%rcx"), .adc "%r10" (.reg "%rcx")
  , .mov "%rcx" (.imm 1), .mov "%r11" (.reg "%rcx"), .sub "%r11" (.reg "%r10")
  , .mov "%rcx" (.reg "%r11"), .mov "%r10" (.reg "%rbp"), .add "%r10" (.reg "%rcx")
  , .mov "%rcx" (.reg "%r10") ]

/-- The stores, the limb store, the trip index step, the count step, the invariant touches and
    the back-edge compare. -/
def sT : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 104, .storeMemIdx "%r14" "%rsi" 8 (.reg "%r9")
  , .loadMem "%r14" "%rsp" 104, .loadMem "%r15" "%rsp" 16, .storeMemIdx "%r14" "%r15" 8 (.reg "%rax")
  , .storeMem "%rsp" 24 (.reg "%rcx"), .loadMem "%r15" "%rsp" 32, .add "%r15" (.imm 1)
  , .storeMem "%rsp" 32 (.reg "%r15"), .sub "%r8" (.imm 1), .cmpMem "%r8" "%rsp" 40
  , .cmp "%r8" (.reg "%rdi"), .cmp "%r8" (.reg "%rbx"), .cmp "%r8" (.imm 0) ]

theorem smU2Body_eq :
    smU2Body = mI ++ sL ++ sP "%r10" "%rbp" ++ sP "%r12" "%rax" ++ sA ++ sN ++ sB ++ sW ++ sT := rfl

theorem sL_run (sa : AState) (UP RP X : BitVec 64)
    (hu : read64 sa.mem (at' (sa.regs "%rsp") 96) = UP)
    (hr : read64 sa.mem (at' (sa.regs "%rsp") 104) = RP)
    (hx : read64 sa.mem (at' (sa.regs "%rsp") 16) = X) :
    (runBlockA sa sL).regs "%r10" = read64 sa.mem (ix UP (sa.regs "%rsi"))
    ∧ (runBlockA sa sL).regs "%r11" = read64 sa.mem (ix RP (sa.regs "%rsi"))
    ∧ (runBlockA sa sL).regs "%r12" = read64 sa.mem (ix UP X)
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r15" → r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r12" →
        (runBlockA sa sL).regs r = sa.regs r)
    ∧ (runBlockA sa sL).mem = write64 sa.mem (at' (sa.regs "%rsp") 8) (read64 sa.mem (ix RP X)) := by
  simp only [sL, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_loadMemIdx, eA_storeMem, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [hu]
  · simp [hr]
  · simp [hu, hx]
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]
  · simp [hr, hx]

theorem sP0_run (sa : AState) :
    (runBlockA sa (sP "%r10" "%rbp")).regs "%rbp" = sa.regs "%r10" * sa.regs "%rdi"
    ∧ (runBlockA sa (sP "%r10" "%rbp")).regs "%r10" = mulHiW (sa.regs "%r10") (sa.regs "%rdi")
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r15" → r ≠ "%rbp" → r ≠ "%r10" →
        (runBlockA sa (sP "%r10" "%rbp")).regs r = sa.regs r)
    ∧ (runBlockA sa (sP "%r10" "%rbp")).mem
        = write64 sa.mem (at' (sa.regs "%rsp") (-128)) (sa.regs "%rsi") := by
  simp only [sP, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_imul, eA_loadMem, eA_storeMem,
    eA_mulx, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp
  · simp only [x86_MULX_lo_hi, wumul, mulHiW, high_bits]
  · intro r h1 h2 h3 h4
    by_cases h6 : r = "%rsi"
    · subst h6; simp [rd_at_same]
    · by_cases h7 : r = "%rdx"
      · subst h7; simp
      · simp [h1, h2, h3, h4, h6, h7]

theorem sP1_run (sa : AState) :
    (runBlockA sa (sP "%r12" "%rax")).regs "%rax" = sa.regs "%r12" * sa.regs "%rdi"
    ∧ (runBlockA sa (sP "%r12" "%rax")).regs "%r12" = mulHiW (sa.regs "%r12") (sa.regs "%rdi")
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r15" → r ≠ "%rax" → r ≠ "%r12" →
        (runBlockA sa (sP "%r12" "%rax")).regs r = sa.regs r)
    ∧ (runBlockA sa (sP "%r12" "%rax")).mem
        = write64 sa.mem (at' (sa.regs "%rsp") (-128)) (sa.regs "%rsi") := by
  simp only [sP, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_imul, eA_loadMem, eA_storeMem,
    eA_mulx, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp
  · simp only [x86_MULX_lo_hi, wumul, mulHiW, high_bits]
  · intro r h1 h2 h3 h4
    by_cases h6 : r = "%rsi"
    · subst h6; simp [rd_at_same]
    · by_cases h7 : r = "%rdx"
      · subst h7; simp
      · simp [h1, h2, h3, h4, h6, h7]

theorem sA_run (sa : AState) (C : BitVec 64)
    (h24 : read64 sa.mem (at' (sa.regs "%rsp") 24) = C) :
    (runBlockA sa sA).regs "%r9" = (waddcarry (sa.regs "%rbp") C false).2
    ∧ (runBlockA sa sA).regs "%rcx"
        = (waddcarry (sa.regs "%rax") (sa.regs "%r10") (waddcarry (sa.regs "%rbp") C false).1).2
    ∧ (runBlockA sa sA).regs "%rbp" = sa.regs "%r12"
        + cw (waddcarry (sa.regs "%rax") (sa.regs "%r10") (waddcarry (sa.regs "%rbp") C false).1).1
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r9" → r ≠ "%rax" → r ≠ "%r10" → r ≠ "%rbp" →
        (runBlockA sa sA).regs r = sa.regs r)
    ∧ (runBlockA sa sA).mem = sa.mem := by
  simp only [sA, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcxMem,
    eA_adc, eA_add, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · simp only [cfOf, h24, x86_ADCX_eq]
    rfl
  · simp only [cfOf, h24, x86_ADCX_eq, adc_word]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero]
    simp only [cfOf, flA_adc_cf, upd_apply, String.reduceEq, ↓reduceIte, h24, x86_ADCX_eq,
      adc_cf, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem sN_run (sa : AState) :
    (runBlockA sa sN).regs "%rax" = ~~~ sa.regs "%r9"
    ∧ (runBlockA sa sN).regs "%rcx" = ~~~ sa.regs "%rcx"
    ∧ (∀ r, r ≠ "%rax" → r ≠ "%r10" → r ≠ "%r9" → r ≠ "%rcx" → (runBlockA sa sN).regs r = sa.regs r)
    ∧ (runBlockA sa sN).mem = sa.mem := by
  simp only [sN, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_xor, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨xor_allOnes _, xor_allOnes _, ?_, trivial⟩
  intro r h1 h2 h3 h4
  simp [h1, h2, h3, h4]

theorem seed1_cf : (x86_ADCX (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) false).1
    = some true := by
  rw [show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 from rfl]
  simp only [x86_ADCX, waddcarry, BitVec.toNat_allOnes, BitVec.toNat_ofNat, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero, Option.some.injEq, decide_eq_true_eq]
  have : 2 ^ 64 - 1 + 1 = 2 ^ 64 := rfl
  omega

theorem sB_run (sa : AState) (R1 : BitVec 64)
    (h8 : read64 sa.mem (at' (sa.regs "%rsp") 8) = R1) :
    (runBlockA sa sB).regs "%r9" = (waddcarry (sa.regs "%r11") (sa.regs "%rax") true).2
    ∧ (runBlockA sa sB).regs "%rax"
        = (waddcarry R1 (sa.regs "%rcx") (waddcarry (sa.regs "%r11") (sa.regs "%rax") true).1).2
    ∧ cfOf (runBlockA sa sB)
        = (waddcarry R1 (sa.regs "%rcx") (waddcarry (sa.regs "%r11") (sa.regs "%rax") true).1).1
    ∧ (∀ r, r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r12" → r ≠ "%r13" → r ≠ "%rax" →
        (runBlockA sa sB).regs r = sa.regs r)
    ∧ (runBlockA sa sB).mem = sa.mem := by
  simp only [sB, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_adc, eA_loadMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · simp only [cfOf, adc_word]
    rfl
  · simp only [cfOf, flA_adc_cf, adc_cf, upd_apply, String.reduceEq, ↓reduceIte,
      Option.getD_some, adc_word, h8]
    rfl
  · simp only [cfOf, flA_adc_cf, adc_cf, upd_apply, String.reduceEq, ↓reduceIte,
      Option.getD_some, h8]
    rfl
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem sW_run (sa : AState) :
    (runBlockA sa sW).regs "%rcx" = sa.regs "%rbp" + (BitVec.ofNat 64 1 - cw (cfOf sa))
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r10" → r ≠ "%r11" → (runBlockA sa sW).regs r = sa.regs r)
    ∧ (runBlockA sa sW).mem = sa.mem := by
  simp only [sW, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_adc, eA_sub, eA_add,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero]
    rfl
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem sT_run (sa : AState) (RP X T : BitVec 64)
    (h1 : read64 sa.mem (at' (sa.regs "%rsp") 104) = RP)
    (h2 : read64 (write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%r9"))
      (at' (sa.regs "%rsp") 104) = RP)
    (h3 : read64 (write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%r9"))
      (at' (sa.regs "%rsp") 16) = X)
    (h4 : read64 (write64 (write64 (write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%r9"))
      (ix RP X) (sa.regs "%rax")) (at' (sa.regs "%rsp") 24) (sa.regs "%rcx"))
      (at' (sa.regs "%rsp") 32) = T) :
    (runBlockA sa sT).mem = write64 (write64 (write64 (write64 sa.mem (ix RP (sa.regs "%rsi"))
      (sa.regs "%r9")) (ix RP X) (sa.regs "%rax")) (at' (sa.regs "%rsp") 24) (sa.regs "%rcx"))
      (at' (sa.regs "%rsp") 32) (T + 1)
    ∧ (runBlockA sa sT).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r15" → r ≠ "%r8" → (runBlockA sa sT).regs r = sa.regs r)
    ∧ (runBlockA sa sT).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0) := by
  have hsplit : sT = sT.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, sT, runBlockA_cons, runBlockA_nil, eA_add_imm, eA_sub_imm,
    eA_loadMem, eA_storeMemIdx, eA_storeMem, eA_cmp, eA_cmpMem, upd_apply, String.reduceEq,
    ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h1, h2, h3, h4]
  · simp
  · intro r q1 q2 q3
    simp [q1, q2, q3]
  · simp

/-! ## 3. The memory invariant -/

/-- **The memory invariant.** The pointer words, the borrow limb `C` at `24`, the trip index
    `T` at `32`, the words `saved`, the `n` words of `up` and the accumulator `R` in the `n`
    words of `rp` (the multiplier stays in `%rdi`). -/
structure SMMem (SP RP UP : BitVec 64) (n : Nat) (R U : Nat → BitVec 64) (C T : BitVec 64)
    (saved : List (Int × BitVec 64)) (m : AMem) : Prop where
  rp : read64 m (at' SP 104) = RP
  up : read64 m (at' SP 96) = UP
  cy : read64 m (at' SP 24) = C
  ti : read64 m (at' SP 32) = T
  saved : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2
  upw : ∀ j, j < n → read64 m (ix UP (BitVec.ofNat 64 j)) = U j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

theorem SMMem.out {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : SMMem SP RP UP n R U C T saved m) {k : Nat} (hk : k < n) (w : BitVec 64) :
    SMMem SP RP UP n (fun i => if i = k then w else R i) U C T saved
      (write64 m (ix RP (BitVec.ofNat 64 k)) w) := by
  have far : ∀ a ∈ amOffs, read64 (write64 m (ix RP (BitVec.ofNat 64 k)) w) (at' SP a)
      = read64 m (at' SP a) :=
    fun a ha => read64_write64_of_disjoint _ _ _ _ (hS.rs k hk a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 104 (by decide)]; exact h.rp
  · rw [far 96 (by decide)]; exact h.up
  · rw [far 24 (by decide)]; exact h.cy
  · rw [far 32 (by decide)]; exact h.ti
  · intro e he; rw [far e.1 (savedOK_mem hsv e he)]; exact h.saved e he
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.ru k j hk hj)]
    exact h.upw j hj
  · intro i hi
    by_cases hik : i = k
    · subst hik; simp [read64_write64_same]
    · rw [read64_write64_of_disjoint _ _ _ _ (hS.rr k i hk hi (Ne.symm hik))]
      simp [hik, h.rpw i hi]

theorem SMMem.scratch {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : SMMem SP RP UP n R U C T saved m) (o : Int) (ho : o = 16 ∨ o = -128 ∨ o = 8)
    (w : BitVec 64) : SMMem SP RP UP n R U C T saved (write64 m (at' SP o) w) := by
  have hm : o ∈ amOffs := by rcases ho with rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rd_at _ _ _ o 104 (by rcases ho with rfl | rfl | rfl <;> decide)]
    rcases ho with rfl | rfl | rfl <;> simpa using h.rp
  · rw [rd_at _ _ _ o 96 (by rcases ho with rfl | rfl | rfl <;> decide)]
    rcases ho with rfl | rfl | rfl <;> simpa using h.up
  · rw [rd_at _ _ _ o 24 (by rcases ho with rfl | rfl | rfl <;> decide)]
    rcases ho with rfl | rfl | rfl <;> simpa using h.cy
  · rw [rd_at _ _ _ o 32 (by rcases ho with rfl | rfl | rfl <;> decide)]
    rcases ho with rfl | rfl | rfl <;> simpa using h.ti
  · intro e he
    have := h.saved e he
    rcases hsv e he with q | q | q | q | q | q <;> rw [q] at this ⊢ <;>
      rcases ho with rfl | rfl | rfl <;> rw [rd_at _ _ _ _ _ (by decide)] <;> simpa using this
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj o hm).symm]
    exact h.upw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o hm).symm]
    exact h.rpw i hi

theorem SMMem.setC {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : SMMem SP RP UP n R U C T saved m) (w : BitVec 64) :
    SMMem SP RP UP n R U w T saved (write64 m (at' SP 24) w) := by
  refine ⟨?_, ?_, rd_at_same _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [rd_at _ _ _ 24 104 (by decide)]; simpa using h.rp
  · rw [rd_at _ _ _ 24 96 (by decide)]; simpa using h.up
  · rw [rd_at _ _ _ 24 32 (by decide)]; simpa using h.ti
  · intro e he
    have := h.saved e he
    rcases hsv e he with q | q | q | q | q | q <;> rw [q] at this ⊢ <;>
      rw [rd_at _ _ _ _ _ (by decide)] <;> simpa using this
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj 24 (by decide)).symm]
    exact h.upw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 24 (by decide)).symm]
    exact h.rpw i hi

theorem SMMem.setT {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : SMMem SP RP UP n R U C T saved m) (w : BitVec 64) :
    SMMem SP RP UP n R U C w saved (write64 m (at' SP 32) w) := by
  refine ⟨?_, ?_, ?_, rd_at_same _ _ _ _, ?_, ?_, ?_⟩
  · rw [rd_at _ _ _ 32 104 (by decide)]; simpa using h.rp
  · rw [rd_at _ _ _ 32 96 (by decide)]; simpa using h.up
  · rw [rd_at _ _ _ 32 24 (by decide)]; simpa using h.cy
  · intro e he
    have := h.saved e he
    rcases hsv e he with q | q | q | q | q | q <;> rw [q] at this ⊢ <;>
      rw [rd_at _ _ _ _ _ (by decide)] <;> simpa using this
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj 32 (by decide)).symm]
    exact h.upw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 32 (by decide)).symm]
    exact h.rpw i hi

theorem SMMem.congr {SP RP UP : BitVec 64} {n : Nat} {R R' U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} {m : AMem} (h : SMMem SP RP UP n R U C T saved m)
    (hR : ∀ i, i < n → R i = R' i) : SMMem SP RP UP n R' U C T saved m :=
  ⟨h.rp, h.up, h.cy, h.ti, h.saved, h.upw, fun i hi => (h.rpw i hi).trans (hR i hi)⟩

/-! ## 4. One trip -/

/-- The registers a trip writes. -/
def smTripRegs : List String :=
  ["%rsi", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15", "%rcx", "%rbp", "%rax", "%r8"]

/-- **One trip is `smTrip` on the two limbs**, with the multiplier `V` in `%rdi`. -/
theorem sm_trip {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) (t : Nat)
    (ht : 2 * t + 2 ≤ n) (sa : AState) (hrsp : sa.regs "%rsp" = SP) (hrdi : sa.regs "%rdi" = V)
    (hM : SMMem SP RP UP n R U C (BitVec.ofNat 64 t) saved sa.mem) :
    SMMem SP RP UP n
        (upd2 R t (smTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).1
          (smTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).2.1) U
        (smTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).2.2
        (BitVec.ofNat 64 (t + 1)) saved (runBlockA sa smU2Body).mem
    ∧ (runBlockA sa smU2Body).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ∉ smTripRegs → (runBlockA sa smU2Body).regs r = sa.regs r)
    ∧ (runBlockA sa smU2Body).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa smU2Body).mem := by
  have h0 : 2 * t < n := by omega
  have h1 : 2 * t + 1 < n := by omega
  rw [smU2Body_eq]
  simp only [runBlockA_append]
  -- indices
  obtain ⟨i6, iM, fI⟩ := mI_run sa t (by rw [hrsp]; exact hM.ti)
  generalize hs1 : runBlockA sa mI = s1 at i6 iM fI
  rw [hrsp] at iM
  have e1sp : s1.regs "%rsp" = SP := (fI _ (by decide) (by decide) (by decide) (by decide)).trans hrsp
  have M1 := hM.scratch hS hsv 16 (.inl rfl) (BitVec.ofNat 64 (2 * t + 1))
  rw [← iM] at M1
  have h16a : read64 s1.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by rw [iM, rd_at_same]
  -- loads
  obtain ⟨l10, l11, l12, fL, mL'⟩ := sL_run s1 UP RP (BitVec.ofNat 64 (2 * t + 1))
    (by rw [e1sp]; exact M1.up) (by rw [e1sp]; exact M1.rp) (by rw [e1sp]; exact h16a)
  generalize hs2 : runBlockA s1 sL = s2 at l10 l11 l12 fL mL'
  rw [i6, M1.upw _ h0] at l10
  rw [i6, M1.rpw _ h0] at l11
  rw [M1.upw _ h1] at l12
  rw [e1sp, M1.rpw _ h1] at mL'
  have e2sp : s2.regs "%rsp" = SP :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e1sp
  have e2si : s2.regs "%rsi" = BitVec.ofNat 64 (2 * t) :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans i6
  have e2di : s2.regs "%rdi" = V :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((fI _ (by decide) (by decide) (by decide) (by decide)).trans hrdi)
  have M2 := M1.scratch hS hsv 8 (.inr (.inr rfl)) (R (2 * t + 1))
  rw [← mL'] at M2
  have h16b : read64 s2.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [mL', rd_at _ _ _ 8 16 (by decide)]; simpa using h16a
  have h8b : read64 s2.mem (at' SP 8) = R (2 * t + 1) := by rw [mL', rd_at_same]
  -- products
  obtain ⟨p0lo, p0hi, fP0, mP0'⟩ := sP0_run s2
  generalize hs3 : runBlockA s2 (sP "%r10" "%rbp") = s3 at p0lo p0hi fP0 mP0'
  rw [l10, e2di] at p0lo p0hi
  rw [e2sp] at mP0'
  have M3 := M2.scratch hS hsv (-128) (.inr (.inl rfl)) (s2.regs "%rsi")
  rw [← mP0'] at M3
  have h16c : read64 s3.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [mP0', rd_at _ _ _ (-128) 16 (by decide)]; simpa using h16b
  have h8c : read64 s3.mem (at' SP 8) = R (2 * t + 1) := by
    rw [mP0', rd_at _ _ _ (-128) 8 (by decide)]; simpa using h8b
  have e3sp : s3.regs "%rsp" = SP := (fP0 _ (by decide) (by decide) (by decide) (by decide)).trans e2sp
  have e3di : s3.regs "%rdi" = V := (fP0 _ (by decide) (by decide) (by decide) (by decide)).trans e2di
  obtain ⟨p1lo, p1hi, fP1, mP1'⟩ := sP1_run s3
  generalize hs4 : runBlockA s3 (sP "%r12" "%rax") = s4 at p1lo p1hi fP1 mP1'
  rw [fP0 _ (by decide) (by decide) (by decide) (by decide), l12, e3di] at p1lo p1hi
  rw [e3sp] at mP1'
  have M4 := M3.scratch hS hsv (-128) (.inr (.inl rfl)) (s3.regs "%rsi")
  rw [← mP1'] at M4
  have h16d : read64 s4.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [mP1', rd_at _ _ _ (-128) 16 (by decide)]; simpa using h16c
  have h8d : read64 s4.mem (at' SP 8) = R (2 * t + 1) := by
    rw [mP1', rd_at _ _ _ (-128) 8 (by decide)]; simpa using h8c
  have e4sp : s4.regs "%rsp" = SP := (fP1 _ (by decide) (by decide) (by decide) (by decide)).trans e3sp
  have e4bp : s4.regs "%rbp" = U (2 * t) * V :=
    (fP1 _ (by decide) (by decide) (by decide) (by decide)).trans p0lo
  have e4r10 : s4.regs "%r10" = mulHiW (U (2 * t)) V :=
    (fP1 _ (by decide) (by decide) (by decide) (by decide)).trans p0hi
  -- chain A
  obtain ⟨a9, aCx, aBp, fA, mA'⟩ := sA_run s4 C (by rw [e4sp]; exact M4.cy)
  generalize hs5 : runBlockA s4 sA = s5 at a9 aCx aBp fA mA'
  rw [e4bp] at a9 aCx aBp
  rw [p1lo, e4r10] at aCx aBp
  rw [p1hi] at aBp
  -- complements
  obtain ⟨nAx, nCx, fN, mN'⟩ := sN_run s5
  generalize hs6 : runBlockA s5 sN = s6 at nAx nCx fN mN'
  rw [a9] at nAx
  rw [aCx] at nCx
  -- chain B
  have e6sp : s6.regs "%rsp" = SP := by
    rw [fN _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide), e4sp]
  have m6 : s6.mem = s4.mem := by rw [mN', mA']
  obtain ⟨b9, bAx, bCf, fB, mB'⟩ := sB_run s6 (R (2 * t + 1)) (by rw [e6sp, m6]; exact h8d)
  generalize hs7 : runBlockA s6 sB = s7 at b9 bAx bCf fB mB'
  have e6r11 : s6.regs "%r11" = R (2 * t) := by
    rw [fN _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide), l11]
  rw [e6r11, nAx] at b9 bAx bCf
  rw [nCx] at bAx bCf
  -- the borrow limb
  obtain ⟨wCx, fW, mW'⟩ := sW_run s7
  generalize hs8 : runBlockA s7 sW = s8 at wCx fW mW'
  have e7bp : s7.regs "%rbp" = mulHiW (U (2 * t + 1)) V
      + cw (waddcarry (U (2 * t + 1) * V) (mulHiW (U (2 * t)) V)
          (waddcarry (U (2 * t) * V) C false).1).1 := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide) (by decide), aBp]
  rw [e7bp, bCf] at wCx
  -- registers into the tail
  have f8 : ∀ r, r ∉ smTripRegs → s8.regs r = sa.regs r := by
    intro r hr
    simp only [smTripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, -⟩ := hr
    rw [fW r q9 q3 q4, fB r q2 q3 q5 q6 q11, fN r q11 q3 q2 q9, fA r q9 q2 q11 q3 q10,
      fP1 r q9 q8 q11 q5, fP0 r q9 q8 q10 q3, fL r q7 q8 q3 q4 q5, fI r q1 q2 q3 q8]
  have e8sp : s8.regs "%rsp" = SP := (f8 _ (by decide)).trans hrsp
  have e8si : s8.regs "%rsi" = BitVec.ofNat 64 (2 * t) := by
    rw [fW _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide), e2si]
  have e8r8 : s8.regs "%r8" = sa.regs "%r8" := by
    rw [fW _ (by decide) (by decide) (by decide),
      fB _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fN _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fI _ (by decide) (by decide) (by decide) (by decide)]
  have e8r9 : s8.regs "%r9" = s7.regs "%r9" := fW _ (by decide) (by decide) (by decide)
  have e8ax : s8.regs "%rax" = s7.regs "%rax" := fW _ (by decide) (by decide) (by decide)
  have m8 : s8.mem = s4.mem := by rw [mW', mB', m6]
  rw [← m8] at M4 h16d
  have hq : smTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C
      = (s8.regs "%r9", s8.regs "%rax", s8.regs "%rcx") := by
    rw [e8r9, e8ax, b9, bAx, wCx]; rfl
  rw [hq]
  have d0 := hS.rs (2 * t) h0
  have d1 := hS.rs (2 * t + 1) h1
  have T1 : read64 (write64 s8.mem (ix RP (s8.regs "%rsi")) (s8.regs "%r9"))
      (at' (s8.regs "%rsp") 104) = RP := by
    rw [e8sp, e8si, read64_write64_of_disjoint _ _ _ _ (d0 104 (by decide))]; exact M4.rp
  have T2 : read64 (write64 s8.mem (ix RP (s8.regs "%rsi")) (s8.regs "%r9"))
      (at' (s8.regs "%rsp") 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [e8sp, e8si, read64_write64_of_disjoint _ _ _ _ (d0 16 (by decide))]; exact h16d
  have T3 : read64 (write64 (write64 (write64 s8.mem (ix RP (s8.regs "%rsi")) (s8.regs "%r9"))
      (ix RP (BitVec.ofNat 64 (2 * t + 1))) (s8.regs "%rax")) (at' (s8.regs "%rsp") 24)
        (s8.regs "%rcx")) (at' (s8.regs "%rsp") 32) = BitVec.ofNat 64 t := by
    rw [e8sp, rd_at _ _ _ 24 32 (by decide)]
    simp only [show ¬ (24 : Int) = 32 from by decide, ite_false]
    rw [read64_write64_of_disjoint _ _ _ _ (d1 32 (by decide)), e8si,
      read64_write64_of_disjoint _ _ _ _ (d0 32 (by decide))]
    exact M4.ti
  obtain ⟨tm, t8, fT, tz⟩ := sT_run s8 RP (BitVec.ofNat 64 (2 * t + 1)) (BitVec.ofNat 64 t)
    (by rw [e8sp]; exact M4.rp) T1 T2 T3
  generalize hs9 : runBlockA s8 sT = s9 at tm t8 fT tz
  rw [e8si, e8sp] at tm
  have K8 : Keeps SP RP n sa.mem s8.mem := by
    rw [m8, mP1', mP0', mL', iM]
    exact Keeps.slot hS (-128) (by decide) _ (Keeps.slot hS (-128) (by decide) _
      (Keeps.slot hS 8 (by decide) _ (Keeps.slot hS 16 (by decide) _ (Keeps.refl _))))
  have e1 : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by simp [BitVec.ofNat_add]
  refine ⟨?_, by rw [t8, e8r8], ?_, by rw [tz, e8r8], ?_⟩
  · rw [tm, e1]
    have N := (((M4.out hS hsv h0 (s8.regs "%r9")).out hS hsv h1 (s8.regs "%rax")).setC hS hsv
      (s8.regs "%rcx")).setT hS hsv (BitVec.ofNat 64 t + 1)
    rw [e1] at N
    refine N.congr ?_
    intro i hi
    simp only [upd2]
  · intro r hr
    have hr' := hr
    simp only [smTripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨-, -, -, -, -, -, q7, q8, -, -, -, q12⟩ := hr'
    rw [fT r q7 q8 q12]
    exact f8 r hr
  · rw [tm]
    exact Keeps.slot hS 32 (by decide) _ (Keeps.slot hS 24 (by decide) _
      (Keeps.out _ h1 _ (Keeps.out _ h0 _ K8)))

/-! ## 5. The word model of the loop -/

/-- One trip of the model on `(accumulator, borrow limb)`. -/
def smStep (U : Nat → BitVec 64) (V : BitVec 64) (st : (Nat → BitVec 64) × BitVec 64) (t : Nat) :
    (Nat → BitVec 64) × BitVec 64 :=
  (upd2 st.1 t (smTrip (U (2 * t)) (U (2 * t + 1)) (st.1 (2 * t)) (st.1 (2 * t + 1)) V st.2).1
      (smTrip (U (2 * t)) (U (2 * t + 1)) (st.1 (2 * t)) (st.1 (2 * t + 1)) V st.2).2.1,
    (smTrip (U (2 * t)) (U (2 * t + 1)) (st.1 (2 * t)) (st.1 (2 * t + 1)) V st.2).2.2)

/-- `k` trips of the model. -/
def smFold (U : Nat → BitVec 64) (V : BitVec 64) (k : Nat) (st : (Nat → BitVec 64) × BitVec 64) :
    (Nat → BitVec 64) × BitVec 64 :=
  (List.range k).foldl (smStep U V) st

theorem smFold_succ (U : Nat → BitVec 64) (V : BitVec 64) (k : Nat)
    (st : (Nat → BitVec 64) × BitVec 64) :
    smFold U V (k + 1) st = smStep U V (smFold U V k st) k := by
  simp [smFold, List.range_succ, List.foldl_append]

/-- **The value of the model.** After `k` trips from `(R0, C0)`, the words `≥ 2k` are those
    of `R0`, and `value(R[0..2k)) + value(U[0..2k)) · V + C0 = value(R0[0..2k)) + C · B^(2k)`. -/
theorem smFold_val (U R0 : Nat → BitVec 64) (V C0 : BitVec 64) :
    ∀ k, (∀ i, 2 * k ≤ i → (smFold U V k (R0, C0)).1 i = R0 i)
      ∧ bignumVal ((List.range (2 * k)).map (smFold U V k (R0, C0)).1)
          + bignumVal ((List.range (2 * k)).map U) * V.toNat + C0.toNat
        = bignumVal ((List.range (2 * k)).map R0)
          + (smFold U V k (R0, C0)).2.toNat * (2 ^ 64) ^ (2 * k) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ => rfl, by simp [smFold, bignumVal]⟩
  | succ k ih =>
      obtain ⟨hf, hv⟩ := ih
      rw [smFold_succ]
      generalize smFold U V k (R0, C0) = st at hf hv
      have e0 := hf (2 * k) le_rfl
      have e1 := hf (2 * k + 1) (by omega)
      have hq := smTrip_val (U (2 * k)) (U (2 * k + 1)) (st.1 (2 * k)) (st.1 (2 * k + 1)) V st.2
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [smStep, upd2, show ¬ (i = 2 * k + 1) from by omega,
          show ¬ (i = 2 * k) from by omega, ite_false]
        exact hf i (by omega)
      · have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        simp only [smStep]
        rw [h2, bignumVal_range_succ, bignumVal_range_succ, bignumVal_range_succ,
          bignumVal_range_succ, bignumVal_range_succ, bignumVal_range_succ]
        rw [bignumVal_congr (upd2 st.1 k _ _) st.1 (2 * k) (fun i hi => by
          simp only [upd2, show ¬ (i = 2 * k + 1) from by omega,
            show ¬ (i = 2 * k) from by omega, ite_false])]
        simp only [upd2, show ¬ (2 * k = 2 * k + 1) from by omega,
          show ¬ (2 * k + 1 = 2 * k) from by omega, ite_false, ite_true]
        rw [e0, e1] at hq ⊢
        generalize (smTrip (U (2 * k)) (U (2 * k + 1)) (R0 (2 * k)) (R0 (2 * k + 1)) V st.2) = q at hq ⊢
        have hp1 : ((2 : Nat) ^ 64) ^ (2 * k + 1) = ((2 : Nat) ^ 64) ^ (2 * k) * 2 ^ 64 := pow_succ _ _
        have hp2 : ((2 : Nat) ^ 64) ^ (2 * k + 1 + 1)
            = ((2 : Nat) ^ 64) ^ (2 * k) * 2 ^ 64 * 2 ^ 64 := by rw [pow_succ, hp1]
        rw [hp2, hp1]
        generalize ((2 : Nat) ^ 64) ^ (2 * k) = P at hv ⊢
        generalize (2 : Nat) ^ 64 = B at hq hv ⊢
        rw [sq] at hq
        linear_combination hv + P * hq

/-! ## 6. The loop -/

theorem smU2Dec_body : smU2Dec = (smU2Pre.map RInstr.op ++ [RInstr.jcc 4 117])
      ++ smU2Body.map RInstr.op ++ ([RInstr.jcc 5 22] ++ smU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [smU2Dec, List.append_assoc]

theorem smU2Dec_pre : smU2Dec = ([] : List RInstr) ++ smU2Pre.map RInstr.op
      ++ ([RInstr.jcc 4 117] ++ smU2Body.map RInstr.op ++ [RInstr.jcc 5 22]
        ++ smU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [smU2Dec, List.append_assoc, List.nil_append]

theorem smU2Dec_post : smU2Dec = (smU2Pre.map RInstr.op ++ [RInstr.jcc 4 117]
      ++ smU2Body.map RInstr.op ++ [RInstr.jcc 5 22]) ++ smU2Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [smU2Dec, List.append_assoc]

theorem reach_body (s : AState) : Reaches aMachine smU2Dec 22 s 116 (runBlockA s smU2Body) := by
  have h := reaches_ops aMachine (smU2Pre.map RInstr.op ++ [RInstr.jcc 4 117]) smU2Body
    ([RInstr.jcc 5 22] ++ smU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← smU2Dec_body] at h
  exact h

theorem reach_pre (s : AState) : Reaches aMachine smU2Dec 0 s 21 (runBlockA s smU2Pre) := by
  have h := reaches_ops aMachine [] smU2Pre
    ([RInstr.jcc 4 117] ++ smU2Body.map RInstr.op ++ [RInstr.jcc 5 22]
      ++ smU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← smU2Dec_pre] at h
  exact h

theorem reach_post (s : AState) : Reaches aMachine smU2Dec 117 s 125 (runBlockA s smU2Post) := by
  have h := reaches_ops aMachine (smU2Pre.map RInstr.op ++ [RInstr.jcc 4 117]
      ++ smU2Body.map RInstr.op ++ [RInstr.jcc 5 22]) smU2Post [RInstr.ret] s
  rw [aMachine_runBlock, ← smU2Dec_post] at h
  exact h

theorem smU2Dec_21 : smU2Dec[21]? = some (.jcc 4 117) := rfl
theorem smU2Dec_116 : smU2Dec[116]? = some (.jcc 5 22) := rfl
theorem smU2Dec_125 : smU2Dec[125]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips.** From index `22` with the count `k > 0` in
    `%r8`, the multiplier in `%rdi`, the borrow `0` and the trip index `0` in the frame, the
    machine reaches index `117` with `smFold` of the entry accumulator in the words of `rp` and
    its borrow limb at `24`. -/
theorem sm_loop {SP RP UP V : BitVec 64} {k : Nat} {R0 U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP (2 * k)) (hsv : SavedOK saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = V)
    (hr8 : s0.regs "%r8" = BitVec.ofNat 64 k)
    (hM : SMMem SP RP UP (2 * k) R0 U 0#64 (BitVec.ofNat 64 0) saved s0.mem) :
    ∃ s', Reaches aMachine smU2Dec 22 s0 117 s'
      ∧ (∀ r, r ∉ smTripRegs → s'.regs r = s0.regs r)
      ∧ SMMem SP RP UP (2 * k) (smFold U V k (R0, 0#64)).1 U (smFold U V k (R0, 0#64)).2
          (BitVec.ofNat 64 k) saved s'.mem
      ∧ Keeps SP RP (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ smTripRegs → s.regs r = s0.regs r) ∧ s.regs "%r8" = BitVec.ofNat 64 (k - t)
      ∧ SMMem SP RP UP (2 * k) (smFold U V t (R0, 0#64)).1 U (smFold U V t (R0, 0#64)).2
          (BitVec.ofNat 64 t) saved s.mem
      ∧ Keeps SP RP (2 * k) s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine smU2Dec 22 s 116 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, h8, hm, hkp⟩
    obtain ⟨M', e8, f', z', kp'⟩ := sm_trip hS hsv t (by omega) s
      ((hf _ (by simp [smTripRegs])).trans hrsp) ((hf _ (by simp [smTripRegs])).trans hrdi) hm
    have h8' : s.regs "%r8" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [h8]; congr 1; omega
    refine ⟨runBlockA s smU2Body, reach_body s, ?_, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s smU2Body).view.flagB (·.zf) = _
      rw [z', h8', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [e8, h8', cnt_dec]; congr 1
    · rw [smFold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, by simpa using hr8, by simpa [smFold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, hm, hkp⟩ :=
    reaches_doWhile aMachine smU2Dec 22 116 smU2Dec_116 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hm, hkp⟩

/-! ## 7. Prologue and epilogue -/

/-- **The prologue.** From the entry state, the frame base is `%rsp - 112`, `%r8` holds the
    block count `k`, `%rdi` the multiplier `%rcx`, the invariant holds with the borrow `0`, the
    trip index `0`, the entry words of `up` and `rp` and the callee-saved registers saved, and
    the zero flag says whether `k = 0`. -/
theorem pre_run (s0 : AState) (n k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AMSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") n) :
    (runBlockA s0 smU2Pre).regs "%rsp" = at' (s0.regs "%rsp") (-112)
    ∧ (runBlockA s0 smU2Pre).regs "%r8" = BitVec.ofNat 64 k
    ∧ (runBlockA s0 smU2Pre).regs "%rdi" = s0.regs "%rcx"
    ∧ SMMem (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") n
        (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 0) (amSavedOf s0) (runBlockA s0 smU2Pre).mem
    ∧ (runBlockA s0 smU2Pre).view.flagB (·.zf) = decide (BitVec.ofNat 64 k = 0)
    ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") n s0.mem (runBlockA s0 smU2Pre).mem := by
  have arr0 : ArrOK (s0.regs "%rdi") (s0.regs "%rsi") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) s0.mem :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hA : ArrOK (s0.regs "%rdi") (s0.regs "%rsi") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) (runBlockA s0 smU2Pre).mem ∧
      Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") n s0.mem (runBlockA s0 smU2Pre).mem := by
    simp only [smU2Pre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_lea_self,
      eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
    generalize at' (s0.regs "%rsp") (-112) = SP at hS ⊢
    constructor
    · iterate 13 refine ArrOK.slot hS _ (by decide) _ ?_
      exact arr0
    · iterate 13 refine Keeps.slot hS _ (by decide) _ ?_
      exact Keeps.refl _
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, fun j hj => hA.1.upw j hj,
    fun i hi => hA.1.rpw i hi⟩, ?_, hA.2⟩
  all_goals
    have hsplit : smU2Pre = smU2Pre.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
    rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil]
  all_goals try rw [cmp0_zf]
  all_goals
    simp only [List.dropLast, smU2Pre, runBlockA_cons, runBlockA_nil, eA_mov_reg,
      eA_lea_self, eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply,
      String.reduceEq, ↓reduceIte]
  all_goals generalize at' (s0.regs "%rsp") (-112) = SP at hS ⊢
  all_goals first
    | (simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte, hrdx]; done)
    | (intro e he
       simp only [amSavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte])

/-- The epilogue is that of the `addmul_1` kernel. -/
theorem smU2Post_eq : smU2Post = MpnAddmulU2Shipped.amU2Post := rfl

/-! ## 8. The run of the program -/

/-- **`mpn_submul_1_u2_loop_owned` halts with the model fold in `rp` and its borrow limb in
    `%rax`.** From an entry state with `rp`, `up`, the block count `k` and `v` in `%rdi`,
    `%rsi`, `%rdx`, `%rcx` and the `2k` words separated (`AMSep`, frame base `%rsp - 112`), the
    machine runs the decoded program to its `ret` with the `2k` words of `rp` holding `smFold`
    of the entry words from borrow `0`, `%rax` its borrow limb, `%rsp` and the callee-saved
    registers as at the entry, and the memory outside the frame bytes and the `2k` words of
    `rp` as at the entry. -/
theorem sm_halts (s0 : AState) (k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AMSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (2 * k)) :
    ∃ s', Halts aMachine smU2Dec 0 s0 s'
      ∧ (∀ i, i < 2 * k → wordsOf s'.mem (s0.regs "%rdi") i
          = (smFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 i)
      ∧ s'.regs "%rax" = (smFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p8, pdi, pM, pz, pk⟩ := pre_run s0 (2 * k) k hrdx hS
  generalize hs1 : runBlockA s0 smU2Pre = s1 at p1 p8 pdi pM pz pk
  have hr1 : Reaches aMachine smU2Dec 0 s0 21 s1 := hs1 ▸ reach_pre s0
  obtain ⟨s2, hr2, e2, M2, K2⟩ : ∃ s2, Reaches aMachine smU2Dec 0 s0 117 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-112)
      ∧ SMMem (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi")
          (2 * k) (smFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 (wordsOf s0.mem (s0.regs "%rsi"))
          (smFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2 (BitVec.ofNat 64 k) (amSavedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [smFold] using pM, pk⟩
      rw [step_je aMachine smU2Dec 21 117 s1 smU2Dec_21]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine smU2Dec 21 s1 = some (.go 22 s1) := by
        rw [step_je aMachine smU2Dec 21 117 s1 smU2Dec_21]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, M2, K2⟩ := sm_loop hS (amSavedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 pdi p8 pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-112) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := MpnAddmulU2BytesValue.post_run s0 s2 _ e2 M2.saved
  rw [← smU2Post_eq] at q1 q2 q3 q4
  refine ⟨runBlockA s2 smU2Post, halts_of_reaches (hr2.trans (reach_post s2)) smU2Dec_125, ?_,
    by rw [q3]; exact M2.cy, by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2BytesValue
