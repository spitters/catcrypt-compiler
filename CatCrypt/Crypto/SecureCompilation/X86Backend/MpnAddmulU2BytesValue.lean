/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront

@[expose] public section

set_option autoImplicit false

/-!
# The two-limb-per-trip `mpn_addmul_1_u2_loop_owned` on its decoded bytes

The decoded program `MpnAddmulU2Shipped.amU2Dec` is run on the address machine `aMachine`.
One trip (`amU2Body`) computes, for the limbs `u0 = up[2t]`, `u1 = up[2t+1]`, `r0 = rp[2t]`,
`r1 = rp[2t+1]`, the multiplier `v` and the carry limb `cy` (kept in the frame word `24`), the
word function `amTrip`: the products by `imul` (low) and `mulx` (high), chain A
(`t0 + kA1·B = lo0 + cy`, `t1 + kA2·B = lo1 + hi0 + kA1`, top word `hi1 + kA2`), chain B
(`s0 + kB1·B = r0 + t0`, `s1 + kB2·B = r1 + t1 + kB1`) and the carry limb `hT + kB2`
(`amTrip_val`: `s0 + s1·B + cy'·B² = r0 + r1·B + (u0 + u1·B)·v + cy`, `B = 2^64`).

## Main results

* `amTrip_val`: the value of the trip's word function.
* `am_trip`: one trip of the decoded loop is `amTrip` on the two limbs.
* `am_halts`: from every entry state with the words separated, the machine halts at the `ret`
  with the fold `amFold` of the entry words in `rp` and its carry limb in `%rax`.
* `amFold_val`: `value(rp'[0..2k)) + cy·B^(2k) = value(rp[0..2k)) + value(up[0..2k))·v`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx eA_adc flA_adc_cf adc_zero two_mul_ofNat)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_add eA_add_imm eA_sub_imm eA_imul eA_mulx
   eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf rd_at_ne
   rd_at_same)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL mulx_hi)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (mulHiW)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal bignumVal_snoc)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)

/-! ## 1. The word function of a trip -/

/-- The two-limb trip on words: the limbs `(s0, s1)` and the carry limb, from
    `(u0, u1, r0, r1, v, cy)`. -/
def amTrip (u0 u1 r0 r1 v cy : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let a1 := waddcarry (u0 * v) cy false
  let a2 := waddcarry (u1 * v) (mulHiW u0 v) a1.1
  let hT := mulHiW u1 v + cw a2.1
  let b1 := waddcarry r0 a1.2 false
  let b2 := waddcarry r1 a2.2 b1.1
  (b1.2, b2.2, hT + cw b2.1)

theorem waddcarry_val (x y : BitVec 64) (c : Bool) :
    (waddcarry x y c).2.toNat + (cw (waddcarry x y c).1).toNat * 2 ^ 64
      = x.toNat + y.toNat + (cw c).toNat := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [waddcarry, cw_toNat, BitVec.toNat_ofNat]
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] <;> split <;> omega

theorem mul_val (a b : BitVec 64) :
    (a * b).toNat + (mulHiW a b).toNat * 2 ^ 64 = a.toNat * b.toNat := by
  simp only [BitVec.toNat_mul, mulHiW, BitVec.toNat_ofNat]
  have ha := a.isLt
  have hb := b.isLt
  have h : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    exact Nat.mul_lt_mul'' ha hb
  rw [Nat.mod_eq_of_lt h]
  exact Nat.mod_add_div' _ _

theorem mulHiW_le (a b : BitVec 64) : (mulHiW a b).toNat ≤ 2 ^ 64 - 2 := by
  have h := mul_val a b
  have ha := a.isLt
  have hb := b.isLt
  have hl := (a * b).toNat.zero_le
  have hab : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  generalize a.toNat * b.toNat = P at h hab
  generalize (mulHiW a b).toNat = H at h ⊢
  have h2 : (2:Nat) ^ 64 = 18446744073709551616 := rfl
  rw [h2] at hab h ⊢
  omega

theorem cw_le (b : Bool) : (cw b).toNat ≤ 1 := by rw [cw_toNat]; split <;> omega

theorem add_cw_toNat (x : BitVec 64) (b : Bool) (h : x.toNat + (cw b).toNat < 2 ^ 64) :
    (x + cw b).toNat = x.toNat + (cw b).toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- **The two-limb addmul trip computes `r + u · v + cy`.** -/
theorem amTrip_val (u0 u1 r0 r1 v cy : BitVec 64) :
    (amTrip u0 u1 r0 r1 v cy).1.toNat + (amTrip u0 u1 r0 r1 v cy).2.1.toNat * 2 ^ 64
        + (amTrip u0 u1 r0 r1 v cy).2.2.toNat * (2 ^ 64) ^ 2
      = r0.toNat + r1.toNat * 2 ^ 64 + (u0.toNat + u1.toNat * 2 ^ 64) * v.toNat + cy.toNat := by
  simp only [amTrip]
  have m0 := mul_val u0 v
  have m1 := mul_val u1 v
  have h1le := mulHiW_le u1 v
  have a1 := waddcarry_val (u0 * v) cy false
  have a2 := waddcarry_val (u1 * v) (mulHiW u0 v) (waddcarry (u0 * v) cy false).1
  have b1 := waddcarry_val r0 (waddcarry (u0 * v) cy false).2 false
  have b2 := waddcarry_val r1 (waddcarry (u1 * v) (mulHiW u0 v) (waddcarry (u0 * v) cy false).1).2
    (waddcarry r0 (waddcarry (u0 * v) cy false).2 false).1
  have hT := add_cw_toNat (mulHiW u1 v) (waddcarry (u1 * v) (mulHiW u0 v) (waddcarry (u0 * v) cy false).1).1
    (by have := cw_le (waddcarry (u1 * v) (mulHiW u0 v) (waddcarry (u0 * v) cy false).1).1; omega)
  generalize (waddcarry (u0 * v) cy false) = A1 at *
  generalize (waddcarry (u1 * v) (mulHiW u0 v) A1.1) = A2 at *
  generalize (waddcarry r0 A1.2 false) = B1 at *
  generalize (waddcarry r1 A2.2 B1.1) = B2 at *
  have c0 : (cw false).toNat = 0 := rfl
  rw [c0] at a1 b1
  -- the top word does not wrap
  have hu0 := u0.isLt
  have hu1 := u1.isLt
  have hv := v.isLt
  have hr0 := r0.isLt
  have hr1 := r1.isLt
  have hcy := cy.isLt
  have hs0 := B1.2.isLt
  have hs1 := B2.2.isLt
  have kb := cw_le B2.1
  have hP : (u0.toNat + u1.toNat * 2 ^ 64) * v.toNat
      = u0.toNat * v.toNat + u1.toNat * v.toNat * 2 ^ 64 := by ring
  have hb0 : (u0.toNat + u1.toNat * 2 ^ 64) * v.toNat ≤ (2 ^ 128 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [hP] at hb0 ⊢
  generalize u0.toNat * v.toNat = Q0 at *
  generalize u1.toNat * v.toNat = Q1 at *
  have htop : (mulHiW u1 v + cw A2.1).toNat + (cw B2.1).toNat < 2 ^ 64 := by
    rw [hT]; omega
  rw [add_cw_toNat _ _ htop, hT]
  omega

/-! ## 2. The instructions and the segments of the trip -/

theorem eA_storeMem_imm (sa : AState) (b : String) (o : Int) (v : Nat) :
    evalInstrA sa (.storeMem b o (.imm v))
      = ⟨sa.regs, sa.flags, write64 sa.mem (at' (sa.regs b) o) (BitVec.ofNat 64 v)⟩ := rfl

theorem eA_adcxMem (sa : AState) (d b : String) (o : Int) :
    evalInstrA sa (.adcxMem d b o)
      = ⟨upd sa.regs d (x86_ADCX (sa.regs d) (read64 sa.mem (at' (sa.regs b) o)) (cfOf sa)).2,
         { sa.flags with cf := (x86_ADCX (sa.regs d) (read64 sa.mem (at' (sa.regs b) o))
            (cfOf sa)).1 }, sa.mem⟩ := rfl

/-- The indices: `%rsi = 2t`, `%r10 = %r15 = 2t + 1`, and `2t + 1` spilled to `16`. -/
def mI : List (JInstr 64) :=
  [ .mov "%rsi" (.imm 2), .loadMem "%r9" "%rsp" 32, .imul "%r9" (.reg "%rsi")
  , .mov "%rsi" (.reg "%r9"), .mov "%r9" (.imm 1), .mov "%r10" (.reg "%rsi")
  , .add "%r10" (.reg "%r9"), .mov "%r15" (.reg "%r10"), .storeMem "%rsp" 16 (.reg "%r15") ]

/-- The four loads `%r10 = up[2t]`, `%r11 = rp[2t]`, `%r12 = up[2t+1]`, `%r13 = rp[2t+1]`. -/
def mL : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 96, .loadMemIdx "%r10" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" 104, .loadMemIdx "%r11" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" 96, .loadMem "%r15" "%rsp" 16, .loadMemIdx "%r12" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 104, .loadMem "%r15" "%rsp" 16, .loadMemIdx "%r13" "%r14" "%r15" 8 ]

/-- One product of `x` with the multiplier at `8`: the low word into `L` by `imul`, the high
    word into `x` by `mulx` (`%rdx` saved in `%r15`, `%rsi` saved at `-128`). -/
def mP (x L : String) : List (JInstr 64) :=
  [ .mov "%rcx" (.reg x), .loadMem "%r15" "%rsp" 8, .imul "%rcx" (.reg "%r15"), .mov L (.reg "%rcx")
  , .mov "%r15" (.reg "%rdx"), .mov "%rdx" (.reg x), .loadMem "%r14" "%rsp" 8
  , .storeMem "%rsp" (-128) (.reg "%rsi"), .mulx "%rcx" "%rsi" (.reg "%rdx") (.reg "%r14")
  , .loadMem "%rsi" "%rsp" (-128), .mov "%rdx" (.reg "%r15"), .mov x (.reg "%rcx") ]

/-- Chain A: `%r9 := lo0 + [24]` (seed `CF = 0`), `%rcx := lo1 + hi0 + CF`, the carry bit, the
    top word `%rdi := hi1 + kA2`. -/
def mA : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r9" (.reg "%rbp"), .bt "%rcx" (.imm 0), .adcxMem "%r9" "%rsp" 24
  , .mov "%rcx" (.reg "%rax"), .adc "%rcx" (.reg "%r10"), .mov "%rax" (.imm 0)
  , .mov "%rdi" (.reg "%rax"), .adc "%rdi" (.reg "%rax"), .mov "%rax" (.reg "%r12")
  , .add "%rax" (.reg "%rdi"), .mov "%rdi" (.reg "%rax") ]

/-- Chain B: `%rbp := r0 + t0` (seed `CF = 0`), `%rax := r1 + t1 + CF`, the carry bit, the carry
    limb `%rdi := hT + kB2`. -/
def mB : List (JInstr 64) :=
  [ .mov "%rax" (.imm 0), .mov "%rbp" (.reg "%r11"), .bt "%rax" (.imm 0), .adcx "%rbp" (.reg "%r9")
  , .mov "%rax" (.reg "%r13"), .adc "%rax" (.reg "%rcx"), .mov "%rcx" (.imm 0)
  , .mov "%r10" (.reg "%rcx"), .adc "%r10" (.reg "%rcx"), .mov "%rcx" (.reg "%rdi")
  , .add "%rcx" (.reg "%r10"), .mov "%rdi" (.reg "%rcx") ]

/-- The stores, the carry store, the trip index step, the count step, the invariant touches
    and the back-edge compare. -/
def mT : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 104, .storeMemIdx "%r14" "%rsi" 8 (.reg "%rbp")
  , .loadMem "%r14" "%rsp" 104, .loadMem "%r15" "%rsp" 16, .storeMemIdx "%r14" "%r15" 8 (.reg "%rax")
  , .storeMem "%rsp" 24 (.reg "%rdi"), .loadMem "%r15" "%rsp" 32, .add "%r15" (.imm 1)
  , .storeMem "%rsp" 32 (.reg "%r15"), .sub "%r8" (.imm 1), .cmpMem "%r8" "%rsp" 40
  , .cmpMem "%r8" "%rsp" 8, .cmp "%r8" (.reg "%rbx"), .cmp "%r8" (.imm 0) ]

theorem amU2Body_eq : amU2Body = mI ++ mL ++ mP "%r10" "%rbp" ++ mP "%r12" "%rax" ++ mA ++ mB ++ mT :=
  rfl

theorem mI_run (sa : AState) (t : Nat)
    (h32 : read64 sa.mem (at' (sa.regs "%rsp") 32) = BitVec.ofNat 64 t) :
    (runBlockA sa mI).regs "%rsi" = BitVec.ofNat 64 (2 * t)
    ∧ (runBlockA sa mI).mem = write64 sa.mem (at' (sa.regs "%rsp") 16) (BitVec.ofNat 64 (2 * t + 1))
    ∧ (∀ r, r ≠ "%rsi" → r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r15" → (runBlockA sa mI).regs r = sa.regs r) := by
  simp only [mI, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_imul, eA_add,
    eA_loadMem, eA_storeMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · rw [h32, two_mul_ofNat]
  · rw [h32, two_mul_ofNat, BitVec.ofNat_add]
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]

theorem mL_run (sa : AState) (UP RP X : BitVec 64)
    (hu : read64 sa.mem (at' (sa.regs "%rsp") 96) = UP)
    (hr : read64 sa.mem (at' (sa.regs "%rsp") 104) = RP)
    (hx : read64 sa.mem (at' (sa.regs "%rsp") 16) = X) :
    (runBlockA sa mL).regs "%r10" = read64 sa.mem (ix UP (sa.regs "%rsi"))
    ∧ (runBlockA sa mL).regs "%r11" = read64 sa.mem (ix RP (sa.regs "%rsi"))
    ∧ (runBlockA sa mL).regs "%r12" = read64 sa.mem (ix UP X)
    ∧ (runBlockA sa mL).regs "%r13" = read64 sa.mem (ix RP X)
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r15" → r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r12" → r ≠ "%r13" →
        (runBlockA sa mL).regs r = sa.regs r)
    ∧ (runBlockA sa mL).mem = sa.mem := by
  simp only [mL, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_loadMemIdx, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · simp [hu]
  · simp [hr]
  · simp [hu, hx]
  · simp [hr, hx]
  · intro r h1 h2 h3 h4 h5 h6
    simp [h1, h2, h3, h4, h5, h6]

theorem mP0_run (sa : AState) (V : BitVec 64)
    (hv : read64 sa.mem (at' (sa.regs "%rsp") 8) = V) :
    (runBlockA sa (mP "%r10" "%rbp")).regs "%rbp" = sa.regs "%r10" * V
    ∧ (runBlockA sa (mP "%r10" "%rbp")).regs "%r10" = mulHiW (sa.regs "%r10") V
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r15" → r ≠ "%r14" → r ≠ "%rbp" → r ≠ "%r10" →
        (runBlockA sa (mP "%r10" "%rbp")).regs r = sa.regs r)
    ∧ (runBlockA sa (mP "%r10" "%rbp")).mem
        = write64 sa.mem (at' (sa.regs "%rsp") (-128)) (sa.regs "%rsi") := by
  simp only [mP, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_imul, eA_loadMem, eA_storeMem,
    eA_mulx, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp [hv]
  · simp only [hv, x86_MULX_lo_hi, wumul, mulHiW, high_bits]
  · intro r h1 h2 h3 h4 h5
    by_cases h6 : r = "%rsi"
    · subst h6; simp [rd_at_same]
    · by_cases h7 : r = "%rdx"
      · subst h7; simp
      · simp [h1, h2, h3, h4, h5, h6, h7]

theorem mP1_run (sa : AState) (V : BitVec 64)
    (hv : read64 sa.mem (at' (sa.regs "%rsp") 8) = V) :
    (runBlockA sa (mP "%r12" "%rax")).regs "%rax" = sa.regs "%r12" * V
    ∧ (runBlockA sa (mP "%r12" "%rax")).regs "%r12" = mulHiW (sa.regs "%r12") V
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r15" → r ≠ "%r14" → r ≠ "%rax" → r ≠ "%r12" →
        (runBlockA sa (mP "%r12" "%rax")).regs r = sa.regs r)
    ∧ (runBlockA sa (mP "%r12" "%rax")).mem
        = write64 sa.mem (at' (sa.regs "%rsp") (-128)) (sa.regs "%rsi") := by
  simp only [mP, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_imul, eA_loadMem, eA_storeMem,
    eA_mulx, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp [hv]
  · simp only [hv, x86_MULX_lo_hi, wumul, mulHiW, high_bits]
  · intro r h1 h2 h3 h4 h5
    by_cases h6 : r = "%rsi"
    · subst h6; simp [rd_at_same]
    · by_cases h7 : r = "%rdx"
      · subst h7; simp
      · simp [h1, h2, h3, h4, h5, h6, h7]

theorem x86_ADCX_eq (x y : BitVec 64) (c : Bool) :
    x86_ADCX x y c = (some (waddcarry x y c).1, (waddcarry x y c).2) := rfl

theorem adc_word (x y : BitVec 64) (c : Bool) : (x86_ADC x y c).word = (waddcarry x y c).2 := by
  rw [MpnAddSubUnrollFront.adc_adcx_word]; rfl

theorem adc_cf (x y : BitVec 64) (c : Bool) : (x86_ADC x y c).cf = some (waddcarry x y c).1 := by
  rw [MpnAddSubUnrollFront.adc_adcx_cf]; rfl

theorem mA_run (sa : AState) (C : BitVec 64)
    (h24 : read64 sa.mem (at' (sa.regs "%rsp") 24) = C) :
    (runBlockA sa mA).regs "%r9" = (waddcarry (sa.regs "%rbp") C false).2
    ∧ (runBlockA sa mA).regs "%rcx"
        = (waddcarry (sa.regs "%rax") (sa.regs "%r10") (waddcarry (sa.regs "%rbp") C false).1).2
    ∧ (runBlockA sa mA).regs "%rdi" = sa.regs "%r12"
        + cw (waddcarry (sa.regs "%rax") (sa.regs "%r10") (waddcarry (sa.regs "%rbp") C false).1).1
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r9" → r ≠ "%rax" → r ≠ "%rdi" → (runBlockA sa mA).regs r = sa.regs r)
    ∧ (runBlockA sa mA).mem = sa.mem := by
  simp only [mA, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcxMem,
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
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]

theorem mB_run (sa : AState) :
    (runBlockA sa mB).regs "%rbp" = (waddcarry (sa.regs "%r11") (sa.regs "%r9") false).2
    ∧ (runBlockA sa mB).regs "%rax"
        = (waddcarry (sa.regs "%r13") (sa.regs "%rcx") (waddcarry (sa.regs "%r11") (sa.regs "%r9") false).1).2
    ∧ (runBlockA sa mB).regs "%rdi" = sa.regs "%rdi"
        + cw (waddcarry (sa.regs "%r13") (sa.regs "%rcx") (waddcarry (sa.regs "%r11") (sa.regs "%r9") false).1).1
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%rbp" → r ≠ "%rax" → r ≠ "%rdi" → r ≠ "%r10" →
        (runBlockA sa mB).regs r = sa.regs r)
    ∧ (runBlockA sa mB).mem = sa.mem := by
  simp only [mB, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_adc, eA_add, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · simp only [cfOf, x86_ADCX_eq, adc_word]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero]
    simp only [cfOf, flA_adc_cf, upd_apply, String.reduceEq, ↓reduceIte, x86_ADCX_eq,
      adc_cf, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

/-- The tail: the two stores (the reloads of the `rp` pointer and of the spilled index read the
    frame words the first store leaves), the carry store, the trip index step, the count step and
    the zero flag of the decremented count. -/
theorem mT_run (sa : AState) (RP X T : BitVec 64)
    (h1 : read64 sa.mem (at' (sa.regs "%rsp") 104) = RP)
    (h2 : read64 (write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%rbp"))
      (at' (sa.regs "%rsp") 104) = RP)
    (h3 : read64 (write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%rbp"))
      (at' (sa.regs "%rsp") 16) = X)
    (h4 : read64 (write64 (write64 (write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%rbp"))
      (ix RP X) (sa.regs "%rax")) (at' (sa.regs "%rsp") 24) (sa.regs "%rdi"))
      (at' (sa.regs "%rsp") 32) = T) :
    (runBlockA sa mT).mem = write64 (write64 (write64 (write64 sa.mem (ix RP (sa.regs "%rsi"))
      (sa.regs "%rbp")) (ix RP X) (sa.regs "%rax")) (at' (sa.regs "%rsp") 24) (sa.regs "%rdi"))
      (at' (sa.regs "%rsp") 32) (T + 1)
    ∧ (runBlockA sa mT).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r15" → r ≠ "%r8" → (runBlockA sa mT).regs r = sa.regs r)
    ∧ (runBlockA sa mT).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0) := by
  have hsplit : mT = mT.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, mT, runBlockA_cons, runBlockA_nil, eA_add_imm, eA_sub_imm,
    eA_loadMem, eA_storeMemIdx, eA_storeMem, eA_cmp, eA_cmpMem, upd_apply, String.reduceEq,
    ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h1, h2, h3, h4]
  · simp
  · intro r q1 q2 q3
    simp [q1, q2, q3]
  · simp

/-! ## 3. Separation and the memory invariant -/

/-- The frame words of the function, by offset from the frame base. -/
def amOffs : List Int := [-128, -16, -8, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104]

/-- The `240` bytes of the frame: from `SP - 128` (the red-zone word of the `%rsi` save) to
    `SP + 112` (the entry stack pointer). -/
def InFrB (SP x : BitVec 64) : Prop := (x - at' SP (-128)).toNat < 240

/-- The bytes of the first `n` words of `rp`. -/
def InOutB (RP : BitVec 64) (n : Nat) (x : BitVec 64) : Prop :=
  ∃ j, j < n ∧ InRange8 (ix RP (BitVec.ofNat 64 j)) x

/-- **Word-level separation.** The `n` words of `rp` are pairwise disjoint and disjoint from
    the frame words and from the `n` words of `up`; the words of `up` are disjoint from the frame
    words. -/
structure AMSep (SP RP UP : BitVec 64) (n : Nat) : Prop where
  rr : ∀ i j, i < n → j < n → i ≠ j →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix RP (BitVec.ofNat 64 j))
  rs : ∀ i, i < n → ∀ o ∈ amOffs, Disjoint8 (ix RP (BitVec.ofNat 64 i)) (at' SP o)
  ru : ∀ i j, i < n → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix UP (BitVec.ofNat 64 j))
  us : ∀ j, j < n → ∀ o ∈ amOffs, Disjoint8 (ix UP (BitVec.ofNat 64 j)) (at' SP o)
  bound : n < 2 ^ 64
  fr : ∀ o ∈ amOffs, ∀ x, InRange8 (at' SP o) x → InFrB SP x

/-- **The memory invariant.** The pointer words, the multiplier `V` at `8`, the carry `C` at
    `24`, the trip index `T` at `32`, the words `saved`, the `n` words of `up` and the
    accumulator `R` in the `n` words of `rp`. -/
structure AMMem (SP RP UP V : BitVec 64) (n : Nat) (R U : Nat → BitVec 64) (C T : BitVec 64)
    (saved : List (Int × BitVec 64)) (m : AMem) : Prop where
  rp : read64 m (at' SP 104) = RP
  up : read64 m (at' SP 96) = UP
  v : read64 m (at' SP 8) = V
  cy : read64 m (at' SP 24) = C
  ti : read64 m (at' SP 32) = T
  saved : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2
  upw : ∀ j, j < n → read64 m (ix UP (BitVec.ofNat 64 j)) = U j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

/-- The saved words lie at the callee-saved offsets `48`–`88`. -/
def SavedOK (saved : List (Int × BitVec 64)) : Prop :=
  ∀ e ∈ saved, e.1 = 48 ∨ e.1 = 56 ∨ e.1 = 64 ∨ e.1 = 72 ∨ e.1 = 80 ∨ e.1 = 88

theorem savedOK_mem {saved : List (Int × BitVec 64)} (h : SavedOK saved) :
    ∀ e ∈ saved, e.1 ∈ amOffs := by
  intro e he
  rcases h e he with h | h | h | h | h | h <;> rw [h] <;> decide

/-- A store to word `k` of `rp` updates the accumulator at `k`. -/
theorem AMMem.out {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : AMMem SP RP UP V n R U C T saved m) {k : Nat} (hk : k < n) (w : BitVec 64) :
    AMMem SP RP UP V n (fun i => if i = k then w else R i) U C T saved
      (write64 m (ix RP (BitVec.ofNat 64 k)) w) := by
  have far : ∀ a ∈ amOffs, read64 (write64 m (ix RP (BitVec.ofNat 64 k)) w) (at' SP a)
      = read64 m (at' SP a) :=
    fun a ha => read64_write64_of_disjoint _ _ _ _ (hS.rs k hk a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 104 (by decide)]; exact h.rp
  · rw [far 96 (by decide)]; exact h.up
  · rw [far 8 (by decide)]; exact h.v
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

/-- A frame word distinct from the pointer, multiplier, carry, index and saved words. -/
theorem AMMem.scratch {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : AMMem SP RP UP V n R U C T saved m) (o : Int) (ho : o = 16 ∨ o = -128) (w : BitVec 64) :
    AMMem SP RP UP V n R U C T saved (write64 m (at' SP o) w) := by
  have hm : o ∈ amOffs := by rcases ho with rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rd_at _ _ _ o 104 (by rcases ho with rfl | rfl <;> decide)]
    rcases ho with rfl | rfl <;> simpa using h.rp
  · rw [rd_at _ _ _ o 96 (by rcases ho with rfl | rfl <;> decide)]
    rcases ho with rfl | rfl <;> simpa using h.up
  · rw [rd_at _ _ _ o 8 (by rcases ho with rfl | rfl <;> decide)]
    rcases ho with rfl | rfl <;> simpa using h.v
  · rw [rd_at _ _ _ o 24 (by rcases ho with rfl | rfl <;> decide)]
    rcases ho with rfl | rfl <;> simpa using h.cy
  · rw [rd_at _ _ _ o 32 (by rcases ho with rfl | rfl <;> decide)]
    rcases ho with rfl | rfl <;> simpa using h.ti
  · intro e he
    have := h.saved e he
    rcases hsv e he with q | q | q | q | q | q <;> rw [q] at this ⊢ <;>
      rcases ho with rfl | rfl <;> rw [rd_at _ _ _ _ _ (by decide)] <;> simpa using this
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj o hm).symm]
    exact h.upw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o hm).symm]
    exact h.rpw i hi

/-- A store to the carry word sets the carry. -/
theorem AMMem.setC {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : AMMem SP RP UP V n R U C T saved m) (w : BitVec 64) :
    AMMem SP RP UP V n R U w T saved (write64 m (at' SP 24) w) := by
  refine ⟨?_, ?_, ?_, rd_at_same _ _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [rd_at _ _ _ 24 104 (by decide)]; simpa using h.rp
  · rw [rd_at _ _ _ 24 96 (by decide)]; simpa using h.up
  · rw [rd_at _ _ _ 24 8 (by decide)]; simpa using h.v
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

/-- A store to the index word sets the index. -/
theorem AMMem.setT {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : AMMem SP RP UP V n R U C T saved m) (w : BitVec 64) :
    AMMem SP RP UP V n R U C w saved (write64 m (at' SP 32) w) := by
  refine ⟨?_, ?_, ?_, ?_, rd_at_same _ _ _ _, ?_, ?_, ?_⟩
  · rw [rd_at _ _ _ 32 104 (by decide)]; simpa using h.rp
  · rw [rd_at _ _ _ 32 96 (by decide)]; simpa using h.up
  · rw [rd_at _ _ _ 32 8 (by decide)]; simpa using h.v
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

theorem AMMem.congr {SP RP UP V : BitVec 64} {n : Nat} {R R' U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} {m : AMem} (h : AMMem SP RP UP V n R U C T saved m)
    (hR : ∀ i, i < n → R i = R' i) : AMMem SP RP UP V n R' U C T saved m :=
  ⟨h.rp, h.up, h.v, h.cy, h.ti, h.saved, h.upw, fun i hi => (h.rpw i hi).trans (hR i hi)⟩

/-- The memory `m'` agrees with `m` outside the frame bytes and the first `n` words of `rp`. -/
def Keeps (SP RP : BitVec 64) (n : Nat) (m m' : AMem) : Prop :=
  ∀ x, ¬ InFrB SP x → ¬ InOutB RP n x → m' x = m x

theorem Keeps.refl {SP RP : BitVec 64} {n : Nat} (m : AMem) : Keeps SP RP n m m :=
  fun _ _ _ => rfl

theorem Keeps.trans {SP RP : BitVec 64} {n : Nat} {m m' m'' : AMem} (h : Keeps SP RP n m m')
    (h' : Keeps SP RP n m' m'') : Keeps SP RP n m m'' :=
  fun x a b => (h' x a b).trans (h x a b)

theorem Keeps.slot {SP RP UP : BitVec 64} {n : Nat} (hS : AMSep SP RP UP n)
    {m m' : AMem} (o : Int) (ho : o ∈ amOffs) (v : BitVec 64) (h : Keeps SP RP n m m') :
    Keeps SP RP n m (write64 m' (at' SP o) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => a (hS.fr o ho x hr))]; exact h x a b

theorem Keeps.out {SP RP : BitVec 64} {n : Nat} {m m' : AMem} (p : Nat) (hp : p < n)
    (v : BitVec 64) (h : Keeps SP RP n m m') :
    Keeps SP RP n m (write64 m' (ix RP (BitVec.ofNat 64 p)) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => b ⟨p, hp, hr⟩)]; exact h x a b

/-! ## 4. One trip -/

/-- The registers a trip writes. -/
def amTripRegs : List String :=
  ["%rsi", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15", "%rcx", "%rbp", "%rax", "%rdi",
    "%r8"]

/-- The accumulator after a trip: the two limbs written at `2t` and `2t + 1`. -/
def upd2 (R : Nat → BitVec 64) (t : Nat) (s0 s1 : BitVec 64) : Nat → BitVec 64 :=
  fun i => if i = 2 * t + 1 then s1 else if i = 2 * t then s0 else R i

/-- **One trip is `amTrip` on the two limbs.** From a state at the head of trip `t` with
    `2t + 2 ≤ n`, the accumulator `R` in the words of `rp`, the carry limb `C` in the frame word
    `24` and the trip index `t` in the frame word `32`, `runBlockA` of the trip writes the two
    limbs of `amTrip` at `2t` and `2t + 1`, its carry limb at `24` and `t + 1` at `32`, steps
    the count, writes no register outside `amTripRegs`, and sets the zero flag exactly when the
    decremented count is zero. -/
theorem am_trip {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP n) (hsv : SavedOK saved) (t : Nat)
    (ht : 2 * t + 2 ≤ n) (sa : AState) (hrsp : sa.regs "%rsp" = SP)
    (hM : AMMem SP RP UP V n R U C (BitVec.ofNat 64 t) saved sa.mem) :
    AMMem SP RP UP V n
        (upd2 R t (amTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).1
          (amTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).2.1) U
        (amTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C).2.2
        (BitVec.ofNat 64 (t + 1)) saved (runBlockA sa amU2Body).mem
    ∧ (runBlockA sa amU2Body).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ∉ amTripRegs → (runBlockA sa amU2Body).regs r = sa.regs r)
    ∧ (runBlockA sa amU2Body).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa amU2Body).mem := by
  have h0 : 2 * t < n := by omega
  have h1 : 2 * t + 1 < n := by omega
  rw [amU2Body_eq]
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
  obtain ⟨l10, l11, l12, l13, fL, mL'⟩ := mL_run s1 UP RP (BitVec.ofNat 64 (2 * t + 1))
    (by rw [e1sp]; exact M1.up) (by rw [e1sp]; exact M1.rp) (by rw [e1sp]; exact h16a)
  generalize hs2 : runBlockA s1 mL = s2 at l10 l11 l12 l13 fL mL'
  rw [i6, M1.upw _ h0] at l10
  rw [i6, M1.rpw _ h0] at l11
  rw [M1.upw _ h1] at l12
  rw [M1.rpw _ h1] at l13
  have e2sp : s2.regs "%rsp" = SP :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans e1sp
  have e2si : s2.regs "%rsi" = BitVec.ofNat 64 (2 * t) :=
    (fL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans i6
  rw [← mL'] at M1 h16a
  -- products
  obtain ⟨p0lo, p0hi, fP0, mP0'⟩ := mP0_run s2 V (by rw [e2sp]; exact M1.v)
  generalize hs3 : runBlockA s2 (mP "%r10" "%rbp") = s3 at p0lo p0hi fP0 mP0'
  rw [l10] at p0lo p0hi
  rw [e2sp] at mP0'
  have M2 := M1.scratch hS hsv (-128) (.inr rfl) (s2.regs "%rsi")
  rw [← mP0'] at M2
  have h16b : read64 s3.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [mP0', rd_at _ _ _ (-128) 16 (by decide)]; simpa using h16a
  have e3sp : s3.regs "%rsp" = SP :=
    (fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e2sp
  obtain ⟨p1lo, p1hi, fP1, mP1'⟩ := mP1_run s3 V (by rw [e3sp]; exact M2.v)
  generalize hs4 : runBlockA s3 (mP "%r12" "%rax") = s4 at p1lo p1hi fP1 mP1'
  rw [fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide), l12] at p1lo p1hi
  rw [e3sp] at mP1'
  have M3 := M2.scratch hS hsv (-128) (.inr rfl) (s3.regs "%rsi")
  rw [← mP1'] at M3
  have h16c : read64 s4.mem (at' SP 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [mP1', rd_at _ _ _ (-128) 16 (by decide)]; simpa using h16b
  have e4sp : s4.regs "%rsp" = SP :=
    (fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans e3sp
  -- chain A
  obtain ⟨a9, aCx, aDi, fA, mA'⟩ := mA_run s4 C (by rw [e4sp]; exact M3.cy)
  generalize hs5 : runBlockA s4 mA = s5 at a9 aCx aDi fA mA'
  have e4bp : s4.regs "%rbp" = U (2 * t) * V :=
    (fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans p0lo
  have e4r10 : s4.regs "%r10" = mulHiW (U (2 * t)) V :=
    (fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans p0hi
  rw [e4bp] at a9 aCx aDi
  rw [p1lo, e4r10] at aCx aDi
  rw [p1hi] at aDi
  -- chain B
  obtain ⟨bBp, bAx, bDi, fB, mB'⟩ := mB_run s5
  generalize hs6 : runBlockA s5 mB = s6 at bBp bAx bDi fB mB'
  have e5r11 : s5.regs "%r11" = R (2 * t) := by
    rw [fA _ (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide), l11]
  have e5r13 : s5.regs "%r13" = R (2 * t + 1) := by
    rw [fA _ (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide), l13]
  rw [e5r11, a9] at bBp bAx bDi
  rw [e5r13, aCx] at bAx bDi
  rw [aDi] at bDi
  -- registers into the tail
  have f6 : ∀ r, r ∉ amTripRegs → s6.regs r = sa.regs r := by
    intro r hr
    simp only [amTripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, -⟩ := hr
    rw [fB r q9 q10 q11 q12 q3, fA r q9 q2 q11 q12, fP1 r q9 q8 q7 q11 q5,
      fP0 r q9 q8 q7 q10 q3, fL r q7 q8 q3 q4 q5 q6, fI r q1 q2 q3 q8]
  have e6sp : s6.regs "%rsp" = SP := (f6 _ (by decide)).trans hrsp
  have e6si : s6.regs "%rsi" = BitVec.ofNat 64 (2 * t) := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide), e2si]
  have e6r8 : s6.regs "%r8" = sa.regs "%r8" := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide),
      fP1 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP0 _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fI _ (by decide) (by decide) (by decide) (by decide)]
  have m6 : s6.mem = s4.mem := by rw [mB', mA']
  rw [← m6] at M3 h16c
  -- the trip values
  have hq : amTrip (U (2 * t)) (U (2 * t + 1)) (R (2 * t)) (R (2 * t + 1)) V C
      = (s6.regs "%rbp", s6.regs "%rax", s6.regs "%rdi") := by
    rw [bBp, bAx, bDi]; rfl
  rw [hq]
  -- tail
  have d0 := hS.rs (2 * t) h0
  have d1 := hS.rs (2 * t + 1) h1
  have T1 : read64 (write64 s6.mem (ix RP (s6.regs "%rsi")) (s6.regs "%rbp"))
      (at' (s6.regs "%rsp") 104) = RP := by
    rw [e6sp, e6si, read64_write64_of_disjoint _ _ _ _ (d0 104 (by decide))]; exact M3.rp
  have T2 : read64 (write64 s6.mem (ix RP (s6.regs "%rsi")) (s6.regs "%rbp"))
      (at' (s6.regs "%rsp") 16) = BitVec.ofNat 64 (2 * t + 1) := by
    rw [e6sp, e6si, read64_write64_of_disjoint _ _ _ _ (d0 16 (by decide))]; exact h16c
  have T3 : read64 (write64 (write64 (write64 s6.mem (ix RP (s6.regs "%rsi")) (s6.regs "%rbp"))
      (ix RP (BitVec.ofNat 64 (2 * t + 1))) (s6.regs "%rax")) (at' (s6.regs "%rsp") 24)
        (s6.regs "%rdi")) (at' (s6.regs "%rsp") 32) = BitVec.ofNat 64 t := by
    rw [e6sp, rd_at _ _ _ 24 32 (by decide)]
    simp only [show ¬ (24 : Int) = 32 from by decide, ite_false]
    rw [read64_write64_of_disjoint _ _ _ _ (d1 32 (by decide)), e6si,
      read64_write64_of_disjoint _ _ _ _ (d0 32 (by decide))]
    exact M3.ti
  obtain ⟨tm, t8, fT, tz⟩ := mT_run s6 RP (BitVec.ofNat 64 (2 * t + 1)) (BitVec.ofNat 64 t)
    (by rw [e6sp]; exact M3.rp) T1 T2 T3
  generalize hs7 : runBlockA s6 mT = s7 at tm t8 fT tz
  rw [e6si, e6sp] at tm
  have K6 : Keeps SP RP n sa.mem s6.mem := by
    rw [m6, mP1', mP0', mL', iM]
    exact Keeps.slot hS (-128) (by decide) _ (Keeps.slot hS (-128) (by decide) _
      (Keeps.slot hS 16 (by decide) _ (Keeps.refl _)))
  have e1 : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by simp [BitVec.ofNat_add]
  refine ⟨?_, by rw [t8, e6r8], ?_, by rw [tz, e6r8], ?_⟩
  · rw [tm, e1]
    have N := (((M3.out hS hsv h0 (s6.regs "%rbp")).out hS hsv h1 (s6.regs "%rax")).setC hS hsv
      (s6.regs "%rdi")).setT hS hsv (BitVec.ofNat 64 t + 1)
    rw [e1] at N
    refine N.congr ?_
    intro i hi
    simp only [upd2]
  · intro r hr
    have hr' := hr
    simp only [amTripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨-, -, -, -, -, -, q7, q8, -, -, -, -, q13⟩ := hr'
    rw [fT r q7 q8 q13]
    exact f6 r hr
  · rw [tm]
    exact Keeps.slot hS 32 (by decide) _ (Keeps.slot hS 24 (by decide) _
      (Keeps.out _ h1 _ (Keeps.out _ h0 _ K6)))

/-! ## 5. The word model of the loop -/

/-- One trip of the model on `(accumulator, carry limb)`. -/
def amStep (U : Nat → BitVec 64) (V : BitVec 64) (st : (Nat → BitVec 64) × BitVec 64) (t : Nat) :
    (Nat → BitVec 64) × BitVec 64 :=
  (upd2 st.1 t (amTrip (U (2 * t)) (U (2 * t + 1)) (st.1 (2 * t)) (st.1 (2 * t + 1)) V st.2).1
      (amTrip (U (2 * t)) (U (2 * t + 1)) (st.1 (2 * t)) (st.1 (2 * t + 1)) V st.2).2.1,
    (amTrip (U (2 * t)) (U (2 * t + 1)) (st.1 (2 * t)) (st.1 (2 * t + 1)) V st.2).2.2)

/-- `k` trips of the model. -/
def amFold (U : Nat → BitVec 64) (V : BitVec 64) (k : Nat) (st : (Nat → BitVec 64) × BitVec 64) :
    (Nat → BitVec 64) × BitVec 64 :=
  (List.range k).foldl (amStep U V) st

theorem amFold_succ (U : Nat → BitVec 64) (V : BitVec 64) (k : Nat)
    (st : (Nat → BitVec 64) × BitVec 64) :
    amFold U V (k + 1) st = amStep U V (amFold U V k st) k := by
  simp [amFold, List.range_succ, List.foldl_append]

theorem bignumVal_range_succ (f : Nat → BitVec 64) (n : Nat) :
    bignumVal ((List.range (n + 1)).map f) = bignumVal ((List.range n).map f)
      + (f n).toNat * (2 ^ 64) ^ n := by
  rw [List.range_succ, List.map_append, List.map_singleton, bignumVal_snoc, List.length_map,
    List.length_range]

theorem bignumVal_congr (f g : Nat → BitVec 64) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    bignumVal ((List.range n).map f) = bignumVal ((List.range n).map g) := by
  congr 1
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

/-- **The value of the model.** After `k` trips from `(R0, C0)`, the words `≥ 2k` are those
    of `R0`, and `value(R[0..2k)) + C · B^(2k) = value(R0[0..2k)) + value(U[0..2k)) · V + C0`. -/
theorem amFold_val (U R0 : Nat → BitVec 64) (V C0 : BitVec 64) :
    ∀ k, (∀ i, 2 * k ≤ i → (amFold U V k (R0, C0)).1 i = R0 i)
      ∧ bignumVal ((List.range (2 * k)).map (amFold U V k (R0, C0)).1)
          + (amFold U V k (R0, C0)).2.toNat * (2 ^ 64) ^ (2 * k)
        = bignumVal ((List.range (2 * k)).map R0)
          + bignumVal ((List.range (2 * k)).map U) * V.toNat + C0.toNat := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ => rfl, by simp [amFold, bignumVal]⟩
  | succ k ih =>
      obtain ⟨hf, hv⟩ := ih
      rw [amFold_succ]
      generalize amFold U V k (R0, C0) = st at hf hv
      have e0 := hf (2 * k) le_rfl
      have e1 := hf (2 * k + 1) (by omega)
      have hq := amTrip_val (U (2 * k)) (U (2 * k + 1)) (st.1 (2 * k)) (st.1 (2 * k + 1)) V st.2
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [amStep, upd2, show ¬ (i = 2 * k + 1) from by omega,
          show ¬ (i = 2 * k) from by omega, ite_false]
        exact hf i (by omega)
      · have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        simp only [amStep]
        rw [h2, bignumVal_range_succ, bignumVal_range_succ, bignumVal_range_succ,
          bignumVal_range_succ, bignumVal_range_succ, bignumVal_range_succ]
        rw [bignumVal_congr (upd2 st.1 k _ _) st.1 (2 * k) (fun i hi => by
          simp only [upd2, show ¬ (i = 2 * k + 1) from by omega,
            show ¬ (i = 2 * k) from by omega, ite_false])]
        simp only [upd2, show ¬ (2 * k = 2 * k + 1) from by omega,
          show ¬ (2 * k + 1 = 2 * k) from by omega, ite_false, ite_true, eq_self_iff_true]
        rw [e0, e1] at hq ⊢
        generalize (amTrip (U (2 * k)) (U (2 * k + 1)) (R0 (2 * k)) (R0 (2 * k + 1)) V st.2) = q at hq ⊢
        have hp1 : ((2 : Nat) ^ 64) ^ (2 * k + 1) = ((2 : Nat) ^ 64) ^ (2 * k) * 2 ^ 64 := pow_succ _ _
        have hp2 : ((2 : Nat) ^ 64) ^ (2 * k + 1 + 1)
            = ((2 : Nat) ^ 64) ^ (2 * k) * 2 ^ 64 * 2 ^ 64 := by rw [pow_succ, hp1]
        rw [hp2, hp1]
        generalize ((2 : Nat) ^ 64) ^ (2 * k) = P at hv ⊢
        generalize (2 : Nat) ^ 64 = B at hq hv ⊢
        rw [sq] at hq
        linear_combination hv + P * hq

/-! ## 6. The loop -/

theorem amU2Dec_body : amU2Dec = (amU2Pre.map RInstr.op ++ [RInstr.jcc 4 105])
      ++ amU2Body.map RInstr.op ++ ([RInstr.jcc 5 23] ++ amU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amU2Dec, List.append_assoc]

theorem amU2Dec_pre : amU2Dec = ([] : List RInstr) ++ amU2Pre.map RInstr.op
      ++ ([RInstr.jcc 4 105] ++ amU2Body.map RInstr.op ++ [RInstr.jcc 5 23]
        ++ amU2Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amU2Dec, List.append_assoc, List.nil_append]

theorem amU2Dec_post : amU2Dec = (amU2Pre.map RInstr.op ++ [RInstr.jcc 4 105]
      ++ amU2Body.map RInstr.op ++ [RInstr.jcc 5 23]) ++ amU2Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [amU2Dec, List.append_assoc]

theorem reach_body (s : AState) : Reaches aMachine amU2Dec 23 s 104 (runBlockA s amU2Body) := by
  have h := reaches_ops aMachine (amU2Pre.map RInstr.op ++ [RInstr.jcc 4 105]) amU2Body
    ([RInstr.jcc 5 23] ++ amU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← amU2Dec_body] at h
  exact h

theorem reach_pre (s : AState) : Reaches aMachine amU2Dec 0 s 22 (runBlockA s amU2Pre) := by
  have h := reaches_ops aMachine [] amU2Pre
    ([RInstr.jcc 4 105] ++ amU2Body.map RInstr.op ++ [RInstr.jcc 5 23]
      ++ amU2Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← amU2Dec_pre] at h
  exact h

theorem reach_post (s : AState) : Reaches aMachine amU2Dec 105 s 113 (runBlockA s amU2Post) := by
  have h := reaches_ops aMachine (amU2Pre.map RInstr.op ++ [RInstr.jcc 4 105]
      ++ amU2Body.map RInstr.op ++ [RInstr.jcc 5 23]) amU2Post [RInstr.ret] s
  rw [aMachine_runBlock, ← amU2Dec_post] at h
  exact h

theorem amU2Dec_22 : amU2Dec[22]? = some (.jcc 4 105) := rfl
theorem amU2Dec_104 : amU2Dec[104]? = some (.jcc 5 23) := rfl
theorem amU2Dec_113 : amU2Dec[113]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips.** From index `23` with the count `k > 0`, the
    carry `0` and the trip index `0` in the frame, the machine reaches index `105` with
    `amFold` of the entry accumulator in the words of `rp` and its carry limb at `24`. -/
theorem am_loop {SP RP UP V : BitVec 64} {k : Nat} {R0 U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep SP RP UP (2 * k)) (hsv : SavedOK saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP)
    (hr8 : s0.regs "%r8" = BitVec.ofNat 64 k)
    (hM : AMMem SP RP UP V (2 * k) R0 U 0#64 (BitVec.ofNat 64 0) saved s0.mem) :
    ∃ s', Reaches aMachine amU2Dec 23 s0 105 s'
      ∧ (∀ r, r ∉ amTripRegs → s'.regs r = s0.regs r)
      ∧ AMMem SP RP UP V (2 * k) (amFold U V k (R0, 0#64)).1 U (amFold U V k (R0, 0#64)).2
          (BitVec.ofNat 64 k) saved s'.mem
      ∧ Keeps SP RP (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ amTripRegs → s.regs r = s0.regs r) ∧ s.regs "%r8" = BitVec.ofNat 64 (k - t)
      ∧ AMMem SP RP UP V (2 * k) (amFold U V t (R0, 0#64)).1 U (amFold U V t (R0, 0#64)).2
          (BitVec.ofNat 64 t) saved s.mem
      ∧ Keeps SP RP (2 * k) s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine amU2Dec 23 s 104 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, h8, hm, hkp⟩
    obtain ⟨M', e8, f', z', kp'⟩ := am_trip hS hsv t (by omega) s
      ((hf _ (by simp [amTripRegs])).trans hrsp) hm
    have h8' : s.regs "%r8" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [h8]; congr 1; omega
    refine ⟨runBlockA s amU2Body, reach_body s, ?_, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s amU2Body).view.flagB (·.zf) = _
      rw [z', h8', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [e8, h8', cnt_dec]; congr 1
    · rw [amFold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, by simpa using hr8, by simpa [amFold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, hm, hkp⟩ :=
    reaches_doWhile aMachine amU2Dec 23 104 amU2Dec_104 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hm, hkp⟩

/-! ## 7. Prologue and epilogue -/

/-- The callee-saved words the prologue stores. -/
def amSavedOf (s0 : AState) : List (Int × BitVec 64) :=
  [(88, s0.regs "%rbx"), (80, s0.regs "%rbp"), (72, s0.regs "%r12"), (64, s0.regs "%r13"),
    (56, s0.regs "%r14"), (48, s0.regs "%r15")]

theorem amSavedOf_ok (s0 : AState) : SavedOK (amSavedOf s0) := by
  intro e he
  simp only [amSavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The array part of the invariant at the entry. -/
structure ArrOK (RP UP : BitVec 64) (n : Nat) (R U : Nat → BitVec 64) (m : AMem) : Prop where
  upw : ∀ j, j < n → read64 m (ix UP (BitVec.ofNat 64 j)) = U j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

theorem ArrOK.slot {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {m : AMem}
    (hS : AMSep SP RP UP n) (o : Int) (ho : o ∈ amOffs) (v : BitVec 64)
    (h : ArrOK RP UP n R U m) : ArrOK RP UP n R U (write64 m (at' SP o) v) where
  upw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj o ho).symm]; exact h.upw j hj
  rpw i hi := by rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o ho).symm]; exact h.rpw i hi

/-- **The prologue.** From the entry state, the frame base is `%rsp - 112`, `%r8` holds the
    block count `k`, the invariant holds with the multiplier `%rcx`, the carry `0`, the trip
    index `0`, the entry words of `up` and `rp` and the callee-saved registers saved, and the
    zero flag says whether `k = 0`. -/
theorem pre_run (s0 : AState) (n k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AMSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") n) :
    (runBlockA s0 amU2Pre).regs "%rsp" = at' (s0.regs "%rsp") (-112)
    ∧ (runBlockA s0 amU2Pre).regs "%r8" = BitVec.ofNat 64 k
    ∧ AMMem (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rcx") n
        (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 0) (amSavedOf s0) (runBlockA s0 amU2Pre).mem
    ∧ (runBlockA s0 amU2Pre).view.flagB (·.zf) = decide (BitVec.ofNat 64 k = 0)
    ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") n s0.mem (runBlockA s0 amU2Pre).mem := by
  have arr0 : ArrOK (s0.regs "%rdi") (s0.regs "%rsi") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) s0.mem :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hA : ArrOK (s0.regs "%rdi") (s0.regs "%rsi") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) (runBlockA s0 amU2Pre).mem ∧
      Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") n s0.mem (runBlockA s0 amU2Pre).mem := by
    simp only [amU2Pre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_lea_self,
      eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
    generalize at' (s0.regs "%rsp") (-112) = SP at hS ⊢
    constructor
    · iterate 14 refine ArrOK.slot hS _ (by decide) _ ?_
      exact arr0
    · iterate 14 refine Keeps.slot hS _ (by decide) _ ?_
      exact Keeps.refl _
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj => hA.1.upw j hj,
    fun i hi => hA.1.rpw i hi⟩, ?_, hA.2⟩
  all_goals
    have hsplit : amU2Pre = amU2Pre.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
    rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil]
  all_goals try rw [cmp0_zf]
  all_goals
    simp only [List.dropLast, amU2Pre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm,
      eA_lea_self, eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply,
      String.reduceEq, ↓reduceIte]
  all_goals generalize at' (s0.regs "%rsp") (-112) = SP at hS ⊢
  all_goals first
    | (simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte, hrdx]; done)
    | (intro e he
       simp only [amSavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte])

/-- **The epilogue.** The carry limb is loaded from the frame word `24` into `%rax`, the
    callee-saved registers are reloaded and the frame is released; the memory is unchanged. -/
theorem post_run (s0 s : AState) (SP : BitVec 64) (hrsp : s.regs "%rsp" = SP)
    (hsv : ∀ e ∈ amSavedOf s0, read64 s.mem (at' SP e.1) = e.2) :
    (runBlockA s amU2Post).regs "%rsp" = at' SP 112
    ∧ (∀ R ∈ calleeSavedL, (runBlockA s amU2Post).regs R = s0.regs R)
    ∧ (runBlockA s amU2Post).regs "%rax" = read64 s.mem (at' SP 24)
    ∧ (runBlockA s amU2Post).mem = s.mem := by
  simp only [amU2Post, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_lea_self, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨by rw [hrsp], ?_, by rw [hrsp], trivial⟩
  intro R hR
  simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
  have h := fun o v (h : (o, v) ∈ amSavedOf s0) => hsv (o, v) h
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [String.reduceEq, ↓reduceIte] <;>
    rw [hrsp] <;> exact h _ _ (by simp [amSavedOf])

theorem at'_at' (E : BitVec 64) : at' (at' E (-112)) 112 = E := by
  simp only [at']
  rw [BitVec.add_assoc, ← BitVec.ofInt_add]
  simp

/-! ## 8. The run of the program -/

/-- **`mpn_addmul_1_u2_loop_owned` halts with the model fold in `rp` and its carry limb in
    `%rax`.** From an entry state with `rp`, `up`, the block count `k` and `v` in `%rdi`,
    `%rsi`, `%rdx`, `%rcx` and the `2k` words separated (`AMSep`, frame base `%rsp - 112`), the
    machine runs the decoded program to its `ret` with the `2k` words of `rp` holding `amFold`
    of the entry words from carry `0`, `%rax` its carry limb, `%rsp` and the callee-saved
    registers as at the entry, and the memory outside the frame bytes and the `2k` words of
    `rp` as at the entry. -/
theorem am_halts (s0 : AState) (k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AMSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (2 * k)) :
    ∃ s', Halts aMachine amU2Dec 0 s0 s'
      ∧ (∀ i, i < 2 * k → wordsOf s'.mem (s0.regs "%rdi") i
          = (amFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 i)
      ∧ s'.regs "%rax" = (amFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p8, pM, pz, pk⟩ := pre_run s0 (2 * k) k hrdx hS
  generalize hs1 : runBlockA s0 amU2Pre = s1 at p1 p8 pM pz pk
  have hr1 : Reaches aMachine amU2Dec 0 s0 22 s1 := hs1 ▸ reach_pre s0
  obtain ⟨s2, hr2, e2, M2, K2⟩ : ∃ s2, Reaches aMachine amU2Dec 0 s0 105 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-112)
      ∧ AMMem (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rcx")
          (2 * k) (amFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 (wordsOf s0.mem (s0.regs "%rsi"))
          (amFold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2 (BitVec.ofNat 64 k) (amSavedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [amFold] using pM, pk⟩
      rw [step_je aMachine amU2Dec 22 105 s1 amU2Dec_22]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine amU2Dec 22 s1 = some (.go 23 s1) := by
        rw [step_je aMachine amU2Dec 22 105 s1 amU2Dec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, M2, K2⟩ := am_loop hS (amSavedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 p8 pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-112) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := post_run s0 s2 _ e2 M2.saved
  refine ⟨runBlockA s2 amU2Post, halts_of_reaches (hr2.trans (reach_post s2)) amU2Dec_113, ?_,
    by rw [q3]; exact M2.cy, by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
