/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1Shipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue

@[expose] public section

set_option autoImplicit false

/-!
# `mpn_addmul_1_u1_loop_owned` accumulates the product and returns the carry limb

The decoded program `MpnAddmulU1Shipped.amU1Dec` is run on the address machine `aMachine`.
One trip (`amU1Body`) is one limb: the low word of `up[t] · v` by `imul`, the high word by
`mulx` (with `%rdx` saved in `%r15` and `%rcx` in the red zone at `-128`), chain A adds the
carry limb `%rax` to the low word (seed `CF = 0`, `adcx`) and its carry bit to the high word,
chain B adds that word to `rp[t]` and its carry bit to the carry limb (`am1_trip`). The
multiplier stays in `%rdi`, the carry limb in `%rax`. The loop is the fold `am1Fold`
(`am1_loop`); with the prologue and the epilogue the machine halts at the `ret`
(`am1_halts`), for every limb count.

## Main results

* `am1Trip_val`: `s + c' · B = r + u · v + c` for one trip (`B = 2^64`).
* `am1_trip`: one trip of the decoded loop is `am1Trip` on the limb.
* `am1Fold_val`: `value(rp'[0..n)) + c · B^n = value(rp[0..n)) + value(up[0..n)) · v + c₀`.
* `am1_halts`: from every entry state with the words separated, the machine halts at the
  `ret` with the fold `am1Fold` of the entry words in `rp` and its carry limb in `%rax`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1Shipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx eA_adc flA_adc_cf adc_zero)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
  (waddcarry_val mul_val mulHiW_le cw_le add_cw_toNat x86_ADCX_eq adc_word adc_cf
   bignumVal_range_succ bignumVal_congr)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_add eA_add_imm eA_sub_imm eA_imul eA_mulx
   eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf rd_at_same)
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

/-- The one-limb trip on words: the limb and the carry limb, from `(u, r, v, cy)`. -/
def am1Trip (u r v cy : BitVec 64) : BitVec 64 × BitVec 64 :=
  let a1 := waddcarry (u * v) cy false
  let b1 := waddcarry r a1.2 false
  (b1.2, mulHiW u v + cw a1.1 + cw b1.1)

/-- **The one-limb addmul trip computes `r + u · v + cy`.** -/
theorem am1Trip_val (u r v cy : BitVec 64) :
    (am1Trip u r v cy).1.toNat + (am1Trip u r v cy).2.toNat * 2 ^ 64
      = r.toNat + u.toNat * v.toNat + cy.toNat := by
  simp only [am1Trip]
  have m := mul_val u v
  have hle := mulHiW_le u v
  have a1 := waddcarry_val (u * v) cy false
  have b1 := waddcarry_val r (waddcarry (u * v) cy false).2 false
  have hT := add_cw_toNat (mulHiW u v) (waddcarry (u * v) cy false).1
    (by have := cw_le (waddcarry (u * v) cy false).1; omega)
  generalize (waddcarry (u * v) cy false) = A1 at *
  generalize (waddcarry r A1.2 false) = B1 at *
  have c0 : (cw false).toNat = 0 := rfl
  rw [c0] at a1 b1
  have hu := u.isLt
  have hv := v.isLt
  have hr := r.isLt
  have hcy := cy.isLt
  have hs := B1.2.isLt
  have kb := cw_le B1.1
  have hb0 : u.toNat * v.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  generalize u.toNat * v.toNat = Q at *
  have htop : (mulHiW u v + cw A1.1).toNat + (cw B1.1).toNat < 2 ^ 64 := by
    rw [hT]; omega
  rw [add_cw_toNat _ _ htop, hT]
  linarith

/-! ## 2. The segments of the trip -/

/-- The index: `%rsi = 1 · %rbp`. -/
def mI1 : List (JInstr 64) :=
  [ .mov "%rsi" (.imm 1), .mov "%r9" (.reg "%rbp"), .imul "%r9" (.reg "%rsi")
  , .mov "%rsi" (.reg "%r9") ]

/-- The two loads `%r9 = up[t]`, `%r10 = rp[t]`. -/
def mL1 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 64, .loadMemIdx "%r9" "%r14" "%rsi" 8
  , .loadMem "%r14" "%rsp" 72, .loadMemIdx "%r10" "%r14" "%rsi" 8 ]

/-- The product of `%r9` with the multiplier `%rdi`: the low word into `%r12` by `imul`, the
    high word into `%r9` by `mulx` (`%rdx` saved in `%r15`, `%rcx` saved at `-128`). -/
def mP1 : List (JInstr 64) :=
  [ .mov "%r11" (.reg "%r9"), .imul "%r11" (.reg "%rdi"), .mov "%r12" (.reg "%r11")
  , .mov "%r15" (.reg "%rdx"), .mov "%rdx" (.reg "%r9"), .storeMem "%rsp" (-128) (.reg "%rcx")
  , .mulx "%r11" "%rcx" (.reg "%rdx") (.reg "%rdi"), .loadMem "%rcx" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15"), .mov "%r9" (.reg "%r11") ]

/-- Chain A: `%r13 := lo + %rax` (seed `CF = 0`), the carry bit into `%r9 := hi + kA`. -/
def mA1 : List (JInstr 64) :=
  [ .mov "%r11" (.imm 0), .mov "%r13" (.reg "%r12"), .bt "%r11" (.imm 0), .adcx "%r13" (.reg "%rax")
  , .mov "%r11" (.imm 0), .mov "%r12" (.reg "%r11"), .adc "%r12" (.reg "%r11")
  , .mov "%rcx" (.reg "%r9"), .add "%rcx" (.reg "%r12"), .mov "%r9" (.reg "%rcx") ]

/-- Chain B: `%r11 := r + %r13` (seed `CF = 0`), the carry bit into `%r9 := %r9 + kB`. -/
def mB1 : List (JInstr 64) :=
  [ .mov "%rcx" (.imm 0), .mov "%r11" (.reg "%r10"), .bt "%rcx" (.imm 0), .adcx "%r11" (.reg "%r13")
  , .mov "%rcx" (.imm 0), .mov "%r10" (.reg "%rcx"), .adc "%r10" (.reg "%rcx")
  , .mov "%rcx" (.reg "%r9"), .add "%rcx" (.reg "%r10"), .mov "%r9" (.reg "%rcx") ]

/-- The store, the carry limb, the index and count steps, the invariant touches and the
    back-edge compare. -/
def mT1 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 72, .storeMemIdx "%r14" "%rsi" 8 (.reg "%r11")
  , .mov "%rax" (.reg "%r9"), .add "%rbp" (.imm 1), .sub "%r8" (.imm 1)
  , .cmpMem "%r8" "%rsp" 8, .cmp "%r8" (.reg "%rdi"), .cmp "%r8" (.reg "%rbx")
  , .cmp "%r8" (.imm 0) ]

theorem amU1Body_eq : amU1Body = mI1 ++ mL1 ++ mP1 ++ mA1 ++ mB1 ++ mT1 := rfl

theorem amU1Post_eq : amU1Post = MpnAddU2Shipped.addU2Post := rfl

theorem mI1_run (sa : AState) (t : Nat) (hbp : sa.regs "%rbp" = BitVec.ofNat 64 t) :
    (runBlockA sa mI1).regs "%rsi" = BitVec.ofNat 64 t
    ∧ (∀ r, r ≠ "%rsi" → r ≠ "%r9" → (runBlockA sa mI1).regs r = sa.regs r)
    ∧ (runBlockA sa mI1).mem = sa.mem := by
  simp only [mI1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_imul, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, trivial⟩
  · rw [hbp]
    exact BitVec.mul_one _
  · intro r h1 h2
    simp [h1, h2]

theorem mL1_run (sa : AState) (UP RP : BitVec 64)
    (hu : read64 sa.mem (at' (sa.regs "%rsp") 64) = UP)
    (hr : read64 sa.mem (at' (sa.regs "%rsp") 72) = RP) :
    (runBlockA sa mL1).regs "%r9" = read64 sa.mem (ix UP (sa.regs "%rsi"))
    ∧ (runBlockA sa mL1).regs "%r10" = read64 sa.mem (ix RP (sa.regs "%rsi"))
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r9" → r ≠ "%r10" → (runBlockA sa mL1).regs r = sa.regs r)
    ∧ (runBlockA sa mL1).mem = sa.mem := by
  simp only [mL1, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_loadMemIdx, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp [hu]
  · simp [hr]
  · intro r h1 h2 h3
    simp [h1, h2, h3]

theorem mP1_run (sa : AState) :
    (runBlockA sa mP1).regs "%r12" = sa.regs "%r9" * sa.regs "%rdi"
    ∧ (runBlockA sa mP1).regs "%r9" = mulHiW (sa.regs "%r9") (sa.regs "%rdi")
    ∧ (∀ r, r ≠ "%r11" → r ≠ "%r12" → r ≠ "%r15" → r ≠ "%r9" → r ≠ "%rcx" → r ≠ "%rdx" →
        (runBlockA sa mP1).regs r = sa.regs r)
    ∧ (runBlockA sa mP1).mem = write64 sa.mem (at' (sa.regs "%rsp") (-128)) (sa.regs "%rcx") := by
  simp only [mP1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_imul, eA_loadMem, eA_storeMem,
    eA_mulx, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp
  · simp only [x86_MULX_lo_hi, wumul, mulHiW, high_bits]
  · intro r h1 h2 h3 h4 h5 h6
    simp [h1, h2, h3, h4, h5, h6]

theorem mA1_run (sa : AState) :
    (runBlockA sa mA1).regs "%r13" = (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).2
    ∧ (runBlockA sa mA1).regs "%r9" = sa.regs "%r9"
        + cw (waddcarry (sa.regs "%r12") (sa.regs "%rax") false).1
    ∧ (∀ r, r ≠ "%r11" → r ≠ "%r13" → r ≠ "%r12" → r ≠ "%rcx" → r ≠ "%r9" →
        (runBlockA sa mA1).regs r = sa.regs r)
    ∧ (runBlockA sa mA1).mem = sa.mem := by
  simp only [mA1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_adc, eA_add, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero]
    simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4 h5
    simp [h1, h2, h3, h4, h5]

theorem mB1_run (sa : AState) :
    (runBlockA sa mB1).regs "%r11" = (waddcarry (sa.regs "%r10") (sa.regs "%r13") false).2
    ∧ (runBlockA sa mB1).regs "%r9" = sa.regs "%r9"
        + cw (waddcarry (sa.regs "%r10") (sa.regs "%r13") false).1
    ∧ (∀ r, r ≠ "%rcx" → r ≠ "%r11" → r ≠ "%r10" → r ≠ "%r9" →
        (runBlockA sa mB1).regs r = sa.regs r)
    ∧ (runBlockA sa mB1).mem = sa.mem := by
  simp only [mB1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_bt0, eA_adcx,
    eA_adc, eA_add, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, trivial⟩
  · simp only [cfOf, x86_ADCX_eq]
    rfl
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, adc_zero]
    simp only [cfOf, x86_ADCX_eq, Option.getD_some]
    rfl
  · intro r h1 h2 h3 h4
    simp [h1, h2, h3, h4]

/-- The tail: the store, the carry limb, the index and count steps and the zero flag of the
    decremented count. -/
theorem mT1_run (sa : AState) (RP : BitVec 64)
    (hrp : read64 sa.mem (at' (sa.regs "%rsp") 72) = RP) :
    (runBlockA sa mT1).mem = write64 sa.mem (ix RP (sa.regs "%rsi")) (sa.regs "%r11")
    ∧ (runBlockA sa mT1).regs "%rax" = sa.regs "%r9"
    ∧ (runBlockA sa mT1).regs "%rbp" = sa.regs "%rbp" + 1
    ∧ (runBlockA sa mT1).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%rax" → r ≠ "%rbp" → r ≠ "%r8" →
        (runBlockA sa mT1).regs r = sa.regs r)
    ∧ (runBlockA sa mT1).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0) := by
  have hsplit : mT1 = mT1.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, mT1, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_add_imm,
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

/-! ## 3. Separation and the memory invariant -/

/-- The frame words of the function, by offset from the frame base. -/
def am1Offs : List Int := [-128, -16, -8, 8, 16, 24, 32, 40, 48, 56, 64, 72]

/-- The `208` bytes of the frame: from `SP - 128` (the red-zone word of the `%rcx` save) to
    `SP + 80` (the entry stack pointer). -/
def InFrB (SP x : BitVec 64) : Prop := (x - at' SP (-128)).toNat < 208

/-- The bytes of the first `n` words of `rp`. -/
def InOutB (RP : BitVec 64) (n : Nat) (x : BitVec 64) : Prop :=
  ∃ j, j < n ∧ InRange8 (ix RP (BitVec.ofNat 64 j)) x

/-- **Word-level separation.** The `n` words of `rp` are pairwise disjoint and disjoint from
    the frame words and from the `n` words of `up`; the words of `up` are disjoint from the frame
    words. -/
structure AM1Sep (SP RP UP : BitVec 64) (n : Nat) : Prop where
  rr : ∀ i j, i < n → j < n → i ≠ j →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix RP (BitVec.ofNat 64 j))
  rs : ∀ i, i < n → ∀ o ∈ am1Offs, Disjoint8 (ix RP (BitVec.ofNat 64 i)) (at' SP o)
  ru : ∀ i j, i < n → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix UP (BitVec.ofNat 64 j))
  us : ∀ j, j < n → ∀ o ∈ am1Offs, Disjoint8 (ix UP (BitVec.ofNat 64 j)) (at' SP o)
  bound : n < 2 ^ 64
  fr : ∀ o ∈ am1Offs, ∀ x, InRange8 (at' SP o) x → InFrB SP x

/-- **The memory invariant.** The pointer words, the words `saved`, the `n` words of `up` and
    the accumulator `R` in the `n` words of `rp` (the multiplier is in `%rdi`, the carry limb
    in `%rax`). -/
structure AM1Mem (SP RP UP : BitVec 64) (n : Nat) (R U : Nat → BitVec 64)
    (saved : List (Int × BitVec 64)) (m : AMem) : Prop where
  rp : read64 m (at' SP 72) = RP
  up : read64 m (at' SP 64) = UP
  saved : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2
  upw : ∀ j, j < n → read64 m (ix UP (BitVec.ofNat 64 j)) = U j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

/-- The saved words lie at the callee-saved offsets `16`–`56`. -/
def SavedOK (saved : List (Int × BitVec 64)) : Prop :=
  ∀ e ∈ saved, e.1 = 16 ∨ e.1 = 24 ∨ e.1 = 32 ∨ e.1 = 40 ∨ e.1 = 48 ∨ e.1 = 56

theorem savedOK_mem {saved : List (Int × BitVec 64)} (h : SavedOK saved) :
    ∀ e ∈ saved, e.1 ∈ am1Offs := by
  intro e he
  rcases h e he with h | h | h | h | h | h <;> rw [h] <;> decide

/-- The single-word update of the accumulator. -/
def upd1 (R : Nat → BitVec 64) (t : Nat) (s : BitVec 64) : Nat → BitVec 64 :=
  fun i => if i = t then s else R i

theorem AM1Mem.out {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AM1Sep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : AM1Mem SP RP UP n R U saved m) {k : Nat} (hk : k < n) (w : BitVec 64) :
    AM1Mem SP RP UP n (upd1 R k w) U saved (write64 m (ix RP (BitVec.ofNat 64 k)) w) := by
  have far : ∀ a ∈ am1Offs, read64 (write64 m (ix RP (BitVec.ofNat 64 k)) w) (at' SP a)
      = read64 m (at' SP a) :=
    fun a ha => read64_write64_of_disjoint _ _ _ _ (hS.rs k hk a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [far 72 (by decide)]; exact h.rp
  · rw [far 64 (by decide)]; exact h.up
  · intro e he; rw [far e.1 (savedOK_mem hsv e he)]; exact h.saved e he
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.ru k j hk hj)]
    exact h.upw j hj
  · intro i hi
    by_cases hik : i = k
    · subst hik; simp [upd1, read64_write64_same]
    · rw [read64_write64_of_disjoint _ _ _ _ (hS.rr k i hk hi (Ne.symm hik))]
      simp [upd1, hik, h.rpw i hi]

theorem AM1Mem.scratch {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AM1Sep SP RP UP n) (hsv : SavedOK saved) {m : AMem}
    (h : AM1Mem SP RP UP n R U saved m) (w : BitVec 64) :
    AM1Mem SP RP UP n R U saved (write64 m (at' SP (-128)) w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rd_at _ _ _ (-128) 72 (by decide)]; simpa using h.rp
  · rw [rd_at _ _ _ (-128) 64 (by decide)]; simpa using h.up
  · intro e he
    have := h.saved e he
    rcases hsv e he with q | q | q | q | q | q <;> rw [q] at this ⊢ <;>
      rw [rd_at _ _ _ _ _ (by decide)] <;> simpa using this
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj (-128) (by decide)).symm]
    exact h.upw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi (-128) (by decide)).symm]
    exact h.rpw i hi

theorem AM1Mem.congr {SP RP UP : BitVec 64} {n : Nat} {R R' U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} {m : AMem} (h : AM1Mem SP RP UP n R U saved m)
    (hR : ∀ i, i < n → R i = R' i) : AM1Mem SP RP UP n R' U saved m :=
  ⟨h.rp, h.up, h.saved, h.upw, fun i hi => (h.rpw i hi).trans (hR i hi)⟩

/-- The run changes no byte outside the frame and the `n` words of `rp`. -/
def Keeps (SP RP : BitVec 64) (n : Nat) (m m' : AMem) : Prop :=
  ∀ x, ¬ InFrB SP x → ¬ InOutB RP n x → m' x = m x

theorem Keeps.refl {SP RP : BitVec 64} {n : Nat} (m : AMem) : Keeps SP RP n m m :=
  fun _ _ _ => rfl

theorem Keeps.trans {SP RP : BitVec 64} {n : Nat} {m m' m'' : AMem} (h : Keeps SP RP n m m')
    (h' : Keeps SP RP n m' m'') : Keeps SP RP n m m'' :=
  fun x a b => (h' x a b).trans (h x a b)

theorem Keeps.slot {SP RP UP : BitVec 64} {n : Nat} (hS : AM1Sep SP RP UP n)
    {m m' : AMem} (o : Int) (ho : o ∈ am1Offs) (v : BitVec 64) (h : Keeps SP RP n m m') :
    Keeps SP RP n m (write64 m' (at' SP o) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => a (hS.fr o ho x hr))]; exact h x a b

theorem Keeps.out {SP RP : BitVec 64} {n : Nat} {m m' : AMem} (p : Nat) (hp : p < n)
    (v : BitVec 64) (h : Keeps SP RP n m m') :
    Keeps SP RP n m (write64 m' (ix RP (BitVec.ofNat 64 p)) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => b ⟨p, hp, hr⟩)]; exact h x a b

/-! ## 4. One trip -/

/-- The registers a trip writes. -/
def am1TripRegs : List String :=
  ["%rsi", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15", "%rcx", "%rdx", "%rax", "%rbp",
    "%r8"]

/-- **One trip is `am1Trip` on the limb**, with the multiplier `V` in `%rdi` and the carry limb
    `C` in `%rax`. -/
theorem am1_trip {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AM1Sep SP RP UP n) (hsv : SavedOK saved) (t : Nat)
    (ht : t < n) (sa : AState) (hrsp : sa.regs "%rsp" = SP)
    (hrbp : sa.regs "%rbp" = BitVec.ofNat 64 t) (hrdi : sa.regs "%rdi" = V)
    (hrax : sa.regs "%rax" = C) (hM : AM1Mem SP RP UP n R U saved sa.mem) :
    AM1Mem SP RP UP n (upd1 R t (am1Trip (U t) (R t) V C).1) U saved (runBlockA sa amU1Body).mem
    ∧ (runBlockA sa amU1Body).regs "%rax" = (am1Trip (U t) (R t) V C).2
    ∧ (runBlockA sa amU1Body).regs "%rbp" = BitVec.ofNat 64 (t + 1)
    ∧ (runBlockA sa amU1Body).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ∉ am1TripRegs → (runBlockA sa amU1Body).regs r = sa.regs r)
    ∧ (runBlockA sa amU1Body).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0)
    ∧ Keeps SP RP n sa.mem (runBlockA sa amU1Body).mem := by
  rw [amU1Body_eq]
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
  -- chain A
  obtain ⟨a13, a9, fA, mA⟩ := mA1_run s3
  generalize hs4 : runBlockA s3 mA1 = s4 at a13 a9 fA mA
  rw [p12, e3ax] at a13 a9
  rw [p9] at a9
  -- chain B
  obtain ⟨b11, b9, fB, mB⟩ := mB1_run s4
  generalize hs5 : runBlockA s4 mB1 = s5 at b11 b9 fB mB
  have e4r10 : s4.regs "%r10" = R t := by
    rw [fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), l10]
  rw [e4r10, a13] at b11 b9
  rw [a9] at b9
  -- registers into the tail
  have f5 : ∀ r, r ∉ am1TripRegs → s5.regs r = sa.regs r := by
    intro r hr
    simp only [am1TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, -, -, -⟩ := hr
    rw [fB r q9 q4 q3 q2, fA r q4 q6 q5 q9 q2, fP r q4 q5 q8 q2 q9 q10, fL r q7 q2 q3,
      fI r q1 q2]
  have e5sp : s5.regs "%rsp" = SP := (f5 _ (by decide)).trans hrsp
  have e5si : s5.regs "%rsi" = BitVec.ofNat 64 t := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide), i6]
  have e5bp : s5.regs "%rbp" = BitVec.ofNat 64 t := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide), fI _ (by decide) (by decide), hrbp]
  have e5r8 : s5.regs "%r8" = sa.regs "%r8" := by
    rw [fB _ (by decide) (by decide) (by decide) (by decide),
      fA _ (by decide) (by decide) (by decide) (by decide) (by decide),
      fP _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      fL _ (by decide) (by decide) (by decide), fI _ (by decide) (by decide)]
  have m5 : s5.mem = write64 sa.mem (at' SP (-128)) (s2.regs "%rcx") := by
    rw [mB, mA, mP, mL, mI]
  have M5 := hM.scratch hS hsv (s2.regs "%rcx")
  rw [← m5] at M5
  -- tail
  obtain ⟨tm, tax, tbp, t8, fT, tz⟩ := mT1_run s5 RP (by rw [e5sp]; exact M5.rp)
  generalize hs6 : runBlockA s5 mT1 = s6 at tm tax tbp t8 fT tz
  rw [e5si] at tm
  have hq : am1Trip (U t) (R t) V C = (s5.regs "%r11", s5.regs "%r9") := by
    rw [b11, b9]; rfl
  rw [hq]
  have e1 : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by simp [BitVec.ofNat_add]
  refine ⟨?_, by rw [tax], by rw [tbp, e5bp, e1], by rw [t8, e5r8], ?_, by rw [tz, e5r8], ?_⟩
  · rw [tm]
    exact M5.out hS hsv ht _
  · intro r hr
    have hr' := hr
    simp only [am1TripRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨-, -, -, -, -, -, q7, -, -, -, q11, q12, q13⟩ := hr'
    rw [fT r q7 q11 q12 q13]
    exact f5 r hr
  · rw [tm, m5]
    exact Keeps.out _ ht _ (Keeps.slot hS (-128) (by decide) _ (Keeps.refl _))

/-! ## 5. The word model of the loop -/

/-- One trip of the model on `(accumulator, carry limb)`. -/
def am1Step (U : Nat → BitVec 64) (V : BitVec 64) (st : (Nat → BitVec 64) × BitVec 64) (t : Nat) :
    (Nat → BitVec 64) × BitVec 64 :=
  (upd1 st.1 t (am1Trip (U t) (st.1 t) V st.2).1, (am1Trip (U t) (st.1 t) V st.2).2)

/-- `k` trips of the model. -/
def am1Fold (U : Nat → BitVec 64) (V : BitVec 64) (k : Nat) (st : (Nat → BitVec 64) × BitVec 64) :
    (Nat → BitVec 64) × BitVec 64 :=
  (List.range k).foldl (am1Step U V) st

theorem am1Fold_succ (U : Nat → BitVec 64) (V : BitVec 64) (k : Nat)
    (st : (Nat → BitVec 64) × BitVec 64) :
    am1Fold U V (k + 1) st = am1Step U V (am1Fold U V k st) k := by
  simp [am1Fold, List.range_succ, List.foldl_append]

/-- **The value of the model.** After `k` trips from `(R0, C0)`, the words `≥ k` are those of
    `R0`, and `value(R[0..k)) + C · B^k = value(R0[0..k)) + value(U[0..k)) · V + C0`. -/
theorem am1Fold_val (U R0 : Nat → BitVec 64) (V C0 : BitVec 64) :
    ∀ k, (∀ i, k ≤ i → (am1Fold U V k (R0, C0)).1 i = R0 i)
      ∧ bignumVal ((List.range k).map (am1Fold U V k (R0, C0)).1)
          + (am1Fold U V k (R0, C0)).2.toNat * (2 ^ 64) ^ k
        = bignumVal ((List.range k).map R0)
          + bignumVal ((List.range k).map U) * V.toNat + C0.toNat := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ => rfl, by simp [am1Fold, bignumVal]⟩
  | succ k ih =>
      obtain ⟨hf, hv⟩ := ih
      rw [am1Fold_succ]
      generalize am1Fold U V k (R0, C0) = st at hf hv
      have e0 := hf k le_rfl
      have hq := am1Trip_val (U k) (st.1 k) V st.2
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [am1Step, upd1, show ¬ (i = k) from by omega, ite_false]
        exact hf i (by omega)
      · simp only [am1Step]
        rw [bignumVal_range_succ, bignumVal_range_succ, bignumVal_range_succ]
        rw [bignumVal_congr (upd1 st.1 k _) st.1 k (fun i hi => by
          simp only [upd1, show ¬ (i = k) from by omega, ite_false])]
        simp only [upd1, ite_true]
        rw [e0] at hq ⊢
        generalize am1Trip (U k) (R0 k) V st.2 = q at hq ⊢
        have hp1 : ((2 : Nat) ^ 64) ^ (k + 1) = ((2 : Nat) ^ 64) ^ k * 2 ^ 64 := pow_succ _ _
        rw [hp1]
        generalize ((2 : Nat) ^ 64) ^ k = P at hv ⊢
        generalize (2 : Nat) ^ 64 = B at hq hv ⊢
        linear_combination hv + P * hq

/-! ## 6. The loop -/

theorem amU1Dec_body : amU1Dec = (amU1Pre.map RInstr.op ++ [RInstr.jcc 4 70])
      ++ amU1Body.map RInstr.op ++ ([RInstr.jcc 5 22] ++ amU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amU1Dec, List.append_assoc]

theorem amU1Dec_pre : amU1Dec = ([] : List RInstr) ++ amU1Pre.map RInstr.op
      ++ ([RInstr.jcc 4 70] ++ amU1Body.map RInstr.op ++ [RInstr.jcc 5 22]
        ++ amU1Post.map RInstr.op ++ [RInstr.ret]) := by
  simp only [amU1Dec, List.append_assoc, List.nil_append]

theorem amU1Dec_post : amU1Dec = (amU1Pre.map RInstr.op ++ [RInstr.jcc 4 70]
      ++ amU1Body.map RInstr.op ++ [RInstr.jcc 5 22]) ++ amU1Post.map RInstr.op ++ [RInstr.ret] := by
  simp only [amU1Dec, List.append_assoc]

theorem reach_body (s : AState) : Reaches aMachine amU1Dec 22 s 69 (runBlockA s amU1Body) := by
  have h := reaches_ops aMachine (amU1Pre.map RInstr.op ++ [RInstr.jcc 4 70]) amU1Body
    ([RInstr.jcc 5 22] ++ amU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← amU1Dec_body] at h
  exact h

theorem reach_pre (s : AState) : Reaches aMachine amU1Dec 0 s 21 (runBlockA s amU1Pre) := by
  have h := reaches_ops aMachine [] amU1Pre
    ([RInstr.jcc 4 70] ++ amU1Body.map RInstr.op ++ [RInstr.jcc 5 22]
      ++ amU1Post.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← amU1Dec_pre] at h
  exact h

theorem reach_post (s : AState) : Reaches aMachine amU1Dec 70 s 77 (runBlockA s amU1Post) := by
  have h := reaches_ops aMachine (amU1Pre.map RInstr.op ++ [RInstr.jcc 4 70]
      ++ amU1Body.map RInstr.op ++ [RInstr.jcc 5 22]) amU1Post [RInstr.ret] s
  rw [aMachine_runBlock, ← amU1Dec_post] at h
  exact h

theorem amU1Dec_21 : amU1Dec[21]? = some (.jcc 4 70) := rfl
theorem amU1Dec_69 : amU1Dec[69]? = some (.jcc 5 22) := rfl
theorem amU1Dec_77 : amU1Dec[77]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips.** From index `22` with the count `k > 0` in
    `%r8`, the index `0` in `%rbp`, the multiplier in `%rdi` and the carry limb `0` in `%rax`,
    the machine reaches index `70` with `am1Fold` of the entry accumulator in the words of `rp`
    and its carry limb in `%rax`. -/
theorem am1_loop {SP RP UP V : BitVec 64} {k : Nat} {R0 U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AM1Sep SP RP UP k) (hsv : SavedOK saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP) (hrdi : s0.regs "%rdi" = V)
    (hr8 : s0.regs "%r8" = BitVec.ofNat 64 k) (hrbp : s0.regs "%rbp" = BitVec.ofNat 64 0)
    (hrax : s0.regs "%rax" = BitVec.ofNat 64 0)
    (hM : AM1Mem SP RP UP k R0 U saved s0.mem) :
    ∃ s', Reaches aMachine amU1Dec 22 s0 70 s'
      ∧ (∀ r, r ∉ am1TripRegs → s'.regs r = s0.regs r)
      ∧ s'.regs "%rax" = (am1Fold U V k (R0, 0#64)).2
      ∧ AM1Mem SP RP UP k (am1Fold U V k (R0, 0#64)).1 U saved s'.mem
      ∧ Keeps SP RP k s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ am1TripRegs → s.regs r = s0.regs r) ∧ s.regs "%r8" = BitVec.ofNat 64 (k - t)
      ∧ s.regs "%rbp" = BitVec.ofNat 64 t
      ∧ s.regs "%rax" = (am1Fold U V t (R0, 0#64)).2
      ∧ AM1Mem SP RP UP k (am1Fold U V t (R0, 0#64)).1 U saved s.mem
      ∧ Keeps SP RP k s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine amU1Dec 22 s 69 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, h8, hbp, hax, hm, hkp⟩
    obtain ⟨M', eax, ebp, e8, f', z', kp'⟩ := am1_trip hS hsv t ht s
      ((hf _ (by simp [am1TripRegs])).trans hrsp) hbp ((hf _ (by simp [am1TripRegs])).trans hrdi)
      hax hm
    have h8' : s.regs "%r8" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [h8]; congr 1; omega
    refine ⟨runBlockA s amU1Body, reach_body s, ?_, ?_, ?_, ebp, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s amU1Body).view.flagB (·.zf) = _
      rw [z', h8', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [e8, h8', cnt_dec]; congr 1
    · rw [eax, am1Fold_succ]; rfl
    · rw [am1Fold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, by simpa using hr8, hrbp, by simpa [am1Fold] using hrax,
      by simpa [am1Fold] using hM, Keeps.refl _⟩
  obtain ⟨s', hr, hf, -, -, hax, hm, hkp⟩ :=
    reaches_doWhile aMachine amU1Dec 22 69 amU1Dec_69 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hax, hm, hkp⟩

/-! ## 7. Prologue and epilogue -/

theorem savedOf_ok (s0 : AState) : SavedOK (savedOf s0) := by
  intro e he
  simp only [savedOf, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The array part of the invariant at the entry. -/
structure ArrOK (RP UP : BitVec 64) (n : Nat) (R U : Nat → BitVec 64) (m : AMem) : Prop where
  upw : ∀ j, j < n → read64 m (ix UP (BitVec.ofNat 64 j)) = U j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

theorem ArrOK.slot {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {m : AMem}
    (hS : AM1Sep SP RP UP n) (o : Int) (ho : o ∈ am1Offs) (v : BitVec 64)
    (h : ArrOK RP UP n R U m) : ArrOK RP UP n R U (write64 m (at' SP o) v) where
  upw j hj := by rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj o ho).symm]; exact h.upw j hj
  rpw i hi := by rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o ho).symm]; exact h.rpw i hi

/-- **The prologue.** From the entry state, the frame base is `%rsp - 80`, `%r8` holds the limb
    count `k`, `%rdi` the multiplier `%rcx`, `%rbp` and `%rax` are `0`, the invariant holds with
    the entry words of `up` and `rp` and the callee-saved registers saved, and the zero flag
    says whether `k = 0`. -/
theorem pre_run (s0 : AState) (n k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AM1Sep (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") n) :
    (runBlockA s0 amU1Pre).regs "%rsp" = at' (s0.regs "%rsp") (-80)
    ∧ (runBlockA s0 amU1Pre).regs "%r8" = BitVec.ofNat 64 k
    ∧ (runBlockA s0 amU1Pre).regs "%rdi" = s0.regs "%rcx"
    ∧ (runBlockA s0 amU1Pre).regs "%rbp" = BitVec.ofNat 64 0
    ∧ (runBlockA s0 amU1Pre).regs "%rax" = BitVec.ofNat 64 0
    ∧ AM1Mem (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") n
        (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) (savedOf s0)
        (runBlockA s0 amU1Pre).mem
    ∧ (runBlockA s0 amU1Pre).view.flagB (·.zf) = decide (BitVec.ofNat 64 k = 0)
    ∧ Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") n s0.mem (runBlockA s0 amU1Pre).mem := by
  have arr0 : ArrOK (s0.regs "%rdi") (s0.regs "%rsi") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) s0.mem :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hA : ArrOK (s0.regs "%rdi") (s0.regs "%rsi") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) (runBlockA s0 amU1Pre).mem ∧
      Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") n s0.mem (runBlockA s0 amU1Pre).mem := by
    simp only [amU1Pre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_lea_self,
      eA_loadMem, eA_storeMem, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
    generalize at' (s0.regs "%rsp") (-80) = SP at hS ⊢
    constructor
    · iterate 11 refine ArrOK.slot hS _ (by decide) _ ?_
      exact arr0
    · iterate 11 refine Keeps.slot hS _ (by decide) _ ?_
      exact Keeps.refl _
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, fun j hj => hA.1.upw j hj,
    fun i hi => hA.1.rpw i hi⟩, ?_, hA.2⟩
  all_goals
    have hsplit : amU1Pre = amU1Pre.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
    rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil]
  all_goals try rw [cmp0_zf]
  all_goals
    simp only [List.dropLast, amU1Pre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm,
      eA_lea_self, eA_loadMem, eA_storeMem, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
  all_goals generalize at' (s0.regs "%rsp") (-80) = SP at hS ⊢
  all_goals first
    | (simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte, hrdx]; done)
    | (intro e he
       simp only [savedOf, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte])

theorem at'_at' (E : BitVec 64) : at' (at' E (-80)) 80 = E := by
  simp only [at']
  rw [BitVec.add_assoc, ← BitVec.ofInt_add]
  simp

/-! ## 8. The run of the program -/

/-- **`mpn_addmul_1_u1_loop_owned` halts with the model fold in `rp` and its carry limb in
    `%rax`.** From an entry state with `rp`, `up`, the limb count `k` and `v` in `%rdi`, `%rsi`,
    `%rdx`, `%rcx` and the `k` words separated (`AM1Sep`, frame base `%rsp - 80`), the machine
    runs the decoded program to its `ret` with the `k` words of `rp` holding `am1Fold` of the
    entry words from carry `0`, `%rax` its carry limb, `%rsp` and the callee-saved registers as
    at the entry, and the memory outside the frame bytes and the `k` words of `rp` as at the
    entry. -/
theorem am1_halts (s0 : AState) (k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AM1Sep (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi") k) :
    ∃ s', Halts aMachine amU1Dec 0 s0 s'
      ∧ (∀ i, i < k → wordsOf s'.mem (s0.regs "%rdi") i
          = (am1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 i)
      ∧ s'.regs "%rax" = (am1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") k s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p8, pdi, pbp, pax, pM, pz, pk⟩ := pre_run s0 k k hrdx hS
  generalize hs1 : runBlockA s0 amU1Pre = s1 at p1 p8 pdi pbp pax pM pz pk
  have hr1 : Reaches aMachine amU1Dec 0 s0 21 s1 := hs1 ▸ reach_pre s0
  obtain ⟨s2, hr2, e2, e2ax, M2, K2⟩ : ∃ s2, Reaches aMachine amU1Dec 0 s0 70 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-80)
      ∧ s2.regs "%rax" = (am1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ AM1Mem (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (s0.regs "%rsi")
          k (am1Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 (wordsOf s0.mem (s0.regs "%rsi"))
          (savedOf s0) s2.mem
      ∧ Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") k s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [am1Fold] using pax,
        by simpa [am1Fold] using pM, pk⟩
      rw [step_je aMachine amU1Dec 21 70 s1 amU1Dec_21]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine amU1Dec 21 s1 = some (.go 22 s1) := by
        rw [step_je aMachine amU1Dec 21 70 s1 amU1Dec_21]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, e2ax, M2, K2⟩ := am1_loop hS (savedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 pdi p8 pbp pax pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-80) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, e2ax, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4⟩ := MpnAddU2BytesValue.post_run s0 s2 _ e2 M2.saved
  rw [← amU1Post_eq] at q1 q2 q3 q4
  refine ⟨runBlockA s2 amU1Post, halts_of_reaches (hr2.trans (reach_post s2)) amU1Dec_77, ?_,
    by rw [q3, e2ax], by rw [q1, at'_at'], q2, by rw [q4]; exact K2⟩
  intro i hi
  rw [wordsOf, q4]
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1BytesValue
