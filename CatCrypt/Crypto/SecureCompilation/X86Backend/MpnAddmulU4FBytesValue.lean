/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FBytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The four-limb `addmul_1` without the `ADC` rewrite on the address machine

The decoded program `MpnAddmulU4FShipped.amU4FDec` is run on the address machine `aMachine`.
One trip computes, for the limbs `u₀…u₃` of `up` and `r₀…r₃` of `rp` at `4t`…`4t + 3`, the
multiplier `v` (kept in `%rdi`) and the carry limb `cy` (the frame word `96`), the word function
`amTrip4`: the products by `imul` (low) and `mulx` (high), chain A (`aⱼ = loⱼ + hiⱼ₋₁ + kA`, with
`hi₋₁ = cy`; top word `hi₃ + kA`) and chain B (`wⱼ = rⱼ + aⱼ + kB`), both `adcx` chains, and the
carry limb `hT + kB`.

## Main results

* `amTrip4_val`: `w₀ + w₁B + w₂B² + w₃B³ + cy'·B⁴ = r + u · v + cy` on the four limbs.
* `am4_trip`: one trip of the decoded loop is `amTrip4` on the four limbs.
* `am4_halts`: from every entry state with the words separated, the machine halts at the `ret`
  with the fold `am4Fold` of the entry words in `rp` and its carry limb in `%rax`.
* `am4Fold_val`: `value(rp'[0..4k)) + cy·B^(4k) = value(rp[0..4k)) + value(up[0..4k))·v`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_add eA_add_imm eA_sub_imm eA_imul eA_mulx
   eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem eA_storeMemIdx cmp0_zf rd_at_ne
   rd_at_same)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr cnt_dec ofNat_eq_zero_iff eA_lea_self rd_at wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (mulHiW)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal bignumVal_snoc)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (RInstr)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine aMachine_runBlock)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulLoopReach (reaches_doWhile step_je)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2BytesValue
  (waddcarry_val mul_val mulHiW_le cw_le add_cw_toNat eA_storeMem_imm eA_adcxMem x86_ADCX_eq
   bignumVal_range_succ bignumVal_congr InOutB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FShipped

/-! ## 1. The word function of a trip -/

/-- The four-limb trip on words: the limbs `(w₀, w₁, w₂, w₃)` and the carry limb. -/
def amTrip4 (u0 u1 u2 u3 r0 r1 r2 r3 v cy : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let a1 := waddcarry (u0 * v) cy false
  let a2 := waddcarry (u1 * v) (mulHiW u0 v) a1.1
  let a3 := waddcarry (u2 * v) (mulHiW u1 v) a2.1
  let a4 := waddcarry (u3 * v) (mulHiW u2 v) a3.1
  let hT := mulHiW u3 v + cw a4.1
  let b1 := waddcarry r0 a1.2 false
  let b2 := waddcarry r1 a2.2 b1.1
  let b3 := waddcarry r2 a3.2 b2.1
  let b4 := waddcarry r3 a4.2 b3.1
  (b1.2, b2.2, b3.2, b4.2, hT + cw b4.1)

/-- **The four-limb addmul trip computes `r + u · v + cy`.** -/
theorem amTrip4_val (u0 u1 u2 u3 r0 r1 r2 r3 v cy : BitVec 64) :
    let q := amTrip4 u0 u1 u2 u3 r0 r1 r2 r3 v cy
    q.1.toNat + q.2.1.toNat * 2 ^ 64 + q.2.2.1.toNat * (2 ^ 64) ^ 2
        + q.2.2.2.1.toNat * (2 ^ 64) ^ 3 + q.2.2.2.2.toNat * (2 ^ 64) ^ 4
      = r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * (2 ^ 64) ^ 2 + r3.toNat * (2 ^ 64) ^ 3
        + (u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * (2 ^ 64) ^ 2 + u3.toNat * (2 ^ 64) ^ 3)
          * v.toNat + cy.toNat := by
  intro q
  simp only [q, amTrip4]
  have m0 := mul_val u0 v
  have m1 := mul_val u1 v
  have m2 := mul_val u2 v
  have m3 := mul_val u3 v
  have a1 := waddcarry_val (u0 * v) cy false
  generalize hA1 : waddcarry (u0 * v) cy false = A1 at *
  have a2 := waddcarry_val (u1 * v) (mulHiW u0 v) A1.1
  generalize hA2 : waddcarry (u1 * v) (mulHiW u0 v) A1.1 = A2 at *
  have a3 := waddcarry_val (u2 * v) (mulHiW u1 v) A2.1
  generalize hA3 : waddcarry (u2 * v) (mulHiW u1 v) A2.1 = A3 at *
  have a4 := waddcarry_val (u3 * v) (mulHiW u2 v) A3.1
  generalize hA4 : waddcarry (u3 * v) (mulHiW u2 v) A3.1 = A4 at *
  have b1 := waddcarry_val r0 A1.2 false
  generalize hB1 : waddcarry r0 A1.2 false = B1 at *
  have b2 := waddcarry_val r1 A2.2 B1.1
  generalize hB2 : waddcarry r1 A2.2 B1.1 = B2 at *
  have b3 := waddcarry_val r2 A3.2 B2.1
  generalize hB3 : waddcarry r2 A3.2 B2.1 = B3 at *
  have b4 := waddcarry_val r3 A4.2 B3.1
  generalize hB4 : waddcarry r3 A4.2 B3.1 = B4 at *
  have hT := add_cw_toNat (mulHiW u3 v) A4.1
    (by have := cw_le A4.1; have := mulHiW_le u3 v; omega)
  have c0 : (cw false).toNat = 0 := rfl
  rw [c0] at a1 b1
  have hu0 := u0.isLt
  have hu1 := u1.isLt
  have hu2 := u2.isLt
  have hu3 := u3.isLt
  have hv := v.isLt
  have hr0 := r0.isLt
  have hr1 := r1.isLt
  have hr2 := r2.isLt
  have hr3 := r3.isLt
  have hcy := cy.isLt
  have hs0 := B1.2.isLt
  have hs1 := B2.2.isLt
  have hs2 := B3.2.isLt
  have hs3 := B4.2.isLt
  have kb := cw_le B4.1
  have hP : (u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * (2 ^ 64) ^ 2 + u3.toNat * (2 ^ 64) ^ 3)
      * v.toNat = u0.toNat * v.toNat + u1.toNat * v.toNat * 2 ^ 64
        + u2.toNat * v.toNat * (2 ^ 64) ^ 2 + u3.toNat * v.toNat * (2 ^ 64) ^ 3 := by ring
  have hb0 : (u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * (2 ^ 64) ^ 2 + u3.toNat * (2 ^ 64) ^ 3)
      * v.toNat ≤ (2 ^ 256 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by norm_num at hu0 hu1 hu2 hu3 ⊢; omega) (by omega)
  rw [hP] at hb0 ⊢
  generalize u0.toNat * v.toNat = Q0 at *
  generalize u1.toNat * v.toNat = Q1 at *
  generalize u2.toNat * v.toNat = Q2 at *
  generalize u3.toNat * v.toNat = Q3 at *
  have htop : (mulHiW u3 v + cw A4.1).toNat + (cw B4.1).toNat < 2 ^ 64 := by
    rw [hT]; norm_num at *; omega
  rw [add_cw_toNat _ _ htop, hT]
  norm_num at *
  omega

/-! ## 2. The segments of the trip -/

/-- The indices `4t + j` into the frame words `24`, `48`, `56`, `72` (indices `22`–`41`). -/
def mI4 : List (JInstr 64) :=
  [ .mov "%rsi" (.imm 4)
  , .loadMem "%r9" "%rsp" 104
  , .imul "%r9" (.reg "%rsi")
  , .mov "%r15" (.reg "%r9")
  , .storeMem "%rsp" 24 (.reg "%r15")
  , .mov "%r9" (.imm 1)
  , .loadMem "%r10" "%rsp" 24
  , .add "%r10" (.reg "%r9")
  , .mov "%r15" (.reg "%r10")
  , .storeMem "%rsp" 48 (.reg "%r15")
  , .mov "%r10" (.imm 2)
  , .loadMem "%r11" "%rsp" 24
  , .add "%r11" (.reg "%r10")
  , .mov "%r15" (.reg "%r11")
  , .storeMem "%rsp" 56 (.reg "%r15")
  , .mov "%r11" (.imm 3)
  , .loadMem "%r12" "%rsp" 24
  , .add "%r12" (.reg "%r11")
  , .mov "%r15" (.reg "%r12")
  , .storeMem "%rsp" 72 (.reg "%r15") ]

/-- The loads, the four products and the two carry chains (indices `42`–`145`). -/
def mA4 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 160
  , .loadMem "%r15" "%rsp" 24
  , .loadMemIdx "%r12" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 24
  , .loadMemIdx "%r15" "%r14" "%r15" 8
  , .storeMem "%rsp" 40 (.reg "%r15")
  , .loadMem "%r14" "%rsp" 160
  , .loadMem "%r15" "%rsp" 48
  , .loadMemIdx "%rbp" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 48
  , .loadMemIdx "%r15" "%r14" "%r15" 8
  , .storeMem "%rsp" 88 (.reg "%r15")
  , .loadMem "%r14" "%rsp" 160
  , .loadMem "%r15" "%rsp" 56
  , .loadMemIdx "%rax" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 56
  , .loadMemIdx "%r15" "%r14" "%r15" 8
  , .storeMem "%rsp" 80 (.reg "%r15")
  , .loadMem "%r14" "%rsp" 160
  , .loadMem "%r15" "%rsp" 72
  , .loadMemIdx "%r11" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 72
  , .loadMemIdx "%r15" "%r14" "%r15" 8
  , .storeMem "%rsp" 64 (.reg "%r15")
  , .mov "%r10" (.reg "%r12")
  , .imul "%r10" (.reg "%rdi")
  , .mov "%r9" (.reg "%r10")
  , .mov "%r15" (.reg "%rdx")
  , .mov "%rdx" (.reg "%r12")
  , .storeMem "%rsp" (-128) (.reg "%rcx")
  , .mulx "%r10" "%rcx" (.reg "%rdx") (.reg "%rdi")
  , .loadMem "%rcx" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15")
  , .mov "%r12" (.reg "%r10")
  , .mov "%r10" (.reg "%rbp")
  , .imul "%r10" (.reg "%rdi")
  , .mov "%r13" (.reg "%r10")
  , .mov "%r15" (.reg "%rdx")
  , .mov "%rdx" (.reg "%rbp")
  , .storeMem "%rsp" (-128) (.reg "%rcx")
  , .mulx "%r10" "%rcx" (.reg "%rdx") (.reg "%rdi")
  , .loadMem "%rcx" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15")
  , .mov "%rbp" (.reg "%r10")
  , .mov "%r10" (.reg "%rax")
  , .imul "%r10" (.reg "%rdi")
  , .mov "%rcx" (.reg "%r10")
  , .mov "%r15" (.reg "%rdx")
  , .mov "%rdx" (.reg "%rax")
  , .storeMem "%rsp" (-128) (.reg "%rcx")
  , .mulx "%r10" "%rcx" (.reg "%rdx") (.reg "%rdi")
  , .loadMem "%rcx" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15")
  , .mov "%rax" (.reg "%r10")
  , .mov "%r10" (.reg "%r11")
  , .imul "%r10" (.reg "%rdi")
  , .mov "%rsi" (.reg "%r10")
  , .mov "%r15" (.reg "%rdx")
  , .mov "%rdx" (.reg "%r11")
  , .storeMem "%rsp" (-128) (.reg "%rcx")
  , .mulx "%r10" "%rcx" (.reg "%rdx") (.reg "%rdi")
  , .loadMem "%rcx" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15")
  , .mov "%r15" (.reg "%r10")
  , .storeMem "%rsp" 16 (.reg "%r15")
  , .mov "%r10" (.imm 0)
  , .bt "%r10" (.imm 0)
  , .storeMem "%rsp" (-128) (.reg "%rax")
  , .mov "%rax" (.reg "%r9")
  , .adcxMem "%rax" "%rsp" 96
  , .storeMem "%rsp" 8 (.reg "%rax")
  , .loadMem "%rax" "%rsp" (-128)
  , .mov "%r9" (.reg "%r13")
  , .adcx "%r9" (.reg "%r12")
  , .mov "%r11" (.reg "%rcx")
  , .adcx "%r11" (.reg "%rbp")
  , .mov "%rcx" (.reg "%rsi")
  , .adcx "%rcx" (.reg "%rax")
  , .mov "%rax" (.imm 0)
  , .mov "%rsi" (.reg "%rax")
  , .adcx "%rsi" (.reg "%rax")
  , .loadMem "%rax" "%rsp" 16
  , .add "%rax" (.reg "%rsi")
  , .mov "%rsi" (.reg "%rax")
  , .mov "%rax" (.imm 0)
  , .loadMem "%rbp" "%rsp" 40
  , .bt "%rax" (.imm 0)
  , .adcxMem "%rbp" "%rsp" 8
  , .loadMem "%rax" "%rsp" 88
  , .adcx "%rax" (.reg "%r9")
  , .loadMem "%r9" "%rsp" 80
  , .adcx "%r9" (.reg "%r11")
  , .loadMem "%r11" "%rsp" 64
  , .adcx "%r11" (.reg "%rcx")
  , .mov "%rcx" (.imm 0)
  , .mov "%r10" (.reg "%rcx")
  , .adcx "%r10" (.reg "%rcx")
  , .mov "%rcx" (.reg "%rsi")
  , .add "%rcx" (.reg "%r10")
  , .mov "%rsi" (.reg "%rcx") ]

/-- The four stores, the carry and index steps, the count step and the compares (indices `146`–`166`). -/
def mT4 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 24
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%rbp")
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 48
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%rax")
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 56
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%r9")
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 72
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%r11")
  , .storeMem "%rsp" 96 (.reg "%rsi")
  , .loadMem "%r15" "%rsp" 104
  , .add "%r15" (.imm 1)
  , .storeMem "%rsp" 104 (.reg "%r15")
  , .sub "%r8" (.imm 1)
  , .cmpMem "%r8" "%rsp" 32
  , .cmp "%r8" (.reg "%rdi")
  , .cmp "%r8" (.reg "%rbx")
  , .cmp "%r8" (.imm 0) ]

theorem amU4FBody_eq : amU4FBody = mI4 ++ mA4 ++ mT4 := by
  kernel_rfl

/-- `t · 4` on words. -/
theorem ofNat_mul_four (t : Nat) :
    BitVec.ofNat 64 t * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * t) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

theorem mI4_run (sa : AState) (t : Nat)
    (h104 : read64 sa.mem (at' (sa.regs "%rsp") 104) = BitVec.ofNat 64 t) :
    (runBlockA sa mI4).mem = write64 (write64 (write64 (write64 sa.mem
      (at' (sa.regs "%rsp") 24) (BitVec.ofNat 64 (4 * t))) (at' (sa.regs "%rsp") 48)
      (BitVec.ofNat 64 (4 * t + 1))) (at' (sa.regs "%rsp") 56) (BitVec.ofNat 64 (4 * t + 2)))
      (at' (sa.regs "%rsp") 72) (BitVec.ofNat 64 (4 * t + 3))
    ∧ (∀ r, r ≠ "%rsi" → r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r12" → r ≠ "%r15" →
        (runBlockA sa mI4).regs r = sa.regs r) := by
  simp only [mI4, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_imul, eA_add,
    eA_loadMem, eA_storeMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte, h104, ofNat_mul_four]
    simp only [BitVec.ofNat_add]
  · intro r h1 h2 h3 h4 h5 h6
    simp [h1, h2, h3, h4, h5, h6]

/-- The sum of two zero words is the carry word. -/
theorem waddcarry_zero (b : Bool) : (waddcarry 0#64 0#64 b).2 = cw b := by
  cases b <;> rfl

/-- The frame words a segment writes: `m'` is `m` after stores to the frame words `S`. -/
inductive FrW (SP : BitVec 64) (S : List Int) : AMem → AMem → Prop
  | refl (m : AMem) : FrW SP S m m
  | step (m m' : AMem) (o : Int) (v : BitVec 64) : FrW SP S m m' → o ∈ S →
      FrW SP S m (write64 m' (at' SP o) v)

/-- The frame words `mA4` writes. -/
def scr4 : List Int := [40, 88, 80, 64, -128, 16, 8]

theorem mA4_run (sa : AState) (UP RP X0 X1 X2 X3 C u0 u1 u2 u3 r0 r1 r2 r3 : BitVec 64)
    (h160 : read64 sa.mem (at' (sa.regs "%rsp") 160) = UP)
    (h168 : read64 sa.mem (at' (sa.regs "%rsp") 168) = RP)
    (h24 : read64 sa.mem (at' (sa.regs "%rsp") 24) = X0)
    (h48 : read64 sa.mem (at' (sa.regs "%rsp") 48) = X1)
    (h56 : read64 sa.mem (at' (sa.regs "%rsp") 56) = X2)
    (h72 : read64 sa.mem (at' (sa.regs "%rsp") 72) = X3)
    (h96 : read64 sa.mem (at' (sa.regs "%rsp") 96) = C)
    (hu0 : read64 sa.mem (ix UP X0) = u0) (hu1 : read64 sa.mem (ix UP X1) = u1)
    (hu2 : read64 sa.mem (ix UP X2) = u2) (hu3 : read64 sa.mem (ix UP X3) = u3)
    (hr0 : read64 sa.mem (ix RP X0) = r0) (hr1 : read64 sa.mem (ix RP X1) = r1)
    (hr2 : read64 sa.mem (ix RP X2) = r2) (hr3 : read64 sa.mem (ix RP X3) = r3)
    (hD : ∀ x ∈ [ix UP X0, ix UP X1, ix UP X2, ix UP X3, ix RP X0, ix RP X1, ix RP X2, ix RP X3],
      ∀ o ∈ scr4, Disjoint8 (at' (sa.regs "%rsp") o) x) :
    (runBlockA sa mA4).regs "%rbp" = (amTrip4 u0 u1 u2 u3 r0 r1 r2 r3 (sa.regs "%rdi") C).1
    ∧ (runBlockA sa mA4).regs "%rax" = (amTrip4 u0 u1 u2 u3 r0 r1 r2 r3 (sa.regs "%rdi") C).2.1
    ∧ (runBlockA sa mA4).regs "%r9" = (amTrip4 u0 u1 u2 u3 r0 r1 r2 r3 (sa.regs "%rdi") C).2.2.1
    ∧ (runBlockA sa mA4).regs "%r11"
        = (amTrip4 u0 u1 u2 u3 r0 r1 r2 r3 (sa.regs "%rdi") C).2.2.2.1
    ∧ (runBlockA sa mA4).regs "%rsi"
        = (amTrip4 u0 u1 u2 u3 r0 r1 r2 r3 (sa.regs "%rdi") C).2.2.2.2
    ∧ (∀ r, r ∉ ["%rsi", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15", "%rcx", "%rbp",
        "%rax"] → (runBlockA sa mA4).regs r = sa.regs r)
    ∧ FrW (sa.regs "%rsp") scr4 sa.mem (runBlockA sa mA4).mem := by
  have w : ∀ x ∈ [ix UP X0, ix UP X1, ix UP X2, ix UP X3, ix RP X0, ix RP X1, ix RP X2, ix RP X3],
      ∀ (m : AMem) (o : Int) (v : BitVec 64), o ∈ scr4 →
        read64 (write64 m (at' (sa.regs "%rsp") o) v) x = read64 m x :=
    fun x hx m o v ho => read64_write64_of_disjoint _ _ _ _ (hD x hx o ho)
  have wu1 := w (ix UP X1) (by simp)
  have wu2 := w (ix UP X2) (by simp)
  have wu3 := w (ix UP X3) (by simp)
  have wr1 := w (ix RP X1) (by simp)
  have wr2 := w (ix RP X2) (by simp)
  have wr3 := w (ix RP X3) (by simp)
  simp only [mA4, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_imul, eA_add,
    eA_loadMem, eA_loadMemIdx, eA_storeMem, eA_mulx, eA_bt0, eA_adcx, eA_adcxMem, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte,
    wu1, wu2, wu3, wr1, wr2, wr3, h160, h168, h24, h48, h56, h72, h96]
  all_goals try simp only [hu0, hu1, hu2, hu3, hr0, hr1, hr2, hr3]
  rotate_left 5
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := hr
    by_cases q : r = "%rdx"
    · subst q; simp
    · simp [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q]
  · iterate 11 refine FrW.step _ _ _ _ ?_ (by decide)
    exact FrW.refl _
  all_goals simp only [amTrip4, cfOf, x86_ADCX_eq, x86_MULX_lo_hi, wumul, mulHiW, high_bits,
    Option.getD_some, BitVec.getLsbD_zero, waddcarry_zero]

/-- The tail: the four stores into `rp`, the carry store, the index step, the count step and the
    zero flag of the decremented count. -/
theorem mT4_run (sa : AState) (RP X0 X1 X2 X3 T : BitVec 64)
    (h168 : read64 sa.mem (at' (sa.regs "%rsp") 168) = RP)
    (h24 : read64 sa.mem (at' (sa.regs "%rsp") 24) = X0)
    (h48 : read64 sa.mem (at' (sa.regs "%rsp") 48) = X1)
    (h56 : read64 sa.mem (at' (sa.regs "%rsp") 56) = X2)
    (h72 : read64 sa.mem (at' (sa.regs "%rsp") 72) = X3)
    (h104 : read64 sa.mem (at' (sa.regs "%rsp") 104) = T)
    (hD : ∀ x ∈ [ix RP X0, ix RP X1, ix RP X2, ix RP X3],
      ∀ o ∈ ([168, 24, 48, 56, 72, 104] : List Int), Disjoint8 x (at' (sa.regs "%rsp") o)) :
    (runBlockA sa mT4).mem = write64 (write64 (write64 (write64 (write64 (write64 sa.mem
      (ix RP X0) (sa.regs "%rbp")) (ix RP X1) (sa.regs "%rax")) (ix RP X2) (sa.regs "%r9"))
      (ix RP X3) (sa.regs "%r11")) (at' (sa.regs "%rsp") 96) (sa.regs "%rsi"))
      (at' (sa.regs "%rsp") 104) (T + 1)
    ∧ (runBlockA sa mT4).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r15" → r ≠ "%r8" → (runBlockA sa mT4).regs r = sa.regs r)
    ∧ (runBlockA sa mT4).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0) := by
  have w : ∀ x ∈ [ix RP X0, ix RP X1, ix RP X2, ix RP X3],
      ∀ (m : AMem) (o : Int) (v : BitVec 64), o ∈ ([168, 24, 48, 56, 72, 104] : List Int) →
        read64 (write64 m x v) (at' (sa.regs "%rsp") o) = read64 m (at' (sa.regs "%rsp") o) :=
    fun x hx m o v ho => read64_write64_of_disjoint _ _ _ _ (hD x hx o ho)
  have w0 := w (ix RP X0) (by simp)
  have w1 := w (ix RP X1) (by simp)
  have w2 := w (ix RP X2) (by simp)
  have w3 := w (ix RP X3) (by simp)
  have hsplit : mT4 = mT4.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, mT4, runBlockA_cons, runBlockA_nil, eA_add_imm, eA_sub_imm,
    eA_loadMem, eA_storeMemIdx, eA_storeMem, eA_cmp, eA_cmpMem, upd_apply, String.reduceEq,
    ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte, w0, w1, w2, w3, h168, h24,
      h48, h56, h72, h104]
    rfl
  · simp
  · intro r q1 q2 q3
    simp [q1, q2, q3]
  · simp

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FBytesValue
