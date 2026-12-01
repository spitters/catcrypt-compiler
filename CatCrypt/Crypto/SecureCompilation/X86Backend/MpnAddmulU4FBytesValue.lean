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

/-! ## 3. Separation and the memory invariant -/

/-- The frame words of the function, by offset from the frame base. -/
def amOffs4 : List Int :=
  [-128, -16, -8, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144,
    152, 160, 168]

/-- The frame words the trip may overwrite. -/
def scrOffs4 : List Int := [-128, -16, -8, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88]

/-- The frame words the invariant reads: the carry, the trip index, the saved registers and the
    pointers. -/
def keepOffs4 : List Int := [96, 104, 112, 120, 128, 136, 144, 152, 160, 168]

/-- The `304` bytes of the frame: from `SP - 128` (the red-zone word of the `%rcx` save) to
    `SP + 176` (the entry stack pointer). -/
def InFrB4 (SP x : BitVec 64) : Prop := (x - at' SP (-128)).toNat < 304

/-- **Word-level separation.** The `n` words of `rp` are pairwise disjoint and disjoint from
    the frame words and from the `n` words of `up`; the words of `up` are disjoint from the frame
    words. -/
structure AMSep4 (SP RP UP : BitVec 64) (n : Nat) : Prop where
  rr : ∀ i j, i < n → j < n → i ≠ j →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix RP (BitVec.ofNat 64 j))
  rs : ∀ i, i < n → ∀ o ∈ amOffs4, Disjoint8 (ix RP (BitVec.ofNat 64 i)) (at' SP o)
  ru : ∀ i j, i < n → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix UP (BitVec.ofNat 64 j))
  us : ∀ j, j < n → ∀ o ∈ amOffs4, Disjoint8 (ix UP (BitVec.ofNat 64 j)) (at' SP o)
  bound : n < 2 ^ 64
  fr : ∀ o ∈ amOffs4, ∀ x, InRange8 (at' SP o) x → InFrB4 SP x

/-- **The memory invariant.** The pointer words, the carry `C` at `96`, the trip index `T` at
    `104`, the words `saved`, the `n` words of `up` and the accumulator `R` in the `n` words of
    `rp`. -/
structure AMMem4 (SP RP UP : BitVec 64) (n : Nat) (R U : Nat → BitVec 64) (C T : BitVec 64)
    (saved : List (Int × BitVec 64)) (m : AMem) : Prop where
  rp : read64 m (at' SP 168) = RP
  up : read64 m (at' SP 160) = UP
  cy : read64 m (at' SP 96) = C
  ti : read64 m (at' SP 104) = T
  saved : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2
  upw : ∀ j, j < n → read64 m (ix UP (BitVec.ofNat 64 j)) = U j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

/-- The saved words lie at the callee-saved offsets `112`–`152`. -/
def SavedOK4 (saved : List (Int × BitVec 64)) : Prop :=
  ∀ e ∈ saved, e.1 ∈ ([112, 120, 128, 136, 144, 152] : List Int)

theorem scr_far (m : AMem) (SP w : BitVec 64) (o o' : Int) (ho : o ∈ scrOffs4)
    (ho' : o' ∈ keepOffs4) : read64 (write64 m (at' SP o) w) (at' SP o') = read64 m (at' SP o') := by
  have key : ∀ o ∈ scrOffs4, ∀ o' ∈ keepOffs4,
      8 ≤ (o - o').natAbs ∧ (o - o').natAbs ≤ 2 ^ 64 - 8 := by decide
  exact rd_at_ne _ _ _ _ _ (key o ho o' ho').1 (key o ho o' ho').2

theorem scr_mem {o : Int} (h : o ∈ scrOffs4) : o ∈ amOffs4 := by
  simp only [scrOffs4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- A store to a scratch frame word keeps the invariant. -/
theorem AMMem4.scratch {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP n) (hsv : SavedOK4 saved) {m : AMem}
    (h : AMMem4 SP RP UP n R U C T saved m) (o : Int) (ho : o ∈ scrOffs4) (w : BitVec 64) :
    AMMem4 SP RP UP n R U C T saved (write64 m (at' SP o) w) := by
  have hm := scr_mem ho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scr_far _ _ _ _ _ ho (by decide)]; exact h.rp
  · rw [scr_far _ _ _ _ _ ho (by decide)]; exact h.up
  · rw [scr_far _ _ _ _ _ ho (by decide)]; exact h.cy
  · rw [scr_far _ _ _ _ _ ho (by decide)]; exact h.ti
  · intro e he
    have hk : e.1 ∈ keepOffs4 := by
      have := hsv e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with q | q | q | q | q | q <;> rw [q] <;> decide
    rw [scr_far _ _ _ _ _ ho hk]; exact h.saved e he
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj o hm).symm]
    exact h.upw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o hm).symm]
    exact h.rpw i hi

/-- A store to word `k` of `rp` updates the accumulator at `k`. -/
theorem AMMem4.out {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP n) (hsv : SavedOK4 saved) {m : AMem}
    (h : AMMem4 SP RP UP n R U C T saved m) {k : Nat} (hk : k < n) (w : BitVec 64) :
    AMMem4 SP RP UP n (fun i => if i = k then w else R i) U C T saved
      (write64 m (ix RP (BitVec.ofNat 64 k)) w) := by
  have far : ∀ a ∈ amOffs4, read64 (write64 m (ix RP (BitVec.ofNat 64 k)) w) (at' SP a)
      = read64 m (at' SP a) :=
    fun a ha => read64_write64_of_disjoint _ _ _ _ (hS.rs k hk a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 168 (by decide)]; exact h.rp
  · rw [far 160 (by decide)]; exact h.up
  · rw [far 96 (by decide)]; exact h.cy
  · rw [far 104 (by decide)]; exact h.ti
  · intro e he
    have hk' : e.1 ∈ amOffs4 := by
      have := hsv e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with q | q | q | q | q | q <;> rw [q] <;> decide
    rw [far e.1 hk']; exact h.saved e he
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.ru k j hk hj)]
    exact h.upw j hj
  · intro i hi
    by_cases hik : i = k
    · subst hik; simp [read64_write64_same]
    · rw [read64_write64_of_disjoint _ _ _ _ (hS.rr k i hk hi (Ne.symm hik))]
      simp [hik, h.rpw i hi]

/-- A store to the carry word sets the carry; a store to the index word sets the index. -/
theorem AMMem4.setCT {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP n) (hsv : SavedOK4 saved) {m : AMem}
    (h : AMMem4 SP RP UP n R U C T saved m) (c t : BitVec 64) :
    AMMem4 SP RP UP n R U c t saved (write64 (write64 m (at' SP 96) c) (at' SP 104) t) := by
  refine ⟨?_, ?_, ?_, rd_at_same _ _ _ _, ?_, ?_, ?_⟩
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)]
    exact h.rp
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)]
    exact h.up
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_same]
  · intro e he
    have := hsv e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with q | q | q | q | q | q <;> rw [q] <;>
      rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)] <;>
      rw [← q] <;> exact h.saved e he
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj 104 (by decide)).symm,
      read64_write64_of_disjoint _ _ _ _ (hS.us j hj 96 (by decide)).symm]
    exact h.upw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 104 (by decide)).symm,
      read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 96 (by decide)).symm]
    exact h.rpw i hi

theorem AMMem4.congr {SP RP UP : BitVec 64} {n : Nat} {R R' U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} {m : AMem} (h : AMMem4 SP RP UP n R U C T saved m)
    (hR : ∀ i, i < n → R i = R' i) : AMMem4 SP RP UP n R' U C T saved m :=
  ⟨h.rp, h.up, h.cy, h.ti, h.saved, h.upw, fun i hi => (h.rpw i hi).trans (hR i hi)⟩

/-- Stores to scratch frame words keep the invariant. -/
theorem AMMem4.frw {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP n) (hsv : SavedOK4 saved)
    {S : List Int} (hSs : ∀ o ∈ S, o ∈ scrOffs4) {m m' : AMem} (hw : FrW SP S m m')
    (h : AMMem4 SP RP UP n R U C T saved m) : AMMem4 SP RP UP n R U C T saved m' := by
  induction hw with
  | refl => exact h
  | step m' o v _ ho ih => exact ih.scratch hS hsv o (hSs o ho) v

/-- A frame word that no store of `S` overlaps is read as before. -/
theorem FrW.read {SP : BitVec 64} {S : List Int} {m m' : AMem} (hw : FrW SP S m m') (o' : Int)
    (h : ∀ o ∈ S, 8 ≤ (o - o').natAbs ∧ (o - o').natAbs ≤ 2 ^ 64 - 8) :
    read64 m' (at' SP o') = read64 m (at' SP o') := by
  induction hw with
  | refl => rfl
  | step m' o v _ ho ih => rw [rd_at_ne _ _ _ _ _ (h o ho).1 (h o ho).2]; exact ih

/-- The memory `m'` agrees with `m` outside the frame bytes and the first `n` words of `rp`. -/
def Keeps4 (SP RP : BitVec 64) (n : Nat) (m m' : AMem) : Prop :=
  ∀ x, ¬ InFrB4 SP x → ¬ InOutB RP n x → m' x = m x

theorem Keeps4.refl {SP RP : BitVec 64} {n : Nat} (m : AMem) : Keeps4 SP RP n m m :=
  fun _ _ _ => rfl

theorem Keeps4.trans {SP RP : BitVec 64} {n : Nat} {m m' m'' : AMem} (h : Keeps4 SP RP n m m')
    (h' : Keeps4 SP RP n m' m'') : Keeps4 SP RP n m m'' :=
  fun x a b => (h' x a b).trans (h x a b)

theorem Keeps4.slot {SP RP UP : BitVec 64} {n : Nat} (hS : AMSep4 SP RP UP n)
    {m m' : AMem} (o : Int) (ho : o ∈ amOffs4) (v : BitVec 64) (h : Keeps4 SP RP n m m') :
    Keeps4 SP RP n m (write64 m' (at' SP o) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => a (hS.fr o ho x hr))]; exact h x a b

theorem Keeps4.out {SP RP : BitVec 64} {n : Nat} {m m' : AMem} (p : Nat) (hp : p < n)
    (v : BitVec 64) (h : Keeps4 SP RP n m m') :
    Keeps4 SP RP n m (write64 m' (ix RP (BitVec.ofNat 64 p)) v) := fun x a b => by
  rw [write64_of_not_inRange _ _ _ _ (fun hr => b ⟨p, hp, hr⟩)]; exact h x a b

theorem Keeps4.frw {SP RP UP : BitVec 64} {n : Nat} (hS : AMSep4 SP RP UP n) {S : List Int}
    (hSs : ∀ o ∈ S, o ∈ scrOffs4) {m m' m'' : AMem} (hw : FrW SP S m' m'')
    (h : Keeps4 SP RP n m m') : Keeps4 SP RP n m m'' := by
  induction hw with
  | refl => exact h
  | step m2 o v _ ho ih => exact Keeps4.slot hS o (scr_mem (hSs o ho)) v ih

/-! ## 4. One trip -/

/-- The registers a trip writes. -/
def amTripRegs4 : List String :=
  ["%rsi", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15", "%rcx", "%rbp", "%rax", "%r8"]

/-- The accumulator after a trip: the four limbs written at `4t`…`4t + 3`. -/
def upd4 (R : Nat → BitVec 64) (t : Nat) (w0 w1 w2 w3 : BitVec 64) : Nat → BitVec 64 :=
  fun i => if i = 4 * t + 3 then w3 else if i = 4 * t + 2 then w2 else if i = 4 * t + 1 then w1
    else if i = 4 * t then w0 else R i

/-- The trip's word function at trip `t` of the accumulator `R` and the multiplicand `U`. -/
def q4 (U R : Nat → BitVec 64) (V C : BitVec 64) (t : Nat) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  amTrip4 (U (4 * t)) (U (4 * t + 1)) (U (4 * t + 2)) (U (4 * t + 3))
    (R (4 * t)) (R (4 * t + 1)) (R (4 * t + 2)) (R (4 * t + 3)) V C

/-- **One trip is `amTrip4` on the four limbs.** From a state at the head of trip `t` with
    `4t + 4 ≤ n`, the accumulator `R` in the words of `rp`, the carry limb `C` in the frame word
    `96`, the trip index `t` in the frame word `104` and the multiplier in `%rdi`, `runBlockA` of
    the trip writes the four limbs of `amTrip4` at `4t`…`4t + 3`, its carry limb at `96` and
    `t + 1` at `104`, steps the count, writes no register outside `amTripRegs4`, and sets the zero
    flag exactly when the decremented count is zero. -/
theorem am4_trip {SP RP UP : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP n) (hsv : SavedOK4 saved) (t : Nat)
    (ht : 4 * t + 4 ≤ n) (sa : AState) (hrsp : sa.regs "%rsp" = SP)
    (hM : AMMem4 SP RP UP n R U C (BitVec.ofNat 64 t) saved sa.mem) :
    AMMem4 SP RP UP n
        (upd4 R t (q4 U R (sa.regs "%rdi") C t).1 (q4 U R (sa.regs "%rdi") C t).2.1
          (q4 U R (sa.regs "%rdi") C t).2.2.1 (q4 U R (sa.regs "%rdi") C t).2.2.2.1) U
        (q4 U R (sa.regs "%rdi") C t).2.2.2.2 (BitVec.ofNat 64 (t + 1)) saved
        (runBlockA sa amU4FBody).mem
    ∧ (runBlockA sa amU4FBody).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ∉ amTripRegs4 → (runBlockA sa amU4FBody).regs r = sa.regs r)
    ∧ (runBlockA sa amU4FBody).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0)
    ∧ Keeps4 SP RP n sa.mem (runBlockA sa amU4FBody).mem := by
  have h0 : 4 * t < n := by omega
  have h1 : 4 * t + 1 < n := by omega
  have h2 : 4 * t + 2 < n := by omega
  have h3 : 4 * t + 3 < n := by omega
  rw [amU4FBody_eq]
  simp only [runBlockA_append]
  -- indices
  obtain ⟨iM, fI⟩ := mI4_run sa t (by rw [hrsp]; exact hM.ti)
  generalize hs1 : runBlockA sa mI4 = s1 at iM fI
  rw [hrsp] at iM
  have e1sp : s1.regs "%rsp" = SP :=
    (fI _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrsp
  have e1di : s1.regs "%rdi" = sa.regs "%rdi" :=
    fI _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1r8 : s1.regs "%r8" = sa.regs "%r8" :=
    fI _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have M1 : AMMem4 SP RP UP n R U C (BitVec.ofNat 64 t) saved s1.mem := by
    rw [iM]
    iterate 4 refine AMMem4.scratch hS hsv ?_ _ (by decide) _
    exact hM
  have r24 : read64 s1.mem (at' SP 24) = BitVec.ofNat 64 (4 * t) := by
    rw [iM]; simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte]
  have r48 : read64 s1.mem (at' SP 48) = BitVec.ofNat 64 (4 * t + 1) := by
    rw [iM]; simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte]
  have r56 : read64 s1.mem (at' SP 56) = BitVec.ofNat 64 (4 * t + 2) := by
    rw [iM]; simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte]
  have r72 : read64 s1.mem (at' SP 72) = BitVec.ofNat 64 (4 * t + 3) := by
    rw [iM]; simp (disch := decide) only [rd_at, ↓reduceIte]
  have K1 : Keeps4 SP RP n sa.mem s1.mem := by
    rw [iM]
    iterate 4 refine Keeps4.slot hS _ (by decide) _ ?_
    exact Keeps4.refl _
  -- compute
  obtain ⟨aBp, aAx, a9, a11, aSi, fA, wA⟩ := mA4_run s1 UP RP (BitVec.ofNat 64 (4 * t))
    (BitVec.ofNat 64 (4 * t + 1)) (BitVec.ofNat 64 (4 * t + 2)) (BitVec.ofNat 64 (4 * t + 3)) C (U (4 * t)) (U (4 * t + 1))
    (U (4 * t + 2)) (U (4 * t + 3)) (R (4 * t)) (R (4 * t + 1)) (R (4 * t + 2)) (R (4 * t + 3))
    (by rw [e1sp]; exact M1.up) (by rw [e1sp]; exact M1.rp) (by rw [e1sp]; exact r24)
    (by rw [e1sp]; exact r48) (by rw [e1sp]; exact r56) (by rw [e1sp]; exact r72)
    (by rw [e1sp]; exact M1.cy) (M1.upw _ h0) (M1.upw _ h1) (M1.upw _ h2) (M1.upw _ h3)
    (M1.rpw _ h0) (M1.rpw _ h1) (M1.rpw _ h2) (M1.rpw _ h3)
    (by
      intro x hx o ho
      have hm : o ∈ amOffs4 := scr_mem (by revert ho; decide +revert)
      rw [e1sp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hS.us _ h0 o hm).symm
      · exact (hS.us _ h1 o hm).symm
      · exact (hS.us _ h2 o hm).symm
      · exact (hS.us _ h3 o hm).symm
      · exact (hS.rs _ h0 o hm).symm
      · exact (hS.rs _ h1 o hm).symm
      · exact (hS.rs _ h2 o hm).symm
      · exact (hS.rs _ h3 o hm).symm)
  generalize hs2 : runBlockA s1 mA4 = s2 at aBp aAx a9 a11 aSi fA wA
  rw [e1sp] at wA
  have hscr : ∀ o ∈ scr4, o ∈ scrOffs4 := by decide
  have M2 := M1.frw hS hsv hscr wA
  have K2 := Keeps4.frw hS hscr wA K1
  have e2sp : s2.regs "%rsp" = SP := (fA _ (by decide)).trans e1sp
  have e2r8 : s2.regs "%r8" = sa.regs "%r8" := (fA _ (by decide)).trans e1r8
  have rd2 : ∀ o', o' ∈ ([24, 48, 56, 72, 104] : List Int) →
      read64 s2.mem (at' SP o') = read64 s1.mem (at' SP o') := by
    intro o' ho'
    exact wA.read o' (by revert o'; decide)
  -- tail
  obtain ⟨tm, t8, fT, tz⟩ := mT4_run s2 RP (BitVec.ofNat 64 (4 * t))
    (BitVec.ofNat 64 (4 * t + 1)) (BitVec.ofNat 64 (4 * t + 2)) (BitVec.ofNat 64 (4 * t + 3))
    (BitVec.ofNat 64 t)
    (by rw [e2sp]; exact M2.rp) (by rw [e2sp, rd2 24 (by decide)]; exact r24)
    (by rw [e2sp, rd2 48 (by decide)]; exact r48) (by rw [e2sp, rd2 56 (by decide)]; exact r56)
    (by rw [e2sp, rd2 72 (by decide)]; exact r72) (by rw [e2sp]; exact M2.ti)
    (by
      intro x hx o ho
      have hm : o ∈ amOffs4 := by revert ho; decide +revert
      rw [e2sp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hS.rs _ h0 o hm
      · exact hS.rs _ h1 o hm
      · exact hS.rs _ h2 o hm
      · exact hS.rs _ h3 o hm)
  generalize hs3 : runBlockA s2 mT4 = s3 at tm t8 fT tz
  rw [e2sp] at tm
  rw [e1di] at aBp aAx a9 a11 aSi
  have hq : q4 U R (sa.regs "%rdi") C t
      = (s2.regs "%rbp", s2.regs "%rax", s2.regs "%r9", s2.regs "%r11", s2.regs "%rsi") := by
    rw [aBp, aAx, a9, a11, aSi]; rfl
  rw [hq]
  have e1 : BitVec.ofNat 64 t + 1 = BitVec.ofNat 64 (t + 1) := by simp [BitVec.ofNat_add]
  refine ⟨?_, by rw [t8, e2r8], ?_, by rw [tz, e2r8], ?_⟩
  · rw [tm, e1]
    refine (((((M2.out hS hsv h0 _).out hS hsv h1 _).out hS hsv h2 _).out hS hsv h3 _).setCT hS hsv
      _ _).congr ?_
    intro i hi
    simp only [upd4]
  · intro r hr
    have hr' := hr
    simp only [amTripRegs4, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨q1, q2, q3, q4', q5, q6, q7, q8, q9, q10, q11, q12⟩ := hr'
    rw [fT r q7 q8 q12, fA r (by simp [q1, q2, q3, q4', q5, q6, q7, q8, q9, q10, q11]),
      fI r q1 q2 q3 q4' q5 q8]
  · rw [tm]
    exact Keeps4.slot hS 104 (by decide) _ (Keeps4.slot hS 96 (by decide) _
      (Keeps4.out _ h3 _ (Keeps4.out _ h2 _ (Keeps4.out _ h1 _ (Keeps4.out _ h0 _ K2)))))

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FBytesValue
