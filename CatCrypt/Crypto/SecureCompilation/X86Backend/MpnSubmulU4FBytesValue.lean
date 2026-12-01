/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FShipped
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FBytesValue

@[expose] public section

set_option autoImplicit false

/-!
# The four-limb `submul_1` without the `ADC` rewrite on the address machine

The decoded program `MpnSubmulU4FShipped.smU4FDec` is run on the address machine `aMachine`.
One trip computes, for the limbs `u₀…u₃` of `up` and `r₀…r₃` of `rp` at `4t`…`4t + 3`, the
multiplier `v` (the frame word `8`) and the borrow limb `cy` (the frame word `88`), the word
function `smTrip4`: chain A as in `MpnAddmulU4FBytesValue.amTrip4` (`aⱼ`, top word `hT`), the
complements `~aⱼ`, chain B from the not-borrow seed `1` (`wⱼ = rⱼ + ~aⱼ + kB`), and the borrow
limb `hT + (1 - kB)`. The separation, the frame-store lemmas and `Keeps4` are those of the
`addmul_1` module (the same `176`-byte frame).

## Main results

* `smTrip4_val`: `w + u · v + cy = r + cy' · B⁴` on the four limbs.
* `sm4_trip`: one trip of the decoded loop is `smTrip4` on the four limbs.
* `sm4_halts`: from every entry state with the words separated, the machine halts at the `ret`
  with the fold `sm4Fold` of the entry words in `rp` and its borrow limb in `%rax`.
* `sm4Fold_val`: `value(rp'[0..4k)) + value(up[0..4k)) · v = value(rp[0..4k)) + cy·B^(4k)`.

Elaborating this module takes about 34 s: the segment lemmas execute the 176 instructions of the
trip symbolically with `simp`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FBytesValue

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2BytesValue
  (cfOf cw cw_toNat eA_bt0 eA_adcx)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip
  (upd upd_apply flA ix at' eA_mov_reg eA_mov_imm eA_add eA_add_imm eA_sub eA_sub_imm eA_imul
   eA_mulx eA_xor xor_allOnes eA_cmp eA_cmpMem eA_loadMem eA_loadMemIdx eA_storeMem
   eA_storeMemIdx cmp0_zf rd_at_ne rd_at_same)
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
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU4FBytesValue
  (ofNat_mul_four waddcarry_zero FrW FrW.refl FrW.step FrW.read amOffs4 InFrB4 AMSep4 Keeps4
   Keeps4.refl Keeps4.trans Keeps4.slot Keeps4.out ArrOK4 ArrOK4.slot at'_at'4)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FShipped

/-! ## 1. The word function of a trip -/

/-- The four-limb `submul_1` trip on words: the limbs `(w₀, w₁, w₂, w₃)` and the borrow limb. -/
def smTrip4 (u0 u1 u2 u3 r0 r1 r2 r3 v cy : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let a1 := waddcarry (u0 * v) cy false
  let a2 := waddcarry (u1 * v) (mulHiW u0 v) a1.1
  let a3 := waddcarry (u2 * v) (mulHiW u1 v) a2.1
  let a4 := waddcarry (u3 * v) (mulHiW u2 v) a3.1
  let hT := mulHiW u3 v + cw a4.1
  let b1 := waddcarry r0 (~~~a1.2) true
  let b2 := waddcarry r1 (~~~a2.2) b1.1
  let b3 := waddcarry r2 (~~~a3.2) b2.1
  let b4 := waddcarry r3 (~~~a4.2) b3.1
  (b1.2, b2.2, b3.2, b4.2, hT + (BitVec.ofNat 64 1 - cw b4.1))

theorem one_sub_cw_toNat (b : Bool) : (BitVec.ofNat 64 1 - cw b).toNat = 1 - (cw b).toNat := by
  cases b <;> rfl

/-- **The four-limb `submul_1` trip computes `r - u · v - cy`.** -/
theorem smTrip4_val (u0 u1 u2 u3 r0 r1 r2 r3 v cy : BitVec 64) :
    let q := smTrip4 u0 u1 u2 u3 r0 r1 r2 r3 v cy
    q.1.toNat + q.2.1.toNat * 2 ^ 64 + q.2.2.1.toNat * (2 ^ 64) ^ 2
        + q.2.2.2.1.toNat * (2 ^ 64) ^ 3
        + (u0.toNat + u1.toNat * 2 ^ 64 + u2.toNat * (2 ^ 64) ^ 2 + u3.toNat * (2 ^ 64) ^ 3)
          * v.toNat + cy.toNat
      = r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * (2 ^ 64) ^ 2 + r3.toNat * (2 ^ 64) ^ 3
        + q.2.2.2.2.toNat * (2 ^ 64) ^ 4 := by
  intro q
  simp only [q, smTrip4]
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
  have b1 := waddcarry_val r0 (~~~A1.2) true
  generalize hB1 : waddcarry r0 (~~~A1.2) true = B1 at *
  have b2 := waddcarry_val r1 (~~~A2.2) B1.1
  generalize hB2 : waddcarry r1 (~~~A2.2) B1.1 = B2 at *
  have b3 := waddcarry_val r2 (~~~A3.2) B2.1
  generalize hB3 : waddcarry r2 (~~~A3.2) B2.1 = B3 at *
  have b4 := waddcarry_val r3 (~~~A4.2) B3.1
  generalize hB4 : waddcarry r3 (~~~A4.2) B3.1 = B4 at *
  have hT := add_cw_toNat (mulHiW u3 v) A4.1
    (by have := cw_le A4.1; have := mulHiW_le u3 v; omega)
  have c0 : (cw false).toNat = 0 := rfl
  have c1 : (cw true).toNat = 1 := rfl
  rw [c0] at a1
  rw [c1] at b1
  have n1 : (~~~A1.2).toNat + A1.2.toNat = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_not]; have := A1.2.isLt; omega
  have n2 : (~~~A2.2).toNat + A2.2.toNat = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_not]; have := A2.2.isLt; omega
  have n3 : (~~~A3.2).toNat + A3.2.toNat = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_not]; have := A3.2.isLt; omega
  have n4 : (~~~A4.2).toNat + A4.2.toNat = 2 ^ 64 - 1 := by
    rw [BitVec.toNat_not]; have := A4.2.isLt; omega
  generalize (~~~A1.2).toNat = N1 at *
  generalize (~~~A2.2).toNat = N2 at *
  generalize (~~~A3.2).toNat = N3 at *
  generalize (~~~A4.2).toNat = N4 at *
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
  have ht0 := A1.2.isLt
  have ht1 := A2.2.isLt
  have ht2 := A3.2.isLt
  have ht3 := A4.2.isLt
  have kb := cw_le B4.1
  have kb1 := cw_le B1.1
  have kb2 := cw_le B2.1
  have kb3 := cw_le B3.1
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
  have h1 := one_sub_cw_toNat B4.1
  have hk : (1 - (cw B4.1).toNat) + (cw B4.1).toNat = 1 := by omega
  generalize 1 - (cw B4.1).toNat = K at *
  have htop : (mulHiW u3 v + cw A4.1).toNat + (BitVec.ofNat 64 1 - cw B4.1).toNat < 2 ^ 64 := by
    rw [hT, h1]; norm_num at *; omega
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt htop, hT, h1]
  norm_num at *
  omega

/-! ## 2. The segments of the trip -/

/-- The indices `4t + j` into the frame words `24`, `40`, `56`, `72` (indices `23`–`42`). -/
def sI4 : List (JInstr 64) :=
  [ .mov "%rsi" (.imm 4)
  , .loadMem "%r9" "%rsp" 104
  , .imul "%r9" (.reg "%rsi")
  , .mov "%r15" (.reg "%r9")
  , .storeMem "%rsp" 24 (.reg "%r15")
  , .mov "%r9" (.imm 1)
  , .loadMem "%r10" "%rsp" 24
  , .add "%r10" (.reg "%r9")
  , .mov "%r15" (.reg "%r10")
  , .storeMem "%rsp" 40 (.reg "%r15")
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

/-- The loads, the four products, chain A, the complements and chain B (indices `43`–`177`). -/
def sA4 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 160
  , .loadMem "%r15" "%rsp" 24
  , .loadMemIdx "%r12" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 24
  , .loadMemIdx "%r15" "%r14" "%r15" 8
  , .storeMem "%rsp" 48 (.reg "%r15")
  , .loadMem "%r14" "%rsp" 160
  , .loadMem "%r15" "%rsp" 40
  , .loadMemIdx "%rbp" "%r14" "%r15" 8
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 40
  , .loadMemIdx "%r15" "%r14" "%r15" 8
  , .storeMem "%rsp" 96 (.reg "%r15")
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
  , .loadMem "%r15" "%rsp" 8
  , .imul "%r10" (.reg "%r15")
  , .mov "%r13" (.reg "%r10")
  , .mov "%r15" (.reg "%rdx")
  , .mov "%rdx" (.reg "%r12")
  , .loadMem "%r14" "%rsp" 8
  , .storeMem "%rsp" (-128) (.reg "%rcx")
  , .mulx "%r10" "%rcx" (.reg "%rdx") (.reg "%r14")
  , .loadMem "%rcx" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15")
  , .mov "%r12" (.reg "%r10")
  , .mov "%r10" (.reg "%rbp")
  , .loadMem "%r15" "%rsp" 8
  , .imul "%r10" (.reg "%r15")
  , .mov "%r9" (.reg "%r10")
  , .mov "%r15" (.reg "%rdx")
  , .mov "%rdx" (.reg "%rbp")
  , .loadMem "%r14" "%rsp" 8
  , .storeMem "%rsp" (-128) (.reg "%rcx")
  , .mulx "%r10" "%rcx" (.reg "%rdx") (.reg "%r14")
  , .loadMem "%rcx" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15")
  , .mov "%rbp" (.reg "%r10")
  , .mov "%r10" (.reg "%rax")
  , .loadMem "%r15" "%rsp" 8
  , .imul "%r10" (.reg "%r15")
  , .mov "%rcx" (.reg "%r10")
  , .mov "%r15" (.reg "%rdx")
  , .mov "%rdx" (.reg "%rax")
  , .loadMem "%r14" "%rsp" 8
  , .storeMem "%rsp" (-128) (.reg "%rcx")
  , .mulx "%r10" "%rcx" (.reg "%rdx") (.reg "%r14")
  , .loadMem "%rcx" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15")
  , .mov "%rax" (.reg "%r10")
  , .mov "%r10" (.reg "%r11")
  , .loadMem "%r15" "%rsp" 8
  , .imul "%r10" (.reg "%r15")
  , .mov "%rsi" (.reg "%r10")
  , .mov "%r15" (.reg "%rdx")
  , .mov "%rdx" (.reg "%r11")
  , .loadMem "%r14" "%rsp" 8
  , .storeMem "%rsp" (-128) (.reg "%rcx")
  , .mulx "%r10" "%rcx" (.reg "%rdx") (.reg "%r14")
  , .loadMem "%rcx" "%rsp" (-128)
  , .mov "%rdx" (.reg "%r15")
  , .mov "%r11" (.reg "%r10")
  , .mov "%r10" (.imm 0)
  , .bt "%r10" (.imm 0)
  , .storeMem "%rsp" (-128) (.reg "%rax")
  , .mov "%rax" (.reg "%r13")
  , .adcxMem "%rax" "%rsp" 88
  , .storeMem "%rsp" 16 (.reg "%rax")
  , .loadMem "%rax" "%rsp" (-128)
  , .mov "%r10" (.reg "%r9")
  , .adcx "%r10" (.reg "%r12")
  , .mov "%rdi" (.reg "%rcx")
  , .adcx "%rdi" (.reg "%rbp")
  , .mov "%rcx" (.reg "%rsi")
  , .adcx "%rcx" (.reg "%rax")
  , .mov "%rax" (.imm 0)
  , .mov "%rsi" (.reg "%rax")
  , .adcx "%rsi" (.reg "%rax")
  , .mov "%rax" (.reg "%r11")
  , .add "%rax" (.reg "%rsi")
  , .mov "%rsi" (.reg "%rax")
  , .mov "%rax" (.imm 18446744073709551615)
  , .loadMem "%rbp" "%rsp" 16
  , .xor_ "%rbp" (.reg "%rax")
  , .mov "%rax" (.reg "%rbp")
  , .mov "%rbp" (.imm 18446744073709551615)
  , .mov "%r9" (.reg "%r10")
  , .xor_ "%r9" (.reg "%rbp")
  , .mov "%rbp" (.reg "%r9")
  , .mov "%r9" (.imm 18446744073709551615)
  , .mov "%r10" (.reg "%rdi")
  , .xor_ "%r10" (.reg "%r9")
  , .mov "%rdi" (.reg "%r10")
  , .mov "%r9" (.imm 18446744073709551615)
  , .mov "%r10" (.reg "%rcx")
  , .xor_ "%r10" (.reg "%r9")
  , .mov "%rcx" (.reg "%r10")
  , .mov "%r9" (.imm 1)
  , .mov "%r10" (.imm 18446744073709551615)
  , .mov "%r11" (.imm 0)
  , .mov "%r12" (.reg "%r9")
  , .bt "%r11" (.imm 0)
  , .adcx "%r12" (.reg "%r10")
  , .loadMem "%r9" "%rsp" 48
  , .adcx "%r9" (.reg "%rax")
  , .loadMem "%rax" "%rsp" 96
  , .adcx "%rax" (.reg "%rbp")
  , .loadMem "%rbp" "%rsp" 80
  , .adcx "%rbp" (.reg "%rdi")
  , .loadMem "%rdi" "%rsp" 64
  , .adcx "%rdi" (.reg "%rcx")
  , .mov "%rcx" (.imm 0)
  , .mov "%r10" (.reg "%rcx")
  , .adcx "%r10" (.reg "%rcx")
  , .mov "%rcx" (.imm 1)
  , .mov "%r11" (.reg "%rcx")
  , .sub "%r11" (.reg "%r10")
  , .mov "%rcx" (.reg "%r11")
  , .mov "%r10" (.reg "%rsi")
  , .add "%r10" (.reg "%rcx")
  , .mov "%rcx" (.reg "%r10") ]

/-- The four stores, the borrow and index steps, the count step and the compares (indices `178`–`198`). -/
def sT4 : List (JInstr 64) :=
  [ .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 24
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%r9")
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 40
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%rax")
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 56
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%rbp")
  , .loadMem "%r14" "%rsp" 168
  , .loadMem "%r15" "%rsp" 72
  , .storeMemIdx "%r14" "%r15" 8 (.reg "%rdi")
  , .storeMem "%rsp" 88 (.reg "%rcx")
  , .loadMem "%r15" "%rsp" 104
  , .add "%r15" (.imm 1)
  , .storeMem "%rsp" 104 (.reg "%r15")
  , .sub "%r8" (.imm 1)
  , .cmpMem "%r8" "%rsp" 32
  , .cmpMem "%r8" "%rsp" 8
  , .cmp "%r8" (.reg "%rbx")
  , .cmp "%r8" (.imm 0) ]

theorem smU4FBody_eq : smU4FBody = sI4 ++ sA4 ++ sT4 := by
  kernel_rfl

theorem sI4_run (sa : AState) (t : Nat)
    (h104 : read64 sa.mem (at' (sa.regs "%rsp") 104) = BitVec.ofNat 64 t) :
    (runBlockA sa sI4).mem = write64 (write64 (write64 (write64 sa.mem
      (at' (sa.regs "%rsp") 24) (BitVec.ofNat 64 (4 * t))) (at' (sa.regs "%rsp") 40)
      (BitVec.ofNat 64 (4 * t + 1))) (at' (sa.regs "%rsp") 56) (BitVec.ofNat 64 (4 * t + 2)))
      (at' (sa.regs "%rsp") 72) (BitVec.ofNat 64 (4 * t + 3))
    ∧ (∀ r, r ≠ "%rsi" → r ≠ "%r9" → r ≠ "%r10" → r ≠ "%r11" → r ≠ "%r12" → r ≠ "%r15" →
        (runBlockA sa sI4).regs r = sa.regs r) := by
  simp only [sI4, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_imul, eA_add,
    eA_loadMem, eA_storeMem, upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte, h104, ofNat_mul_four]
    simp only [BitVec.ofNat_add]
  · intro r h1 h2 h3 h4 h5 h6
    simp [h1, h2, h3, h4, h5, h6]

/-- The frame words `sA4` writes. -/
def scrS4 : List Int := [48, 96, 80, 64, -128, 16]

/-- The not-borrow seed: `adcx` of `1` and `2^64 - 1` at carry-in `0` carries. -/
theorem seed1_carry :
    (waddcarry (BitVec.ofNat 64 1) (BitVec.ofNat 64 18446744073709551615) false).1 = true := by
  rfl

theorem sA4_run (sa : AState) (UP RP X0 X1 X2 X3 V C u0 u1 u2 u3 r0 r1 r2 r3 : BitVec 64)
    (h160 : read64 sa.mem (at' (sa.regs "%rsp") 160) = UP)
    (h168 : read64 sa.mem (at' (sa.regs "%rsp") 168) = RP)
    (h24 : read64 sa.mem (at' (sa.regs "%rsp") 24) = X0)
    (h40 : read64 sa.mem (at' (sa.regs "%rsp") 40) = X1)
    (h56 : read64 sa.mem (at' (sa.regs "%rsp") 56) = X2)
    (h72 : read64 sa.mem (at' (sa.regs "%rsp") 72) = X3)
    (h8 : read64 sa.mem (at' (sa.regs "%rsp") 8) = V)
    (h88 : read64 sa.mem (at' (sa.regs "%rsp") 88) = C)
    (hu0 : read64 sa.mem (ix UP X0) = u0) (hu1 : read64 sa.mem (ix UP X1) = u1)
    (hu2 : read64 sa.mem (ix UP X2) = u2) (hu3 : read64 sa.mem (ix UP X3) = u3)
    (hr0 : read64 sa.mem (ix RP X0) = r0) (hr1 : read64 sa.mem (ix RP X1) = r1)
    (hr2 : read64 sa.mem (ix RP X2) = r2) (hr3 : read64 sa.mem (ix RP X3) = r3)
    (hD : ∀ x ∈ [ix UP X0, ix UP X1, ix UP X2, ix UP X3, ix RP X0, ix RP X1, ix RP X2, ix RP X3],
      ∀ o ∈ scrS4, Disjoint8 (at' (sa.regs "%rsp") o) x) :
    (runBlockA sa sA4).regs "%r9" = (smTrip4 u0 u1 u2 u3 r0 r1 r2 r3 V C).1
    ∧ (runBlockA sa sA4).regs "%rax" = (smTrip4 u0 u1 u2 u3 r0 r1 r2 r3 V C).2.1
    ∧ (runBlockA sa sA4).regs "%rbp" = (smTrip4 u0 u1 u2 u3 r0 r1 r2 r3 V C).2.2.1
    ∧ (runBlockA sa sA4).regs "%rdi" = (smTrip4 u0 u1 u2 u3 r0 r1 r2 r3 V C).2.2.2.1
    ∧ (runBlockA sa sA4).regs "%rcx" = (smTrip4 u0 u1 u2 u3 r0 r1 r2 r3 V C).2.2.2.2
    ∧ (∀ r, r ∉ ["%rsi", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15", "%rcx", "%rbp",
        "%rax", "%rdi"] → (runBlockA sa sA4).regs r = sa.regs r)
    ∧ FrW (sa.regs "%rsp") scrS4 sa.mem (runBlockA sa sA4).mem := by
  have w : ∀ x ∈ [ix UP X0, ix UP X1, ix UP X2, ix UP X3, ix RP X0, ix RP X1, ix RP X2, ix RP X3],
      ∀ (m : AMem) (o : Int) (v : BitVec 64), o ∈ scrS4 →
        read64 (write64 m (at' (sa.regs "%rsp") o) v) x = read64 m x :=
    fun x hx m o v ho => read64_write64_of_disjoint _ _ _ _ (hD x hx o ho)
  have wu1 := w (ix UP X1) (by simp)
  have wu2 := w (ix UP X2) (by simp)
  have wu3 := w (ix UP X3) (by simp)
  have wr1 := w (ix RP X1) (by simp)
  have wr2 := w (ix RP X2) (by simp)
  have wr3 := w (ix RP X3) (by simp)
  simp only [sA4, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_mov_imm, eA_imul, eA_add, eA_sub,
    eA_xor, eA_loadMem, eA_loadMemIdx, eA_storeMem, eA_mulx, eA_bt0, eA_adcx, eA_adcxMem,
    upd_apply, String.reduceEq, ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte,
    wu1, wu2, wu3, wr1, wr2, wr3, h160, h168, h24, h40, h56, h72, h8, h88]
  all_goals try simp only [hu0, hu1, hu2, hu3, hr0, hr1, hr2, hr3]
  rotate_left 5
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩ := hr
    by_cases q : r = "%rdx"
    · subst q; simp
    · simp [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q]
  · iterate 10 refine FrW.step _ _ _ _ ?_ (by decide)
    exact FrW.refl _
  all_goals simp only [smTrip4, cfOf, x86_ADCX_eq, x86_MULX_lo_hi, wumul, mulHiW, high_bits,
    Option.getD_some, BitVec.getLsbD_zero, waddcarry_zero, xor_allOnes, seed1_carry]

/-- The tail: the four stores into `rp`, the borrow store, the index step, the count step and the
    zero flag of the decremented count. -/
theorem sT4_run (sa : AState) (RP X0 X1 X2 X3 T : BitVec 64)
    (h168 : read64 sa.mem (at' (sa.regs "%rsp") 168) = RP)
    (h24 : read64 sa.mem (at' (sa.regs "%rsp") 24) = X0)
    (h40 : read64 sa.mem (at' (sa.regs "%rsp") 40) = X1)
    (h56 : read64 sa.mem (at' (sa.regs "%rsp") 56) = X2)
    (h72 : read64 sa.mem (at' (sa.regs "%rsp") 72) = X3)
    (h104 : read64 sa.mem (at' (sa.regs "%rsp") 104) = T)
    (hD : ∀ x ∈ [ix RP X0, ix RP X1, ix RP X2, ix RP X3],
      ∀ o ∈ ([168, 24, 40, 56, 72, 104] : List Int), Disjoint8 x (at' (sa.regs "%rsp") o)) :
    (runBlockA sa sT4).mem = write64 (write64 (write64 (write64 (write64 (write64 sa.mem
      (ix RP X0) (sa.regs "%r9")) (ix RP X1) (sa.regs "%rax")) (ix RP X2) (sa.regs "%rbp"))
      (ix RP X3) (sa.regs "%rdi")) (at' (sa.regs "%rsp") 88) (sa.regs "%rcx"))
      (at' (sa.regs "%rsp") 104) (T + 1)
    ∧ (runBlockA sa sT4).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ≠ "%r14" → r ≠ "%r15" → r ≠ "%r8" → (runBlockA sa sT4).regs r = sa.regs r)
    ∧ (runBlockA sa sT4).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0) := by
  have w : ∀ x ∈ [ix RP X0, ix RP X1, ix RP X2, ix RP X3],
      ∀ (m : AMem) (o : Int) (v : BitVec 64), o ∈ ([168, 24, 40, 56, 72, 104] : List Int) →
        read64 (write64 m x v) (at' (sa.regs "%rsp") o) = read64 m (at' (sa.regs "%rsp") o) :=
    fun x hx m o v ho => read64_write64_of_disjoint _ _ _ _ (hD x hx o ho)
  have w0 := w (ix RP X0) (by simp)
  have w1 := w (ix RP X1) (by simp)
  have w2 := w (ix RP X2) (by simp)
  have w3 := w (ix RP X3) (by simp)
  have hsplit : sT4 = sT4.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
  rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil, cmp0_zf]
  simp only [List.dropLast, sT4, runBlockA_cons, runBlockA_nil, eA_add_imm, eA_sub_imm,
    eA_loadMem, eA_storeMemIdx, eA_storeMem, eA_cmp, eA_cmpMem, upd_apply, String.reduceEq,
    ↓reduceIte]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte, w0, w1, w2, w3, h168, h24,
      h40, h56, h72, h104]
    rfl
  · simp
  · intro r q1 q2 q3
    simp [q1, q2, q3]
  · simp

/-! ## 3. The memory invariant -/

/-- The frame words the trip may overwrite. -/
def scrOffsS : List Int := [-128, -16, -8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 96]

/-- The frame words the invariant reads: the multiplier, the borrow, the trip index, the saved
    registers and the pointers. -/
def keepOffsS : List Int := [8, 88, 104, 112, 120, 128, 136, 144, 152, 160, 168]

/-- **The memory invariant.** The pointer words, the multiplier `V` at `8`, the borrow `C` at
    `88`, the trip index `T` at `104`, the words `saved`, the `n` words of `up` and the
    accumulator `R` in the `n` words of `rp`. -/
structure SMMem4 (SP RP UP V : BitVec 64) (n : Nat) (R U : Nat → BitVec 64) (C T : BitVec 64)
    (saved : List (Int × BitVec 64)) (m : AMem) : Prop where
  rp : read64 m (at' SP 168) = RP
  up : read64 m (at' SP 160) = UP
  v : read64 m (at' SP 8) = V
  cy : read64 m (at' SP 88) = C
  ti : read64 m (at' SP 104) = T
  saved : ∀ e ∈ saved, read64 m (at' SP e.1) = e.2
  upw : ∀ j, j < n → read64 m (ix UP (BitVec.ofNat 64 j)) = U j
  rpw : ∀ i, i < n → read64 m (ix RP (BitVec.ofNat 64 i)) = R i

/-- The saved words lie at the callee-saved offsets `112`–`152`. -/
def SavedOKS (saved : List (Int × BitVec 64)) : Prop :=
  ∀ e ∈ saved, e.1 ∈ ([112, 120, 128, 136, 144, 152] : List Int)

theorem scrS_far (m : AMem) (SP w : BitVec 64) (o o' : Int) (ho : o ∈ scrOffsS)
    (ho' : o' ∈ keepOffsS) : read64 (write64 m (at' SP o) w) (at' SP o') = read64 m (at' SP o') := by
  have key : ∀ o ∈ scrOffsS, ∀ o' ∈ keepOffsS,
      8 ≤ (o - o').natAbs ∧ (o - o').natAbs ≤ 2 ^ 64 - 8 := by decide
  exact rd_at_ne _ _ _ _ _ (key o ho o' ho').1 (key o ho o' ho').2

theorem scrS_mem {o : Int} (h : o ∈ scrOffsS) : o ∈ amOffs4 := by
  simp only [scrOffsS, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem savedS_keep {saved : List (Int × BitVec 64)} (hsv : SavedOKS saved) :
    ∀ e ∈ saved, e.1 ∈ keepOffsS := by
  intro e he
  have := hsv e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with q | q | q | q | q | q <;> rw [q] <;> decide

/-- A store to a scratch frame word keeps the invariant. -/
theorem SMMem4.scratch {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP n)
    (hsv : SavedOKS saved) {m : AMem} (h : SMMem4 SP RP UP V n R U C T saved m) (o : Int)
    (ho : o ∈ scrOffsS) (w : BitVec 64) :
    SMMem4 SP RP UP V n R U C T saved (write64 m (at' SP o) w) := by
  have hm := scrS_mem ho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrS_far _ _ _ _ _ ho (by decide)]; exact h.rp
  · rw [scrS_far _ _ _ _ _ ho (by decide)]; exact h.up
  · rw [scrS_far _ _ _ _ _ ho (by decide)]; exact h.v
  · rw [scrS_far _ _ _ _ _ ho (by decide)]; exact h.cy
  · rw [scrS_far _ _ _ _ _ ho (by decide)]; exact h.ti
  · intro e he
    rw [scrS_far _ _ _ _ _ ho (savedS_keep hsv e he)]; exact h.saved e he
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj o hm).symm]
    exact h.upw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi o hm).symm]
    exact h.rpw i hi

/-- A store to word `k` of `rp` updates the accumulator at `k`. -/
theorem SMMem4.out {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP n) (hsv : SavedOKS saved) {m : AMem}
    (h : SMMem4 SP RP UP V n R U C T saved m) {k : Nat} (hk : k < n) (w : BitVec 64) :
    SMMem4 SP RP UP V n (fun i => if i = k then w else R i) U C T saved
      (write64 m (ix RP (BitVec.ofNat 64 k)) w) := by
  have far : ∀ a ∈ amOffs4, read64 (write64 m (ix RP (BitVec.ofNat 64 k)) w) (at' SP a)
      = read64 m (at' SP a) :=
    fun a ha => read64_write64_of_disjoint _ _ _ _ (hS.rs k hk a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [far 168 (by decide)]; exact h.rp
  · rw [far 160 (by decide)]; exact h.up
  · rw [far 8 (by decide)]; exact h.v
  · rw [far 88 (by decide)]; exact h.cy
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

/-- A store to the borrow word sets the borrow; a store to the index word sets the index. -/
theorem SMMem4.setCT {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP n)
    (hsv : SavedOKS saved) {m : AMem} (h : SMMem4 SP RP UP V n R U C T saved m) (c t : BitVec 64) :
    SMMem4 SP RP UP V n R U c t saved (write64 (write64 m (at' SP 88) c) (at' SP 104) t) := by
  refine ⟨?_, ?_, ?_, ?_, rd_at_same _ _ _ _, ?_, ?_, ?_⟩
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)]
    exact h.rp
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)]
    exact h.up
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)]
    exact h.v
  · rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_same]
  · intro e he
    have := hsv e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with q | q | q | q | q | q <;> rw [q] <;>
      rw [rd_at_ne _ _ _ _ _ (by decide) (by decide), rd_at_ne _ _ _ _ _ (by decide) (by decide)] <;>
      rw [← q] <;> exact h.saved e he
  · intro j hj
    rw [read64_write64_of_disjoint _ _ _ _ (hS.us j hj 104 (by decide)).symm,
      read64_write64_of_disjoint _ _ _ _ (hS.us j hj 88 (by decide)).symm]
    exact h.upw j hj
  · intro i hi
    rw [read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 104 (by decide)).symm,
      read64_write64_of_disjoint _ _ _ _ (hS.rs i hi 88 (by decide)).symm]
    exact h.rpw i hi

theorem SMMem4.congr {SP RP UP V : BitVec 64} {n : Nat} {R R' U : Nat → BitVec 64}
    {C T : BitVec 64} {saved : List (Int × BitVec 64)} {m : AMem}
    (h : SMMem4 SP RP UP V n R U C T saved m) (hR : ∀ i, i < n → R i = R' i) :
    SMMem4 SP RP UP V n R' U C T saved m :=
  ⟨h.rp, h.up, h.v, h.cy, h.ti, h.saved, h.upw, fun i hi => (h.rpw i hi).trans (hR i hi)⟩

/-- Stores to scratch frame words keep the invariant. -/
theorem SMMem4.frw {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C T : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP n) (hsv : SavedOKS saved)
    {S : List Int} (hSs : ∀ o ∈ S, o ∈ scrOffsS) {m m' : AMem} (hw : FrW SP S m m')
    (h : SMMem4 SP RP UP V n R U C T saved m) : SMMem4 SP RP UP V n R U C T saved m' := by
  induction hw with
  | refl => exact h
  | step m' o v _ ho ih => exact ih.scratch hS hsv o (hSs o ho) v

theorem keeps4_frw {SP RP UP : BitVec 64} {n : Nat} (hS : AMSep4 SP RP UP n) {S : List Int}
    (hSs : ∀ o ∈ S, o ∈ amOffs4) {m m' m'' : AMem} (hw : FrW SP S m' m'')
    (h : Keeps4 SP RP n m m') : Keeps4 SP RP n m m'' := by
  induction hw with
  | refl => exact h
  | step m2 o v _ ho ih => exact Keeps4.slot hS o (hSs o ho) v ih

/-! ## 4. One trip -/

/-- The registers a trip writes. -/
def smTripRegs4 : List String :=
  ["%rsi", "%r9", "%r10", "%r11", "%r12", "%r13", "%r14", "%r15", "%rcx", "%rbp", "%rax", "%rdi",
    "%r8"]

/-- The accumulator after a trip: the four limbs written at `4t`…`4t + 3`. -/
def upd4 (R : Nat → BitVec 64) (t : Nat) (w0 w1 w2 w3 : BitVec 64) : Nat → BitVec 64 :=
  fun i => if i = 4 * t + 3 then w3 else if i = 4 * t + 2 then w2 else if i = 4 * t + 1 then w1
    else if i = 4 * t then w0 else R i

/-- The trip's word function at trip `t` of the accumulator `R` and the multiplicand `U`. -/
def sq4 (U R : Nat → BitVec 64) (V C : BitVec 64) (t : Nat) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  smTrip4 (U (4 * t)) (U (4 * t + 1)) (U (4 * t + 2)) (U (4 * t + 3))
    (R (4 * t)) (R (4 * t + 1)) (R (4 * t + 2)) (R (4 * t + 3)) V C

/-- **One trip is `smTrip4` on the four limbs.** From a state at the head of trip `t` with
    `4t + 4 ≤ n`, the accumulator `R` in the words of `rp`, the multiplier `V` in the frame word
    `8`, the borrow limb `C` in the frame word `88` and the trip index `t` in the frame word
    `104`, `runBlockA` of the trip writes the four limbs of `smTrip4` at `4t`…`4t + 3`, its borrow
    limb at `88` and `t + 1` at `104`, steps the count, writes no register outside
    `smTripRegs4`, and sets the zero flag exactly when the decremented count is zero. -/
theorem sm4_trip {SP RP UP V : BitVec 64} {n : Nat} {R U : Nat → BitVec 64} {C : BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP n) (hsv : SavedOKS saved) (t : Nat)
    (ht : 4 * t + 4 ≤ n) (sa : AState) (hrsp : sa.regs "%rsp" = SP)
    (hM : SMMem4 SP RP UP V n R U C (BitVec.ofNat 64 t) saved sa.mem) :
    SMMem4 SP RP UP V n
        (upd4 R t (sq4 U R V C t).1 (sq4 U R V C t).2.1 (sq4 U R V C t).2.2.1
          (sq4 U R V C t).2.2.2.1) U
        (sq4 U R V C t).2.2.2.2 (BitVec.ofNat 64 (t + 1)) saved (runBlockA sa smU4FBody).mem
    ∧ (runBlockA sa smU4FBody).regs "%r8" = sa.regs "%r8" - 1
    ∧ (∀ r, r ∉ smTripRegs4 → (runBlockA sa smU4FBody).regs r = sa.regs r)
    ∧ (runBlockA sa smU4FBody).view.flagB (·.zf) = decide (sa.regs "%r8" - 1 = 0)
    ∧ Keeps4 SP RP n sa.mem (runBlockA sa smU4FBody).mem := by
  have h0 : 4 * t < n := by omega
  have h1 : 4 * t + 1 < n := by omega
  have h2 : 4 * t + 2 < n := by omega
  have h3 : 4 * t + 3 < n := by omega
  rw [smU4FBody_eq]
  simp only [runBlockA_append]
  -- indices
  obtain ⟨iM, fI⟩ := sI4_run sa t (by rw [hrsp]; exact hM.ti)
  generalize hs1 : runBlockA sa sI4 = s1 at iM fI
  rw [hrsp] at iM
  have e1sp : s1.regs "%rsp" = SP :=
    (fI _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hrsp
  have e1r8 : s1.regs "%r8" = sa.regs "%r8" :=
    fI _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have M1 : SMMem4 SP RP UP V n R U C (BitVec.ofNat 64 t) saved s1.mem := by
    rw [iM]
    iterate 4 refine SMMem4.scratch hS hsv ?_ _ (by decide) _
    exact hM
  have r24 : read64 s1.mem (at' SP 24) = BitVec.ofNat 64 (4 * t) := by
    rw [iM]; simp (disch := decide) only [rd_at, Int.reduceEq, ↓reduceIte]
  have r40 : read64 s1.mem (at' SP 40) = BitVec.ofNat 64 (4 * t + 1) := by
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
  obtain ⟨a9, aAx, aBp, aDi, aCx, fA, wA⟩ := sA4_run s1 UP RP (BitVec.ofNat 64 (4 * t))
    (BitVec.ofNat 64 (4 * t + 1)) (BitVec.ofNat 64 (4 * t + 2)) (BitVec.ofNat 64 (4 * t + 3)) V C
    (U (4 * t)) (U (4 * t + 1)) (U (4 * t + 2)) (U (4 * t + 3))
    (R (4 * t)) (R (4 * t + 1)) (R (4 * t + 2)) (R (4 * t + 3))
    (by rw [e1sp]; exact M1.up) (by rw [e1sp]; exact M1.rp) (by rw [e1sp]; exact r24)
    (by rw [e1sp]; exact r40) (by rw [e1sp]; exact r56) (by rw [e1sp]; exact r72)
    (by rw [e1sp]; exact M1.v) (by rw [e1sp]; exact M1.cy)
    (M1.upw _ h0) (M1.upw _ h1) (M1.upw _ h2) (M1.upw _ h3)
    (M1.rpw _ h0) (M1.rpw _ h1) (M1.rpw _ h2) (M1.rpw _ h3)
    (by
      intro x hx o ho
      have hm : o ∈ amOffs4 := by revert ho; decide +revert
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
  generalize hs2 : runBlockA s1 sA4 = s2 at a9 aAx aBp aDi aCx fA wA
  rw [e1sp] at wA
  have hscr : ∀ o ∈ scrS4, o ∈ scrOffsS := by decide
  have M2 := M1.frw hS hsv hscr wA
  have K2 := keeps4_frw hS (fun o ho => scrS_mem (hscr o ho)) wA K1
  have e2sp : s2.regs "%rsp" = SP := (fA _ (by decide)).trans e1sp
  have e2r8 : s2.regs "%r8" = sa.regs "%r8" := (fA _ (by decide)).trans e1r8
  have rd2 : ∀ o', o' ∈ ([24, 40, 56, 72] : List Int) →
      read64 s2.mem (at' SP o') = read64 s1.mem (at' SP o') := by
    intro o' ho'
    exact wA.read o' (by revert o'; decide)
  -- tail
  obtain ⟨tm, t8, fT, tz⟩ := sT4_run s2 RP (BitVec.ofNat 64 (4 * t))
    (BitVec.ofNat 64 (4 * t + 1)) (BitVec.ofNat 64 (4 * t + 2)) (BitVec.ofNat 64 (4 * t + 3))
    (BitVec.ofNat 64 t)
    (by rw [e2sp]; exact M2.rp) (by rw [e2sp, rd2 24 (by decide)]; exact r24)
    (by rw [e2sp, rd2 40 (by decide)]; exact r40) (by rw [e2sp, rd2 56 (by decide)]; exact r56)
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
  generalize hs3 : runBlockA s2 sT4 = s3 at tm t8 fT tz
  rw [e2sp] at tm
  have hq : sq4 U R V C t
      = (s2.regs "%r9", s2.regs "%rax", s2.regs "%rbp", s2.regs "%rdi", s2.regs "%rcx") := by
    rw [a9, aAx, aBp, aDi, aCx]; rfl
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
    simp only [smTripRegs4, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨q1, q2, q3, q4', q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := hr'
    rw [fT r q7 q8 q13, fA r (by simp [q1, q2, q3, q4', q5, q6, q7, q8, q9, q10, q11, q12]),
      fI r q1 q2 q3 q4' q5 q8]
  · rw [tm]
    exact Keeps4.slot hS 104 (by decide) _ (Keeps4.slot hS 88 (by decide) _
      (Keeps4.out _ h3 _ (Keeps4.out _ h2 _ (Keeps4.out _ h1 _ (Keeps4.out _ h0 _ K2)))))

/-! ## 5. The word model of the loop -/

/-- One trip of the model on `(accumulator, carry limb)`. -/
def sm4Step (U : Nat → BitVec 64) (V : BitVec 64) (st : (Nat → BitVec 64) × BitVec 64) (t : Nat) :
    (Nat → BitVec 64) × BitVec 64 :=
  (upd4 st.1 t (sq4 U st.1 V st.2 t).1 (sq4 U st.1 V st.2 t).2.1 (sq4 U st.1 V st.2 t).2.2.1
      (sq4 U st.1 V st.2 t).2.2.2.1,
    (sq4 U st.1 V st.2 t).2.2.2.2)

/-- `k` trips of the model. -/
def sm4Fold (U : Nat → BitVec 64) (V : BitVec 64) (k : Nat) (st : (Nat → BitVec 64) × BitVec 64) :
    (Nat → BitVec 64) × BitVec 64 :=
  (List.range k).foldl (sm4Step U V) st

theorem sm4Fold_succ (U : Nat → BitVec 64) (V : BitVec 64) (k : Nat)
    (st : (Nat → BitVec 64) × BitVec 64) :
    sm4Fold U V (k + 1) st = sm4Step U V (sm4Fold U V k st) k := by
  simp [sm4Fold, List.range_succ, List.foldl_append]

/-- **The value of the model.** After `k` trips from `(R0, C0)`, the words `≥ 4k` are those
    of `R0`, and `value(R[0..4k)) + value(U[0..4k)) · V + C0 = value(R0[0..4k)) + C · B^(4k)`. -/
theorem sm4Fold_val (U R0 : Nat → BitVec 64) (V C0 : BitVec 64) :
    ∀ k, (∀ i, 4 * k ≤ i → (sm4Fold U V k (R0, C0)).1 i = R0 i)
      ∧ bignumVal ((List.range (4 * k)).map (sm4Fold U V k (R0, C0)).1)
          + bignumVal ((List.range (4 * k)).map U) * V.toNat + C0.toNat
        = bignumVal ((List.range (4 * k)).map R0)
          + (sm4Fold U V k (R0, C0)).2.toNat * (2 ^ 64) ^ (4 * k) := by
  intro k
  induction k with
  | zero => exact ⟨fun _ _ => rfl, by simp [sm4Fold, bignumVal]⟩
  | succ k ih =>
      obtain ⟨hf, hv⟩ := ih
      rw [sm4Fold_succ]
      generalize sm4Fold U V k (R0, C0) = st at hf hv
      have e0 := hf (4 * k) le_rfl
      have e1 := hf (4 * k + 1) (by omega)
      have e2 := hf (4 * k + 2) (by omega)
      have e3 := hf (4 * k + 3) (by omega)
      have hq := smTrip4_val (U (4 * k)) (U (4 * k + 1)) (U (4 * k + 2)) (U (4 * k + 3))
        (st.1 (4 * k)) (st.1 (4 * k + 1)) (st.1 (4 * k + 2)) (st.1 (4 * k + 3)) V st.2
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [sm4Step, upd4, show ¬ (i = 4 * k + 3) from by omega,
          show ¬ (i = 4 * k + 2) from by omega, show ¬ (i = 4 * k + 1) from by omega,
          show ¬ (i = 4 * k) from by omega, ite_false]
        exact hf i (by omega)
      · have h4 : 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 := by omega
        simp only [sm4Step]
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
        dsimp only at hq
        simp only [sq4]
        rw [e0, e1, e2, e3] at hq ⊢
        generalize (smTrip4 (U (4 * k)) (U (4 * k + 1)) (U (4 * k + 2)) (U (4 * k + 3))
          (R0 (4 * k)) (R0 (4 * k + 1)) (R0 (4 * k + 2)) (R0 (4 * k + 3)) V st.2) = q at hq ⊢
        have hp : ∀ j, ((2 : Nat) ^ 64) ^ (4 * k + j) = ((2 : Nat) ^ 64) ^ (4 * k) * (2 ^ 64) ^ j :=
          fun j => pow_add _ _ _
        rw [show 4 * k + 1 + 1 = 4 * k + 2 by omega, show 4 * k + 2 + 1 = 4 * k + 3 by omega,
          show 4 * k + 3 + 1 = 4 * k + 4 by omega, hp 1, hp 2, hp 3, hp 4]
        generalize ((2 : Nat) ^ 64) ^ (4 * k) = P at hv ⊢
        generalize (2 : Nat) ^ 64 = B at hq hv ⊢
        linear_combination hv + P * hq

/-! ## 6. The loop -/

theorem smU4FDec_body : smU4FDec = (smU4FPre.map RInstr.op ++ [RInstr.jcc 4 200])
      ++ smU4FBody.map RInstr.op ++ ([RInstr.jcc 5 23] ++ smU4FPost.map RInstr.op ++ [RInstr.ret]) := by
  kernel_rfl

theorem smU4FDec_pre : smU4FDec = ([] : List RInstr) ++ smU4FPre.map RInstr.op
      ++ ([RInstr.jcc 4 200] ++ smU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]
        ++ smU4FPost.map RInstr.op ++ [RInstr.ret]) := by
  simp only [smU4FDec, List.append_assoc, List.nil_append]

theorem smU4FDec_post : smU4FDec = (smU4FPre.map RInstr.op ++ [RInstr.jcc 4 200]
      ++ smU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]) ++ smU4FPost.map RInstr.op ++ [RInstr.ret] := by
  kernel_rfl

theorem reachS_body (s : AState) :
    Reaches aMachine smU4FDec 23 s 199 (runBlockA s smU4FBody) := by
  have h := reaches_ops aMachine (smU4FPre.map RInstr.op ++ [RInstr.jcc 4 200]) smU4FBody
    ([RInstr.jcc 5 23] ++ smU4FPost.map RInstr.op ++ [RInstr.ret]) s
  have l1 : (smU4FPre.map RInstr.op ++ [RInstr.jcc 4 200]).length = 23 := by kernel_rfl
  have l2 : smU4FBody.length = 176 := by kernel_rfl
  rw [aMachine_runBlock, ← smU4FDec_body, l1, l2] at h
  exact h

theorem reachS_pre (s : AState) : Reaches aMachine smU4FDec 0 s 22 (runBlockA s smU4FPre) := by
  have h := reaches_ops aMachine [] smU4FPre
    ([RInstr.jcc 4 200] ++ smU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]
      ++ smU4FPost.map RInstr.op ++ [RInstr.ret]) s
  rw [aMachine_runBlock, ← smU4FDec_pre] at h
  exact h

theorem reachS_post (s : AState) :
    Reaches aMachine smU4FDec 200 s 208 (runBlockA s smU4FPost) := by
  have h := reaches_ops aMachine (smU4FPre.map RInstr.op ++ [RInstr.jcc 4 200]
      ++ smU4FBody.map RInstr.op ++ [RInstr.jcc 5 23]) smU4FPost [RInstr.ret] s
  have l1 : (smU4FPre.map RInstr.op ++ [RInstr.jcc 4 200] ++ smU4FBody.map RInstr.op
      ++ [RInstr.jcc 5 23]).length = 200 := by kernel_rfl
  have l2 : smU4FPost.length = 8 := by kernel_rfl
  rw [aMachine_runBlock, ← smU4FDec_post, l1, l2] at h
  exact h

theorem smU4FDec_22 : smU4FDec[22]? = some (.jcc 4 200) := rfl
theorem smU4FDec_199 : smU4FDec[199]? = some (.jcc 5 23) := rfl
theorem smU4FDec_208 : smU4FDec[208]? = some .ret := rfl

/-- **The loop is the model fold over `k` trips.** From index `23` with the count `k > 0`, the
    borrow `0` and the trip index `0` in the frame, the machine reaches index `200` with
    `sm4Fold` of the entry accumulator in the words of `rp` and its borrow limb at `88`. -/
theorem sm4_loop {SP RP UP V : BitVec 64} {k : Nat} {R0 U : Nat → BitVec 64}
    {saved : List (Int × BitVec 64)} (hS : AMSep4 SP RP UP (4 * k)) (hsv : SavedOKS saved)
    (hk : 0 < k) (s0 : AState) (hrsp : s0.regs "%rsp" = SP)
    (hr8 : s0.regs "%r8" = BitVec.ofNat 64 k)
    (hM : SMMem4 SP RP UP V (4 * k) R0 U 0#64 (BitVec.ofNat 64 0) saved s0.mem) :
    ∃ s', Reaches aMachine smU4FDec 23 s0 200 s'
      ∧ (∀ r, r ∉ smTripRegs4 → s'.regs r = s0.regs r)
      ∧ SMMem4 SP RP UP V (4 * k) (sm4Fold U V k (R0, 0#64)).1 U
          (sm4Fold U V k (R0, 0#64)).2 (BitVec.ofNat 64 k) saved s'.mem
      ∧ Keeps4 SP RP (4 * k) s0.mem s'.mem := by
  have hb := hS.bound
  let Inv : Nat → AState → Prop := fun t s =>
    (∀ r, r ∉ smTripRegs4 → s.regs r = s0.regs r) ∧ s.regs "%r8" = BitVec.ofNat 64 (k - t)
      ∧ SMMem4 SP RP UP V (4 * k) (sm4Fold U V t (R0, 0#64)).1 U
          (sm4Fold U V t (R0, 0#64)).2 (BitVec.ofNat 64 t) saved s.mem
      ∧ Keeps4 SP RP (4 * k) s0.mem s.mem
  have hbody : ∀ t s, t < k → Inv t s → ∃ s', Reaches aMachine smU4FDec 23 s 199 s' ∧
      (aMachine.view s').flagB (·.zf) = decide (t + 1 = k) ∧ Inv (t + 1) s' := by
    intro t s ht ⟨hf, h8, hm, hkp⟩
    obtain ⟨M', e8, f', z', kp'⟩ := sm4_trip hS hsv t (by omega) s
      ((hf _ (by simp [smTripRegs4])).trans hrsp) hm
    have h8' : s.regs "%r8" = BitVec.ofNat 64 (k - t - 1 + 1) := by
      rw [h8]; exact congrArg _ (by omega)
    refine ⟨runBlockA s smU4FBody, reachS_body s, ?_, ?_, ?_, ?_, hkp.trans kp'⟩
    · show (runBlockA s smU4FBody).view.flagB (·.zf) = _
      rw [z', h8', cnt_dec]
      exact decide_eq_decide.mpr ((ofNat_eq_zero_iff _ (by omega)).trans (by omega))
    · intro r hr; exact (f' r hr).trans (hf r hr)
    · rw [e8, h8', cnt_dec]; congr 1
    · rw [sm4Fold_succ]; exact M'
  have h0 : Inv 0 s0 :=
    ⟨fun _ _ => rfl, by simpa using hr8, by simpa [sm4Fold] using hM, Keeps4.refl _⟩
  obtain ⟨s', hr, hf, -, hm, hkp⟩ :=
    reaches_doWhile aMachine smU4FDec 23 199 smU4FDec_199 Inv k hbody 0 s0 hk h0
  exact ⟨s', hr, hf, hm, hkp⟩

/-! ## 7. Prologue and epilogue -/

/-- The callee-saved words the prologue stores. -/
def sm4SavedOf (s0 : AState) : List (Int × BitVec 64) :=
  [(152, s0.regs "%rbx"), (144, s0.regs "%rbp"), (136, s0.regs "%r12"), (128, s0.regs "%r13"),
    (120, s0.regs "%r14"), (112, s0.regs "%r15")]

theorem sm4SavedOf_ok (s0 : AState) : SavedOKS (sm4SavedOf s0) := by
  intro e he
  simp only [sm4SavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **The prologue.** From the entry state, the frame base is `%rsp - 176`, `%r8` holds the
    block count `k`, the invariant holds with the multiplier `%rcx`, the borrow `0`, the trip
    index `0`, the entry words of `up` and `rp` and the callee-saved registers saved, and the zero
    flag says whether `k = 0`. -/
theorem preS_run (s0 : AState) (n k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AMSep4 (at' (s0.regs "%rsp") (-176)) (s0.regs "%rdi") (s0.regs "%rsi") n) :
    (runBlockA s0 smU4FPre).regs "%rsp" = at' (s0.regs "%rsp") (-176)
    ∧ (runBlockA s0 smU4FPre).regs "%r8" = BitVec.ofNat 64 k
    ∧ SMMem4 (at' (s0.regs "%rsp") (-176)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rcx") n
        (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 0) (sm4SavedOf s0) (runBlockA s0 smU4FPre).mem
    ∧ (runBlockA s0 smU4FPre).view.flagB (·.zf) = decide (BitVec.ofNat 64 k = 0)
    ∧ Keeps4 (at' (s0.regs "%rsp") (-176)) (s0.regs "%rdi") n s0.mem
        (runBlockA s0 smU4FPre).mem := by
  have arr0 : ArrOK4 (s0.regs "%rdi") (s0.regs "%rsi") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi")) s0.mem :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hA : ArrOK4 (s0.regs "%rdi") (s0.regs "%rsi") n
      (wordsOf s0.mem (s0.regs "%rdi")) (wordsOf s0.mem (s0.regs "%rsi"))
        (runBlockA s0 smU4FPre).mem ∧
      Keeps4 (at' (s0.regs "%rsp") (-176)) (s0.regs "%rdi") n s0.mem
        (runBlockA s0 smU4FPre).mem := by
    simp only [smU4FPre, runBlockA_cons, runBlockA_nil, eA_mov_reg, eA_lea_self,
      eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply, String.reduceEq, ↓reduceIte]
    generalize at' (s0.regs "%rsp") (-176) = SP at hS ⊢
    constructor
    · iterate 14 refine ArrOK4.slot hS _ (by decide) _ ?_
      exact arr0
    · iterate 14 refine Keeps4.slot hS _ (by decide) _ ?_
      exact Keeps4.refl _
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, fun j hj => hA.1.upw j hj,
    fun i hi => hA.1.rpw i hi⟩, ?_, hA.2⟩
  all_goals
    have hsplit : smU4FPre = smU4FPre.dropLast ++ [.cmp "%r8" (.imm 0)] := rfl
    rw [hsplit, runBlockA_append, runBlockA_cons, runBlockA_nil]
  all_goals try rw [cmp0_zf]
  all_goals
    simp only [List.dropLast, smU4FPre, runBlockA_cons, runBlockA_nil, eA_mov_reg,
      eA_lea_self, eA_loadMem, eA_storeMem, eA_storeMem_imm, eA_cmp, upd_apply,
      String.reduceEq, ↓reduceIte]
  all_goals generalize at' (s0.regs "%rsp") (-176) = SP at hS ⊢
  all_goals first
    | (simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte, hrdx]; done)
    | (intro e he
       simp only [sm4SavedOf, List.mem_cons, List.not_mem_nil, or_false] at he
       rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp (disch := decide) only [rd_at, Int.reduceEq, Int.reduceNeg, ↓reduceIte])

/-- **The epilogue.** The borrow limb is loaded from the frame word `88` into `%rax`, the
    callee-saved registers are reloaded and the frame is released; the memory is unchanged. -/
theorem postS_run (s0 s : AState) (SP : BitVec 64) (hrsp : s.regs "%rsp" = SP)
    (hsv : ∀ e ∈ sm4SavedOf s0, read64 s.mem (at' SP e.1) = e.2) :
    (runBlockA s smU4FPost).regs "%rsp" = at' SP 176
    ∧ (∀ R ∈ calleeSavedL, (runBlockA s smU4FPost).regs R = s0.regs R)
    ∧ (runBlockA s smU4FPost).regs "%rax" = read64 s.mem (at' SP 88)
    ∧ (runBlockA s smU4FPost).mem = s.mem := by
  simp only [smU4FPost, runBlockA_cons, runBlockA_nil, eA_loadMem, eA_lea_self, upd_apply,
    String.reduceEq, ↓reduceIte]
  refine ⟨by rw [hrsp], ?_, by rw [hrsp], trivial⟩
  intro R hR
  simp only [calleeSavedL, List.mem_cons, List.not_mem_nil, or_false] at hR
  have h := fun o v (h : (o, v) ∈ sm4SavedOf s0) => hsv (o, v) h
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [String.reduceEq, ↓reduceIte] <;>
    rw [hrsp] <;> exact h _ _ (by simp [sm4SavedOf])

/-! ## 8. The run of the program -/

/-- **`mpn_submul_1_u4_loop_owned` halts with the model fold in `rp` and its borrow limb in
    `%rax`.** From an entry state with `rp`, `up`, the block count `k` and `v` in `%rdi`,
    `%rsi`, `%rdx`, `%rcx` and the `4k` words separated (`AMSep4`, frame base `%rsp - 176`), the
    machine runs the decoded program to its `ret` with the `4k` words of `rp` holding `sm4Fold`
    of the entry words from borrow `0`, `%rax` its borrow limb, `%rsp` and the callee-saved
    registers as at the entry, and the memory outside the frame bytes and the `4k` words of
    `rp` as at the entry. -/
theorem sm4_halts (s0 : AState) (k : Nat) (hrdx : s0.regs "%rdx" = BitVec.ofNat 64 k)
    (hS : AMSep4 (at' (s0.regs "%rsp") (-176)) (s0.regs "%rdi") (s0.regs "%rsi") (4 * k)) :
    ∃ s', Halts aMachine smU4FDec 0 s0 s'
      ∧ (∀ i, i < 4 * k → wordsOf s'.mem (s0.regs "%rdi") i
          = (sm4Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 i)
      ∧ s'.regs "%rax" = (sm4Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps4 (at' (s0.regs "%rsp") (-176)) (s0.regs "%rdi") (4 * k) s0.mem s'.mem := by
  have hb := hS.bound
  obtain ⟨p1, p8, pM, pz, pk⟩ := preS_run s0 (4 * k) k hrdx hS
  generalize hs1 : runBlockA s0 smU4FPre = s1 at p1 p8 pM pz pk
  have hr1 : Reaches aMachine smU4FDec 0 s0 22 s1 := hs1 ▸ reachS_pre s0
  obtain ⟨s2, hr2, e2, M2, K2⟩ : ∃ s2, Reaches aMachine smU4FDec 0 s0 200 s2
      ∧ s2.regs "%rsp" = at' (s0.regs "%rsp") (-176)
      ∧ SMMem4 (at' (s0.regs "%rsp") (-176)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rcx")
          (4 * k) (sm4Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).1 (wordsOf s0.mem (s0.regs "%rsi"))
          (sm4Fold (wordsOf s0.mem (s0.regs "%rsi")) (s0.regs "%rcx") k
              (wordsOf s0.mem (s0.regs "%rdi"), 0#64)).2 (BitVec.ofNat 64 k) (sm4SavedOf s0)
          s2.mem
      ∧ Keeps4 (at' (s0.regs "%rsp") (-176)) (s0.regs "%rdi") (4 * k) s0.mem s2.mem := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨s1, hr1.trans (.single ?_), p1, by simpa [sm4Fold] using pM, pk⟩
      rw [step_je aMachine smU4FDec 22 200 s1 smU4FDec_22]
      show some (if s1.view.flagB (·.zf) = true then _ else _) = _
      rw [pz]; simp
    · have hstep : RInstrSemantics.step aMachine smU4FDec 22 s1 = some (.go 23 s1) := by
        rw [step_je aMachine smU4FDec 22 200 s1 smU4FDec_22]
        show some (if s1.view.flagB (·.zf) = true then _ else _) = _
        have hne : ¬ BitVec.ofNat 64 k = 0#64 := fun h =>
          hk ((ofNat_eq_zero_iff k (by omega)).mp h)
        rw [pz]; simp [hne]
      obtain ⟨s2, hr2, hf, M2, K2⟩ := sm4_loop hS (sm4SavedOf_ok s0)
        (Nat.pos_of_ne_zero hk) s1 p1 p8 pM
      have e2 : s2.regs "%rsp" = at' (s0.regs "%rsp") (-176) := (hf _ (by decide)).trans p1
      exact ⟨s2, hr1.trans (.next hstep hr2), e2, M2, pk.trans K2⟩
  obtain ⟨q1, q2, q3, q4'⟩ := postS_run s0 s2 _ e2 M2.saved
  refine ⟨runBlockA s2 smU4FPost, halts_of_reaches (hr2.trans (reachS_post s2)) smU4FDec_208, ?_,
    by rw [q3]; exact M2.cy, by rw [q1, at'_at'4], q2, by rw [q4']; exact K2⟩
  intro i hi
  rw [wordsOf, q4']
  exact M2.rpw i hi

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU4FBytesValue
