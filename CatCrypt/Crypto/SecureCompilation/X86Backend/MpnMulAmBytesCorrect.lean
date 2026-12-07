/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesValue
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect

@[expose] public section

set_option autoImplicit false

/-!
# `mpn_mul_basecase_am`: the bytes compute the product

`MpnMulAmBytesValue.mul_halts` runs the decoded object `MpnMulAmShipped.amDec` (the basecase
product over the one-limb `addmul_1` position, exported without `adcOfFused`) to its `ret` with
`MpnMulBasecaseFrontEmit.bcFold` of the entry words in `rp`. This module reads the product off
those words (`MpnMulFoldHand.bcFold_val_zero_hand`, proved without `bv_decide`) and states the
end theorem in the form of `MpnMulBytesCorrect.mpn_mul_basecase_rt_correct`, with the
separation from a numeric layout.

## Main results

* `mpn_mul_basecase_am_bytes_correct`: the object is the ELF wrapping of `amText`, which decodes
  to `amDec`, and from every System V entry state with the words separated the machine halts
  with `value(rp[0..un+vn)) = value(up[0..un)) · value(vp[0..vn))` and `rp[un+vn] = 0` when the
  `un + vn + 1` words of `rp` are zero at the entry, `%rsp` and the callee-saved registers
  restored, and the memory kept outside the `240` frame bytes below the entry `%rsp` and `rp`.
* `mulSep_of_layout`, `mpn_mul_basecase_am_correct`: the separation from a numeric address
  layout (no wrap-around, disjoint intervals), and the end theorem stated with it.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesCorrect

open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmShipped
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesValue
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue
  (arr memGetDyn_arr wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect
  (cells_arr disj_of_toNat toNat_ix toNat_at')
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect (memGetDyn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBasecaseFrontEmit (bcFold)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMul1FrontEmit (cells)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)

/-! ## 1. The end theorem over the separation -/

/-- **`mpn_mul_basecase_am` computes the product.** The object `mpn_mul_basecase_am.o`
    (`amObj`) is the ELF wrapping of `amText`, whose bytes decode to `amDec`; from every entry
    state with `rp`, `up`, `vp`, `un`, `vn` in `%rdi`, `%rsi`, `%rdx`, `%rcx`, `%r8`, the words
    separated (`MulSep`, the frame base `%rsp - 112`) and the `un + vn + 1` words of `rp` zero,
    the address machine halts on `amDec` with
    `value(rp[0..un+vn)) = value(up[0..un)) · value(vp[0..vn))`, the scratch word `rp[un+vn]`
    zero, `%rsp` and the callee-saved registers as at the entry, and every byte outside the
    `240` frame bytes below the entry `%rsp` and the `un + vn + 1` words of `rp` as at the
    entry (`Keeps`). -/
theorem mpn_mul_basecase_am_bytes_correct :
    amObj = ElfObject.buildElfObjectMulti [{ name := "mpn_mul_basecase_am", text := amText }]
    ∧ decodeLprog amText = some amDec
    ∧ ∀ (s0 : AState) (un vn : Nat),
      s0.regs "%rcx" = BitVec.ofNat 64 un → s0.regs "%r8" = BitVec.ofNat 64 vn →
      MulSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
        un vn →
      (∀ i, i ≤ un + vn → wordsOf s0.mem (s0.regs "%rdi") i = 0) →
      ∃ s', Halts aMachine amDec 0 s0 s'
        ∧ bignumVal ((List.range (un + vn)).map (wordsOf s'.mem (s0.regs "%rdi")))
            = bignumVal ((List.range un).map (wordsOf s0.mem (s0.regs "%rsi")))
              * bignumVal ((List.range vn).map (wordsOf s0.mem (s0.regs "%rdx")))
        ∧ wordsOf s'.mem (s0.regs "%rdi") (un + vn) = 0
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (un + vn + 1) s0.mem s'.mem := by
  refine ⟨amObj_eq, amText_decode, ?_⟩
  intro s0 un vn hrcx hr8 hS hz
  obtain ⟨s', hh, hw, hsp, hcs, hk⟩ := mul_halts s0 un vn hrcx hr8 hS
  have hb := hS.bound
  set A := arr (un + vn + 1) (wordsOf s0.mem (s0.regs "%rdi")) with hA
  set U := arr un (wordsOf s0.mem (s0.regs "%rsi"))
  set W := arr vn (wordsOf s0.mem (s0.regs "%rdx"))
  have hzA : ∀ i, i < un + vn + 1 → memGetDyn A i = 0 := fun i hi => by
    rw [hA, memGetDyn_arr _ _ i hi]; exact hz i (by omega)
  have hval := MpnMulFoldHand.bcFold_val_zero_hand U W un vn A (by omega) hzA
  obtain ⟨-, hcy, -⟩ := MpnMulFoldHand.bcFold_val_hand U W un (un + vn) A (by omega)
    (hzA _ (by omega)) vn (by omega) (fun i _ hi => hzA i (by omega))
  refine ⟨s', hh, ?_, by rw [hw _ (Nat.le_refl _), hcy], hsp, hcs, hk⟩
  have hout : (List.range (un + vn)).map (wordsOf s'.mem (s0.regs "%rdi"))
      = cells (bcFold U W un (un + vn) vn A) (un + vn) := by
    simp only [cells]
    refine List.map_congr_left (fun i hi => ?_)
    rw [List.mem_range] at hi
    exact hw i (by omega)
  rw [hout, hval, cells_arr un un _ (Nat.le_refl _), cells_arr vn vn _ (Nat.le_refl _)]

/-! ## 2. Separation from a numeric layout -/

/-- **A layout of the arguments.** With the entry stack pointer `E`: the `un + vn + 1` words
    of `rp`, the `un` words of `up`, the `vn` words of `vp` and the `240` bytes below `E` (the
    frame and the words below it that the function writes) lie in the address space without
    wrapping, and `rp`'s words are disjoint from the other three regions, `up`'s and `vp`'s
    from the frame. -/
structure MulLayout (E RP UP VP : BitVec 64) (un vn : Nat) : Prop where
  rpFit : RP.toNat + 8 * (un + vn + 1) < 2 ^ 64
  upFit : UP.toNat + 8 * un < 2 ^ 64
  vpFit : VP.toNat + 8 * vn < 2 ^ 64
  frFit : 240 ≤ E.toNat
  rpUp : RP.toNat + 8 * (un + vn + 1) ≤ UP.toNat ∨ UP.toNat + 8 * un ≤ RP.toNat
  rpVp : RP.toNat + 8 * (un + vn + 1) ≤ VP.toNat ∨ VP.toNat + 8 * vn ≤ RP.toNat
  rpFr : RP.toNat + 8 * (un + vn + 1) ≤ E.toNat - 240 ∨ E.toNat ≤ RP.toNat
  upFr : UP.toNat + 8 * un ≤ E.toNat - 240 ∨ E.toNat ≤ UP.toNat
  vpFr : VP.toNat + 8 * vn ≤ E.toNat - 240 ∨ E.toNat ≤ VP.toNat

theorem slotOffs_range : ∀ o ∈ slotOffs, -128 ≤ o ∧ o ≤ 104 := by decide

theorem toNat_slot (E : BitVec 64) (hE : 240 ≤ E.toNat) (o : Int) (ho : -128 ≤ o ∧ o ≤ 104) :
    ((at' (at' E (-112)) o).toNat : Int) = E.toNat - 112 + o := by
  have hE' := E.isLt
  have h1 : ((at' E (-112)).toNat : Int) = E.toNat + (-112) :=
    toNat_at' E (-112) (by omega) (by omega)
  rw [toNat_at' _ o (by omega) (by omega), h1]
  omega

/-- A byte of a frame word lies in the frame bytes. -/
theorem inFrB_of_slot (SP x : BitVec 64) (o : Int) (ho : -128 ≤ o ∧ o ≤ 104)
    (hx : InRange8 (at' SP o) x) : InFrB SP x := by
  unfold InFrB
  unfold InRange8 at hx
  have e : x - at' SP (-128) = (x - at' SP o) + BitVec.ofNat 64 (o + 128).toNat := by
    have hc : BitVec.ofInt 64 o = BitVec.ofInt 64 (-128) + BitVec.ofNat 64 (o + 128).toNat := by
      rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
      congr 1
      omega
    simp only [at', hc]
    abel
  rw [e, BitVec.toNat_add]
  generalize (x - at' SP o).toNat = d at hx ⊢
  have h128 : (BitVec.ofNat 64 (o + 128).toNat).toNat = (o + 128).toNat := by
    rw [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  rw [h128, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **`MulSep` from a layout.** -/
theorem mulSep_of_layout {E RP UP VP : BitVec 64} {un vn : Nat}
    (h : MulLayout E RP UP VP un vn) : MulSep (at' E (-112)) RP UP VP un vn := by
  have hr := h.rpFit
  have hu := h.upFit
  have hv := h.vpFit
  have hf := h.frFit
  have hE := E.isLt
  have hrp := h.rpUp
  have hrv := h.rpVp
  have hrf := h.rpFr
  have huf := h.upFr
  have hvf := h.vpFr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro i j hi hj hij
    apply disj_of_toNat <;> simp only [toNat_ix RP i (by omega), toNat_ix RP j (by omega)] <;> omega
  · intro i hi o ho
    have := toNat_slot E hf o (slotOffs_range o ho)
    have := slotOffs_range o ho
    apply disj_of_toNat <;> (try simp only [toNat_ix RP i (by omega)]) <;> omega
  · intro i j hi hj
    apply disj_of_toNat <;> simp only [toNat_ix RP i (by omega), toNat_ix UP j (by omega)] <;> omega
  · intro i j hi hj
    apply disj_of_toNat <;> simp only [toNat_ix RP i (by omega), toNat_ix VP j (by omega)] <;> omega
  · intro j hj o ho
    have := toNat_slot E hf o (slotOffs_range o ho)
    have := slotOffs_range o ho
    apply disj_of_toNat <;> (try simp only [toNat_ix UP j (by omega)]) <;> omega
  · intro j hj o ho
    have := toNat_slot E hf o (slotOffs_range o ho)
    have := slotOffs_range o ho
    apply disj_of_toNat <;> (try simp only [toNat_ix VP j (by omega)]) <;> omega
  · intro o ho x hx
    exact inFrB_of_slot _ x o (slotOffs_range o ho) hx

/-- **`mpn_mul_basecase_am`, from a layout.** As `mpn_mul_basecase_am_bytes_correct`, with the
    separation given by the address layout `MulLayout` of the entry stack pointer and the
    three arrays. -/
theorem mpn_mul_basecase_am_correct :
    amObj = ElfObject.buildElfObjectMulti [{ name := "mpn_mul_basecase_am", text := amText }]
    ∧ decodeLprog amText = some amDec
    ∧ ∀ (s0 : AState) (un vn : Nat),
      s0.regs "%rcx" = BitVec.ofNat 64 un → s0.regs "%r8" = BitVec.ofNat 64 vn →
      MulLayout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") un vn →
      (∀ i, i ≤ un + vn → wordsOf s0.mem (s0.regs "%rdi") i = 0) →
      ∃ s', Halts aMachine amDec 0 s0 s'
        ∧ bignumVal ((List.range (un + vn)).map (wordsOf s'.mem (s0.regs "%rdi")))
            = bignumVal ((List.range un).map (wordsOf s0.mem (s0.regs "%rsi")))
              * bignumVal ((List.range vn).map (wordsOf s0.mem (s0.regs "%rdx")))
        ∧ wordsOf s'.mem (s0.regs "%rdi") (un + vn) = 0
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (un + vn + 1) s0.mem s'.mem := by
  obtain ⟨h1, h2, h3⟩ := mpn_mul_basecase_am_bytes_correct
  exact ⟨h1, h2, fun s0 un vn hc h8 hL hz => h3 s0 un vn hc h8 (mulSep_of_layout hL) hz⟩

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesCorrect
