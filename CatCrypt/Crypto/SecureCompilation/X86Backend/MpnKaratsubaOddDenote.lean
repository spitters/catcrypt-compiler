/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsDenote

@[expose] public section

set_option autoImplicit false

/-!
# The odd-size step of Karatsuba over the denotations

On `n = 2m + 1` limbs, write `a = a₀ + W^(2m) aₜ` and `b = b₀ + W^(2m) bₜ` with `a₀`, `b₀` the
low `2m` limbs. Then `a · b = a₀ · b₀ + W^(2m) (b₀ · aₜ + a · bₜ)`: the product of the low
halves (an even size, for the Karatsuba level), followed by two `addmul_1` rows at the
offset `2m`, `b₀ · aₜ` over `2m` limbs and `a · bₜ` over `2m + 1` limbs, each with its carry
stored after the window (`MpnMulRowsDenote.rowStep`).

## Main results

* `bignumVal_split_last`: the value of `n + 1` words is the value of the low `n` plus
  `W^n` times the top word.
* `oddStep_eq_mulBaseD`: the two rows over `mulBaseD a₀ b₀` with two zero words appended are
  `mulBaseD a b`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaOddDenote

open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal bignumVal_lt bignumVal_take_drop)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsDenote

/-- The value of `n + 1` words: the low `n` words and the top word. -/
theorem bignumVal_split_last (a : List (BitVec 64)) (n : Nat) (ha : a.length = n + 1) :
    bignumVal a = bignumVal (a.take n) + W ^ n * (a.getD n 0#64).toNat := by
  have h := bignumVal_take_drop n a
  have hd : a.drop n = [a.getD n 0#64] := by
    apply List.ext_getElem
    · simp [ha]
    · intro i h1 h2
      simp only [List.getElem_drop, List.length_singleton] at h1 h2 ⊢
      have : i = 0 := by omega
      subst this
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < a.length by omega)]
  rw [hd] at h
  rw [show W = 2 ^ 64 from rfl]
  simpa [bignumVal] using h

/-- **The odd-size step.** For `a`, `b` of `2m + 1` limbs: the product `mulBaseD a₀ b₀` of the low
    `2m` limbs with two zero words appended, then the row `b₀ · aₜ` at the offset `2m`, then the
    row `a · bₜ` at the offset `2m`, is `mulBaseD a b`. -/
theorem oddStep_eq_mulBaseD (m : Nat) (a b : List (BitVec 64)) (ha : a.length = 2 * m + 1)
    (hb : b.length = 2 * m + 1) :
    rowStep a (rowStep (b.take (2 * m))
        (mulBaseD (a.take (2 * m)) (b.take (2 * m)) ++ [0#64, 0#64])
        (a.getD (2 * m) 0#64) (2 * m)) (b.getD (2 * m) 0#64) (2 * m)
      = mulBaseD a b := by
  have hal : (a.take (2 * m)).length = 2 * m := by simp [ha]
  have hbl : (b.take (2 * m)).length = 2 * m := by simp [hb]
  have hsa := bignumVal_split_last a (2 * m) ha
  have hsb := bignumVal_split_last b (2 * m) hb
  set a0 := bignumVal (a.take (2 * m))
  set b0 := bignumVal (b.take (2 * m))
  set at' := (a.getD (2 * m) 0#64).toNat
  set bt := (b.getD (2 * m) 0#64).toNat
  have ha0 : a0 < W ^ (2 * m) := hal ▸ bignumVal_lt _
  have hb0 : b0 < W ^ (2 * m) := hbl ▸ bignumVal_lt _
  have hA : bignumVal a < W ^ (2 * m + 1) := ha ▸ bignumVal_lt a
  set A0 := mulBaseD (a.take (2 * m)) (b.take (2 * m)) ++ [0#64, 0#64] with hA0
  have hA0l : A0.length = 4 * m + 2 := by simp [A0, mulBaseD, hal, hbl]; omega
  have hA0v : bignumVal A0 = a0 * b0 := by
    rw [hA0, bignumVal_append, mulBaseD_val]
    simp [bignumVal, a0, b0]
  have hv1 : bignumVal A0 < W ^ (2 * m + (b.take (2 * m)).length) := by
    rw [hA0v, hbl, pow_add]
    exact Nat.mul_lt_mul'' ha0 hb0 |>.trans_le (by rw [Nat.mul_comm])
  obtain ⟨e1, l1⟩ := rowStep_val (b.take (2 * m)) A0 (a.getD (2 * m) 0#64) (2 * m)
    (by rw [hbl, hA0l]; omega) hv1
  set A1 := rowStep (b.take (2 * m)) A0 (a.getD (2 * m) 0#64) (2 * m)
  have hA1v : bignumVal A1 = b0 * bignumVal a := by
    rw [e1, hA0v, hsa]; ring
  have hv2 : bignumVal A1 < W ^ (2 * m + a.length) := by
    rw [hA1v, ha, pow_add]
    exact Nat.mul_lt_mul'' hb0 hA
  obtain ⟨e2, l2⟩ := rowStep_val a A1 (b.getD (2 * m) 0#64) (2 * m)
    (by rw [ha, l1, hA0l]; omega) hv2
  apply eq_of_val
  · rw [l2, l1, hA0l]; simp [mulBaseD, ha, hb]; omega
  · rw [e2, hA1v, mulBaseD_val, hsb]; ring
