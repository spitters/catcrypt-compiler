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
# One Karatsuba level as a schedule of kernel calls

`MpnKaratsubaDenote.karaD` recombines by values. A driver over the linked kernels (`add_n`,
`sub_n` of equal lengths, the row basecase over `addmul_1`) calls them on windows; the window
theorems of `MpnKaratsubaFrame` give each call's denotation. This module states one Karatsuba
level for `n = 2m` (`m ≥ 2`) as exactly such calls over the denotations and proves it is the
basecase product, with the preconditions of the calls:

1. `sa := addD a0 a1`, `sb := addD b0 b1` (`add_n` on `m` limbs, the carry stored at `m`);
2. `z0 := mulBaseD a0 b0`, `z2 := mulBaseD a1 b1`, `z1 := mulBaseD sa sb` (the row basecase);
3. `t1 := subD z1 (pad z0)`, `t := subD t1 (pad z2)` (`sub_n` on `2m + 2` limbs, the outer
   products zero-padded): neither borrows;
4. `r0 := z0 ++ z2` and `u := addD (r0.drop m) (pad t)` (`add_n` on the upper `3m` limbs of
   `r0`, in place, `t` zero-padded): its carry out is `0`;
5. the result is `r0.take m ++ u.take (3m)`.

## Main results

* `kara1_sub_ok`: the two subtractions do not borrow.
* `kara1_t_val`: the middle term is `a0 · b1 + a1 · b0`.
* `kara1_eq_mulBaseD`: the recombination's carry out is `0` and the schedule is
  `mulBaseD a b`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaSched

open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal bignumVal_lt bignumVal_take_drop)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsDenote
  (bignumVal_append bignumVal_replicate_zero)

/-- A list zero-padded to `n` words. -/
def pad (w : List (BitVec 64)) (n : Nat) : List (BitVec 64) :=
  w ++ List.replicate (n - w.length) 0#64

theorem pad_length (w : List (BitVec 64)) (n : Nat) (h : w.length ≤ n) : (pad w n).length = n := by
  simp only [pad, List.length_append, List.length_replicate]; omega

theorem pad_val (w : List (BitVec 64)) (n : Nat) : bignumVal (pad w n) = bignumVal w := by
  rw [pad, bignumVal_append, bignumVal_replicate_zero, Nat.mul_zero, Nat.add_zero]

/-- The top digit of `digits (n + 1) x` is `0` when `x < B^n`, and the low `n` digits are
    `digits n x`. -/
theorem digits_succ_top (n x : Nat) (h : x < W ^ n) :
    digits (n + 1) x = digits n x ++ [0#64] := by
  simp only [digits, List.range_succ, List.map_append, List.map_singleton]
  congr 2
  rw [Nat.div_eq_of_lt h]

/-- **The one-level schedule** (see the module docstring), on `a`, `b` split at `m`. -/
def kara1 (m : Nat) (a b : List (BitVec 64)) : List (BitVec 64) :=
  let z0 := mulBaseD (a.take m) (b.take m)
  let z2 := mulBaseD (a.drop m) (b.drop m)
  let z1 := mulBaseD (addD (a.take m) (a.drop m)) (addD (b.take m) (b.drop m))
  let t := subD (subD z1 (pad z0 (2 * m + 2))) (pad z2 (2 * m + 2))
  (z0 ++ z2).take m ++ (addD ((z0 ++ z2).drop m) (pad t (3 * m))).take (3 * m)

theorem halves_val (m : Nat) (a b : List (BitVec 64)) :
    bignumVal a = bignumVal (a.take m) + W ^ m * bignumVal (a.drop m)
    ∧ bignumVal b = bignumVal (b.take m) + W ^ m * bignumVal (b.drop m) :=
  ⟨bignumVal_take_drop m a, bignumVal_take_drop m b⟩

theorem halves_length (m : Nat) (a b : List (BitVec 64)) (ha : a.length = 2 * m)
    (hb : b.length = 2 * m) :
    (a.take m).length = m ∧ (a.drop m).length = m ∧ (b.take m).length = m ∧ (b.drop m).length = m := by
  simp only [List.length_take, List.length_drop, ha, hb]; omega

/-- **The two subtractions do not borrow**: `z0 ≤ z1` and `z2 ≤ z1 - z0`. -/
theorem kara1_sub_ok (m : Nat) (a b : List (BitVec 64)) :
    bignumVal (pad (mulBaseD (a.take m) (b.take m)) (2 * m + 2))
      ≤ bignumVal (mulBaseD (addD (a.take m) (a.drop m)) (addD (b.take m) (b.drop m)))
    ∧ bignumVal (pad (mulBaseD (a.drop m) (b.drop m)) (2 * m + 2))
      ≤ bignumVal (subD (mulBaseD (addD (a.take m) (a.drop m)) (addD (b.take m) (b.drop m)))
          (pad (mulBaseD (a.take m) (b.take m)) (2 * m + 2))) := by
  simp only [pad_val, mulBaseD_val, subD_val, addD_val]
  generalize bignumVal (a.take m) = A0
  generalize bignumVal (a.drop m) = A1
  generalize bignumVal (b.take m) = B0
  generalize bignumVal (b.drop m) = B1
  constructor
  · nlinarith [Nat.zero_le (A0 * B1), Nat.zero_le (A1 * B0), Nat.zero_le (A1 * B1)]
  · have : (A0 + A1) * (B0 + B1) = A0 * B0 + (A0 * B1 + A1 * B0 + A1 * B1) := by ring
    rw [this, Nat.add_sub_cancel_left]
    omega

/-- The value of the middle term: `t = a0·b1 + a1·b0`. -/
theorem kara1_t_val (m : Nat) (a b : List (BitVec 64)) :
    bignumVal (subD (subD (mulBaseD (addD (a.take m) (a.drop m)) (addD (b.take m) (b.drop m)))
        (pad (mulBaseD (a.take m) (b.take m)) (2 * m + 2))) (pad (mulBaseD (a.drop m) (b.drop m))
          (2 * m + 2)))
      = bignumVal (a.take m) * bignumVal (b.drop m) + bignumVal (a.drop m) * bignumVal (b.take m) := by
  simp only [subD_val, pad_val, mulBaseD_val, addD_val]
  generalize bignumVal (a.take m) = A0
  generalize bignumVal (a.drop m) = A1
  generalize bignumVal (b.take m) = B0
  generalize bignumVal (b.drop m) = B1
  have : (A0 + A1) * (B0 + B1) = A0 * B0 + (A0 * B1 + A1 * B0 + A1 * B1) := by ring
  rw [this, Nat.add_sub_cancel_left, Nat.add_sub_cancel]

/-- **The recombination's carry out is `0`, and the schedule is the basecase product.** For
    `n = 2m` with `m ≥ 2`, the in-place `add_n` of the zero-padded middle term into the upper `3m`
    limbs of `z0 ++ z2` leaves the carry word `0`, and `kara1 m a b = mulBaseD a b`. -/
theorem kara1_eq_mulBaseD (m : Nat) (a b : List (BitVec 64)) (ha : a.length = 2 * m)
    (hb : b.length = 2 * m) (hm : 2 ≤ m) :
    (addD ((mulBaseD (a.take m) (b.take m) ++ mulBaseD (a.drop m) (b.drop m)).drop m)
        (pad (subD (subD (mulBaseD (addD (a.take m) (a.drop m)) (addD (b.take m) (b.drop m)))
          (pad (mulBaseD (a.take m) (b.take m)) (2 * m + 2)))
            (pad (mulBaseD (a.drop m) (b.drop m)) (2 * m + 2))) (3 * m))).getLast? = some 0#64
    ∧ kara1 m a b = mulBaseD a b := by
  unfold kara1
  simp only []
  obtain ⟨la0, la1, lb0, lb1⟩ := halves_length m a b ha hb
  obtain ⟨va, vb⟩ := halves_val m a b
  have ht := kara1_t_val m a b
  -- names
  generalize hz0 : mulBaseD (a.take m) (b.take m) = z0 at ht ⊢
  generalize hz2 : mulBaseD (a.drop m) (b.drop m) = z2 at ht ⊢
  generalize htt : subD (subD (mulBaseD (addD (a.take m) (a.drop m)) (addD (b.take m) (b.drop m)))
    (pad z0 (2 * m + 2))) (pad z2 (2 * m + 2)) = t at ht ⊢
  have lz0 : z0.length = 2 * m := by rw [← hz0]; simp [mulBaseD, la0, lb0]; omega
  have lz2 : z2.length = 2 * m := by rw [← hz2]; simp [mulBaseD, la1, lb1]; omega
  have lt : t.length = 2 * m + 2 := by
    rw [← htt]; simp [subD, mulBaseD, addD, la0, la1, lb0, lb1]; omega
  have vz0 : bignumVal z0 = bignumVal (a.take m) * bignumVal (b.take m) := by
    rw [← hz0, mulBaseD_val]
  have vz2 : bignumVal z2 = bignumVal (a.drop m) * bignumVal (b.drop m) := by
    rw [← hz2, mulBaseD_val]
  generalize bignumVal (a.take m) = A0 at *
  generalize bignumVal (a.drop m) = A1 at *
  generalize bignumVal (b.take m) = B0 at *
  generalize bignumVal (b.drop m) = B1 at *
  -- the value of `r0 = z0 ++ z2` split at `m`
  have hr0 := bignumVal_take_drop m (z0 ++ z2)
  rw [bignumVal_append, lz0] at hr0
  have lr0d : ((z0 ++ z2).drop m).length = 3 * m := by simp [lz0, lz2]; omega
  have lr0t : ((z0 ++ z2).take m).length = m := by simp [lz0]; omega
  generalize hL : bignumVal ((z0 ++ z2).take m) = L at hr0
  generalize hH : bignumVal ((z0 ++ z2).drop m) = H at hr0
  -- the product identity and its bound
  have hprod : L + W ^ m * (H + bignumVal t) = (A0 + W ^ m * A1) * (B0 + W ^ m * B1) := by
    rw [ht, Nat.mul_add, ← Nat.add_assoc, ← hr0, vz0, vz2]
    have : W ^ (2 * m) = W ^ m * W ^ m := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have hA : A0 + W ^ m * A1 < W ^ (2 * m) := by
    have := bignumVal_lt a; rw [ha, va] at this; exact this
  have hB : B0 + W ^ m * B1 < W ^ (2 * m) := by
    have := bignumVal_lt b; rw [hb, vb] at this; exact this
  have hW : 0 < W ^ m := pow_pos (by norm_num) m
  have hlt : H + bignumVal t < W ^ (3 * m) := by
    have h4 : (A0 + W ^ m * A1) * (B0 + W ^ m * B1) < W ^ (2 * m) * W ^ (2 * m) :=
      Nat.mul_lt_mul'' hA hB
    have h5 : W ^ (2 * m) * W ^ (2 * m) = W ^ m * W ^ (3 * m) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h5] at h4
    have h6 : W ^ m * (H + bignumVal t) < W ^ m * W ^ (3 * m) := by omega
    exact Nat.lt_of_mul_lt_mul_left h6
  -- the recombination is `digits (3m + 1) (H + t)` with a zero top digit
  have hu : addD ((z0 ++ z2).drop m) (pad t (3 * m)) = digits (3 * m) (H + bignumVal t) ++ [0#64] := by
    rw [addD, lr0d, pad_length t (3 * m) (by omega), Nat.max_self, hH, pad_val,
      digits_succ_top _ _ hlt]
  refine ⟨by rw [hu]; simp, ?_⟩
  -- the result
  rw [hu, List.take_left' (digits_length _ _)]
  apply eq_of_val
  · simp [mulBaseD, digits_length, lz0, lz2, ha, hb]; omega
  · rw [bignumVal_append, lr0t, hL, digits_val hlt, mulBaseD_val, va, vb, hprod]

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaSched
