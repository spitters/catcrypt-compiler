/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.MultiLimbKernel

@[expose] public section

set_option autoImplicit false

/-!
# Karatsuba over the kernels' denotations, for every crossover

The linked kernels are characterised by value statements: the add kernels leave words `w` and a
carry `c` with `value(w) + c · B^n = value(a) + value(b)`, the sub kernels
`value(w) + value(b) = value(a) + bw · B^n`, the basecase product (`mpn_mul_basecase_rt_correct`)
`2n` words of value `value(a) · value(b)` (`B = 2^64`). A list of `n` words is determined by
its value (`digits_unique`), so the denotation of each kernel on its inputs is the list of the
`n` base-`B` digits of the value it states (`addD`, `subD`, `mulBaseD`).

`karaD k a b` is the Karatsuba product over these denotations with the crossover `k` a
parameter: on `n`-limb operands with `n ≤ max k 3` it is the basecase; above, with
`m = n / 2`, it splits `a = a0 + a1 · B^m`, `b = b0 + b1 · B^m`, recurses on `(a0, b0)`,
`(a1, b1)` and on the `(n - m + 1)`-limb sums `(a0 + a1, b0 + b1)`, subtracts the two outer
products from the middle one and recombines `z0 + (z1 - z0 - z2) · B^m + z2 · B^(2m)` in `2n`
limbs. The floor `3` makes every recursive call smaller (`n - m + 1 < n` for `n ≥ 4`); the
crossover is not derived from a measurement.

## Main results

* `digits_unique`: an `n`-word list of value `x` is `digits n x`.
* `bignumVal_digits`: `value(digits n x) = x % B^n`.
* `karaD_eq_mulBaseD`: for every crossover `k` and all equal-length operands, `karaD k a b` is
  the basecase denotation `mulBaseD a b`, the `2n` digits of `value(a) · value(b)`.
* `karaD_val`: `value(karaD k a b) = value(a) · value(b)` and `(karaD k a b).length = 2n`.
* `add_denote`, `sub_denote`, `mulBase_denote`: words satisfying the value statements of the
  linked add, sub and basecase theorems are the denotations `addD`, `subD`, `mulBaseD`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote

open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal bignumVal_lt bignumVal_take_drop)

/-- The radix. -/
abbrev W : Nat := 2 ^ 64

/-! ## 1. Digits -/

/-- The `n` base-`2^64` digits of `x`, least significant first. -/
def digits (n x : Nat) : List (BitVec 64) :=
  (List.range n).map (fun i => BitVec.ofNat 64 (x / W ^ i))

@[simp] theorem digits_length (n x : Nat) : (digits n x).length = n := by simp [digits]

theorem digits_succ (n x : Nat) :
    digits (n + 1) x = BitVec.ofNat 64 x :: digits n (x / W) := by
  simp only [digits, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, Nat.div_one]
  congr 1
  refine List.map_congr_left (fun i _ => ?_)
  simp only [Function.comp, pow_succ, Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- **The value of the digits** is `x` modulo `2^(64n)`. -/
theorem bignumVal_digits : ∀ (n x : Nat), bignumVal (digits n x) = x % W ^ n
  | 0, x => by simp [digits, bignumVal, Nat.mod_one]
  | n + 1, x => by
      rw [digits_succ, bignumVal, bignumVal_digits n (x / W), BitVec.toNat_ofNat,
        show W ^ (n + 1) = W * W ^ n from pow_succ' W n, Nat.mod_mul]

/-- **A list of words is the digits of its value.** -/
theorem digits_unique : ∀ (w : List (BitVec 64)), w = digits w.length (bignumVal w)
  | [] => rfl
  | a :: w => by
      rw [List.length_cons, digits_succ, bignumVal]
      have ha := a.isLt
      have h1 : BitVec.ofNat 64 (a.toNat + W * bignumVal w) = a := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      have h2 : (a.toNat + W * bignumVal w) / W = bignumVal w := by
        rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ha, Nat.zero_add]
      rw [h1, h2, ← digits_unique w]

/-- Two lists of `n` words with the same value are equal. -/
theorem eq_of_val {w w' : List (BitVec 64)} (hl : w.length = w'.length)
    (hv : bignumVal w = bignumVal w') : w = w' := by
  rw [digits_unique w, digits_unique w', hl, hv]

theorem digits_val {n x : Nat} (h : x < W ^ n) : bignumVal (digits n x) = x := by
  rw [bignumVal_digits, Nat.mod_eq_of_lt h]

/-! ## 2. The kernels' denotations -/

/-- The add kernel on `a`, `b` with the carry as the top word: the `max |a| |b| + 1` digits of
    `value(a) + value(b)`. -/
def addD (a b : List (BitVec 64)) : List (BitVec 64) :=
  digits (max a.length b.length + 1) (bignumVal a + bignumVal b)

/-- The sub kernel on `a ≥ b`: the `|a|` digits of `value(a) - value(b)`. -/
def subD (a b : List (BitVec 64)) : List (BitVec 64) :=
  digits a.length (bignumVal a - bignumVal b)

/-- The basecase product: the `|a| + |b|` digits of `value(a) · value(b)`. -/
def mulBaseD (a b : List (BitVec 64)) : List (BitVec 64) :=
  digits (a.length + b.length) (bignumVal a * bignumVal b)

theorem pow_le_pow' {m n : Nat} (h : m ≤ n) : W ^ m ≤ W ^ n :=
  Nat.pow_le_pow_right (by norm_num) h

theorem addD_val (a b : List (BitVec 64)) : bignumVal (addD a b) = bignumVal a + bignumVal b := by
  apply digits_val
  have ha : bignumVal a < W ^ a.length := bignumVal_lt a
  have hb : bignumVal b < W ^ b.length := bignumVal_lt b
  have h1 : W ^ a.length ≤ W ^ max a.length b.length := pow_le_pow' (le_max_left _ _)
  have h2 : W ^ b.length ≤ W ^ max a.length b.length := pow_le_pow' (le_max_right _ _)
  rw [show W ^ (max a.length b.length + 1) = W ^ max a.length b.length * W from
    pow_succ W _]
  have h3 : W ^ max a.length b.length * 2 ≤ W ^ max a.length b.length * W :=
    Nat.mul_le_mul_left _ (by norm_num)
  omega

theorem subD_val (a b : List (BitVec 64)) : bignumVal (subD a b) = bignumVal a - bignumVal b := by
  apply digits_val
  have ha : bignumVal a < W ^ a.length := bignumVal_lt a
  omega

theorem mulBaseD_val (a b : List (BitVec 64)) :
    bignumVal (mulBaseD a b) = bignumVal a * bignumVal b := by
  apply digits_val
  rw [pow_add]
  exact Nat.mul_lt_mul'' (bignumVal_lt a) (bignumVal_lt b)

/-! ## 3. The Karatsuba product -/

/-- **Karatsuba over the denotations, crossover `k`.** On `n`-limb operands (`|b| = |a|`): the
    basecase for `n ≤ max k 3`; above, the split at `m = n / 2`, the three recursive products,
    the middle term `z1 - z0 - z2` by two subtractions, and the recombination in `2n` limbs. -/
def karaD (k : Nat) (a b : List (BitVec 64)) : List (BitVec 64) :=
  if a.length ≤ max k 3 then mulBaseD a b
  else
    let m := a.length / 2
    let z0 := karaD k (a.take m) (b.take m)
    let z2 := karaD k (a.drop m) (b.drop m)
    let z1 := karaD k (addD (a.take m) (a.drop m)) (addD (b.take m) (b.drop m))
    let t := subD (subD z1 z0) z2
    digits (2 * a.length) (bignumVal z0 + bignumVal t * W ^ m + bignumVal z2 * W ^ (2 * m))
termination_by a.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, addD, digits_length]
  all_goals omega

/-- **Karatsuba is the basecase, for every crossover.** For every `k` and all operands of
    equal length `n`, `karaD k a b` is `mulBaseD a b`: the `2n` digits of `value(a) · value(b)`,
    with the recursion, the middle subtraction and the recombination losing no carry or borrow. -/
theorem karaD_eq_mulBaseD (k : Nat) :
    ∀ (a b : List (BitVec 64)), b.length = a.length → karaD k a b = mulBaseD a b := by
  intro a
  induction hlen : a.length using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    intro b hb
    rw [karaD]
    split
    · rfl
    · rename_i hn
      simp only []
      set m := a.length / 2 with hm
      have hn4 : 4 ≤ n := by omega
      have hmle : m ≤ a.length := Nat.div_le_self _ 2
      have hm2 : 2 ≤ m := by omega
      -- the operands and their values
      have la0 : (a.take m).length = m := by simp [List.length_take]; omega
      have la1 : (a.drop m).length = n - m := by simp [List.length_drop]; omega
      have lb0 : (b.take m).length = m := by simp [List.length_take]; omega
      have lb1 : (b.drop m).length = n - m := by simp [List.length_drop]; omega
      have lsa : (addD (a.take m) (a.drop m)).length = n - m + 1 := by
        simp only [addD, digits_length, la0, la1]; omega
      have lsb : (addD (b.take m) (b.drop m)).length = n - m + 1 := by
        simp only [addD, digits_length, lb0, lb1]; omega
      -- the three recursive products are basecase products
      have e0 := ih m (by omega) (a.take m) la0 (b.take m) lb0
      have e2 := ih (n - m) (by omega) (a.drop m) la1 (b.drop m) lb1
      have e1 := ih (n - m + 1) (by omega) (addD (a.take m) (a.drop m)) lsa
        (addD (b.take m) (b.drop m)) lsb
      rw [e0, e2, e1]
      -- values
      have va := bignumVal_take_drop m a
      have vb := bignumVal_take_drop m b
      have z0v := mulBaseD_val (a.take m) (b.take m)
      have z2v := mulBaseD_val (a.drop m) (b.drop m)
      have z1v : bignumVal (mulBaseD (addD (a.take m) (a.drop m)) (addD (b.take m) (b.drop m)))
          = (bignumVal (a.take m) + bignumVal (a.drop m))
            * (bignumVal (b.take m) + bignumVal (b.drop m)) := by
        rw [mulBaseD_val, addD_val, addD_val]
      have tv : bignumVal (subD (subD (mulBaseD (addD (a.take m) (a.drop m))
            (addD (b.take m) (b.drop m))) (mulBaseD (a.take m) (b.take m)))
            (mulBaseD (a.drop m) (b.drop m)))
          = bignumVal (a.take m) * bignumVal (b.drop m)
            + bignumVal (a.drop m) * bignumVal (b.take m) := by
        rw [subD_val, subD_val, z1v, z0v, z2v]
        generalize bignumVal (a.take m) = A0
        generalize bignumVal (a.drop m) = A1
        generalize bignumVal (b.take m) = B0
        generalize bignumVal (b.drop m) = B1
        have : (A0 + A1) * (B0 + B1) = A0 * B0 + A1 * B1 + (A0 * B1 + A1 * B0) := by ring
        omega
      rw [tv, z0v, z2v]
      generalize bignumVal (a.take m) = A0 at *
      generalize bignumVal (a.drop m) = A1 at *
      generalize bignumVal (b.take m) = B0 at *
      generalize bignumVal (b.drop m) = B1 at *
      simp only [mulBaseD, hb, hlen]
      rw [show n + n = 2 * n from by omega]
      refine congrArg (digits (2 * n)) ?_
      rw [va, vb]
      have hp : W ^ (2 * m) = W ^ m * W ^ m := by rw [two_mul, pow_add]
      rw [hp]
      ring

/-- **The value of the Karatsuba product**, for every crossover: `2n` limbs of value
    `value(a) · value(b)`. -/
theorem karaD_val (k : Nat) (a b : List (BitVec 64)) (hb : b.length = a.length) :
    bignumVal (karaD k a b) = bignumVal a * bignumVal b
    ∧ (karaD k a b).length = 2 * a.length := by
  rw [karaD_eq_mulBaseD k a b hb]
  refine ⟨mulBaseD_val a b, ?_⟩
  simp [mulBaseD, hb, two_mul]

/-! ## 4. The kernels' value statements are their denotations -/

open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal_snoc)

/-- **The add kernels.** Words `w` and a carry `c` with the value statement of
    `mpn_add_n_u2_linked_correct` (`value(w) + c · B^n = value(a) + value(b)`, `|w| = |a| = |b|
    = n`) are the denotation `addD a b`. -/
theorem add_denote (a b w : List (BitVec 64)) (c : BitVec 64) (ha : a.length = w.length)
    (hb : b.length = w.length)
    (hv : bignumVal w + c.toNat * W ^ w.length = bignumVal a + bignumVal b) :
    w ++ [c] = addD a b := by
  apply eq_of_val
  · simp [addD, ha, hb]
  · rw [bignumVal_snoc, addD_val, hv]

/-- **The sub kernels.** Words `w` and a borrow `bw` with the value statement of
    `mpn_sub_n_u2_linked_correct` (`value(w) + value(b) = value(a) + bw · B^n`) on
    `value(b) ≤ value(a)` have `bw = 0` and are the denotation `subD a b`. -/
theorem sub_denote (a b w : List (BitVec 64)) (bw : BitVec 64) (ha : a.length = w.length)
    (hle : bignumVal b ≤ bignumVal a)
    (hv : bignumVal w + bignumVal b = bignumVal a + bw.toNat * W ^ w.length) :
    bw.toNat = 0 ∧ w = subD a b := by
  have hw : bignumVal w < W ^ w.length := bignumVal_lt w
  have h0 : bw.toNat = 0 := by
    by_contra hne
    have : W ^ w.length ≤ bw.toNat * W ^ w.length :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    omega
  refine ⟨h0, eq_of_val (by simp [subD, ha]) ?_⟩
  rw [subD_val]
  rw [h0, Nat.zero_mul, Nat.add_zero] at hv
  omega

/-- **The basecase product.** `|a| + |b|` words of value `value(a) · value(b)` (the value
    statement of `mpn_mul_basecase_rt_correct`) are the denotation `mulBaseD a b`. -/
theorem mulBase_denote (a b w : List (BitVec 64)) (hl : w.length = a.length + b.length)
    (hv : bignumVal w = bignumVal a * bignumVal b) : w = mulBaseD a b := by
  apply eq_of_val
  · simp [mulBaseD, hl]
  · rw [mulBaseD_val, hv]

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote
