/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote

@[expose] public section

set_option autoImplicit false

/-!
# The basecase product row by row over the `addmul_1` denotation

`mpn_addmul_1_u2_linked_correct` states that the `addmul_1` kernel leaves in `rp[0..n)` and
`%rax` the words and carry limb of `value(rp) + value(up) · v`; as for the other kernels
(`MpnKaratsubaDenote.add_denote`), such words are the `n + 1` digits of that value
(`addmul_denote`), the denotation `addmulD`. GMP's `mpn_mul_basecase` computes the product
row by row: `rp[j + n] = mpn_addmul_1(rp + j, up, n, vp[j])` for `j < m`, from `rp` zero.
`rowsD a b` is that schedule over the denotation: row `j` replaces the window `acc[j, j + n]`
(`n + 1` words) by `addmulD` of the window's low `n` words, `a` and `b[j]`.

## Main results

* `addmul_denote`: words and a carry limb satisfying the value statement of the linked
  `addmul_1` theorem are the denotation `addmulD`.
* `rowStep_val`: one row adds `value(a) · b[j] · B^j` and keeps the length.
* `rowsD_eq_mulBaseD`: the row-by-row product is the basecase denotation `mulBaseD a b`, the
  `|a| + |b|` digits of `value(a) · value(b)`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsDenote

open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal bignumVal_lt bignumVal_take_drop
  bignumVal_snoc)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote

/-- The `addmul_1` denotation: the `|u| + 1` digits of `value(r) + value(u) · v`. -/
def addmulD (r u : List (BitVec 64)) (v : BitVec 64) : List (BitVec 64) :=
  digits (u.length + 1) (bignumVal r + bignumVal u * v.toNat)

/-- **The `addmul_1` kernel.** Words `w` (`|w| = |r| = |u|`) and a carry limb `c` with
    `value(w) + c · B^n = value(r) + value(u) · v` are the denotation `addmulD r u v`. -/
theorem addmul_denote (r u w : List (BitVec 64)) (v c : BitVec 64) (hu : u.length = w.length)
    (hv : bignumVal w + c.toNat * W ^ w.length = bignumVal r + bignumVal u * v.toNat) :
    w ++ [c] = addmulD r u v := by
  apply eq_of_val
  · simp [addmulD, hu]
  · rw [bignumVal_snoc, hv, addmulD]
    apply (digits_val _).symm
    rw [← hv, hu, show W ^ (w.length + 1) = W * W ^ w.length from pow_succ' W _]
    have hw : bignumVal w < W ^ w.length := bignumVal_lt w
    have h1 : bignumVal w + c.toNat * W ^ w.length < (c.toNat + 1) * W ^ w.length := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (c.toNat + 1) * W ^ w.length ≤ W * W ^ w.length :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt c.isLt)
    omega

/-- The value of `r + u · v` fits the `|u| + 1` digits when `r` has `|u|` words. -/
theorem addmulD_val (r u : List (BitVec 64)) (v : BitVec 64) (hr : r.length = u.length) :
    bignumVal (addmulD r u v) = bignumVal r + bignumVal u * v.toNat := by
  apply digits_val
  have h1 : bignumVal r < W ^ u.length := hr ▸ bignumVal_lt r
  have h2 : bignumVal u < W ^ u.length := bignumVal_lt u
  have h4 : bignumVal u * v.toNat ≤ W ^ u.length * (W - 1) :=
    Nat.mul_le_mul (Nat.le_of_lt h2) (Nat.le_sub_one_of_lt v.isLt)
  have h5 : W ^ u.length * (W - 1) + W ^ u.length = W ^ u.length * W := by
    rw [Nat.mul_sub_one]
    have : W ^ u.length ≤ W ^ u.length * W := Nat.le_mul_of_pos_right _ (by norm_num)
    omega
  rw [pow_succ]
  omega

/-- Row `j`: the window `acc[j, j + n]` replaced by `addmulD` of its low `n` words. -/
def rowStep (a acc : List (BitVec 64)) (v : BitVec 64) (j : Nat) : List (BitVec 64) :=
  acc.take j ++ addmulD ((acc.drop j).take a.length) a v ++ acc.drop (j + a.length + 1)

/-- The rows `0 .. j - 1` from the zero accumulator of `|a| + |b|` words. -/
def rowsUpTo (a b : List (BitVec 64)) : Nat → List (BitVec 64)
  | 0 => List.replicate (a.length + b.length) 0#64
  | j + 1 => rowStep a (rowsUpTo a b j) (b.getD j 0#64) j

/-- **The row-by-row product over the `addmul_1` denotation.** -/
def rowsD (a b : List (BitVec 64)) : List (BitVec 64) := rowsUpTo a b b.length

theorem bignumVal_replicate_zero : ∀ n : Nat, bignumVal (List.replicate n 0#64) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, bignumVal, bignumVal_replicate_zero n]

theorem bignumVal_append (x y : List (BitVec 64)) :
    bignumVal (x ++ y) = bignumVal x + W ^ x.length * bignumVal y := by
  have := bignumVal_take_drop x.length (x ++ y)
  rw [List.take_left, List.drop_left] at this
  exact this

/-- **One row** adds `value(a) · v · B^j` and keeps the length, on an accumulator of value below
    `B^(j + n)`. -/
theorem rowStep_val (a acc : List (BitVec 64)) (v : BitVec 64) (j : Nat)
    (hl : j + a.length + 1 ≤ acc.length) (hv : bignumVal acc < W ^ (j + a.length)) :
    bignumVal (rowStep a acc v j) = bignumVal acc + bignumVal a * v.toNat * W ^ j
    ∧ (rowStep a acc v j).length = acc.length := by
  have hd := bignumVal_take_drop j acc
  have hd2 := bignumVal_take_drop a.length (acc.drop j)
  have hd3 := bignumVal_take_drop 1 ((acc.drop j).drop a.length)
  have ltake : (acc.take j).length = j := by simp [List.length_take]; omega
  have lmid : ((acc.drop j).take a.length).length = a.length := by
    simp [List.length_take, List.length_drop]; omega
  -- the words from `j + n` on are zero
  have hz : bignumVal ((acc.drop j).drop a.length) = 0 := by
    have hlt : bignumVal (acc.take j) + W ^ j * (bignumVal ((acc.drop j).take a.length)
        + W ^ a.length * bignumVal ((acc.drop j).drop a.length)) < W ^ (j + a.length) := by
      rw [← hd2, ← hd]; exact hv
    by_contra hne
    have h1 : W ^ (j + a.length) ≤ W ^ j * (W ^ a.length * bignumVal ((acc.drop j).drop a.length)) := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne))
    have h2 : W ^ j * (W ^ a.length * bignumVal ((acc.drop j).drop a.length))
        ≤ W ^ j * (bignumVal ((acc.drop j).take a.length)
          + W ^ a.length * bignumVal ((acc.drop j).drop a.length)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hz2 : bignumVal (acc.drop (j + a.length + 1)) = 0 := by
    have : acc.drop (j + a.length + 1) = (((acc.drop j).drop a.length).drop 1) := by
      simp [List.drop_drop, Nat.add_comm, Nat.add_left_comm]
    rw [this]
    rw [hz] at hd3
    have h0 : (2 ^ 64 : Nat) ^ 1 * bignumVal (((acc.drop j).drop a.length).drop 1) = 0 := by
      omega
    rcases Nat.mul_eq_zero.mp h0 with h | h
    · exact absurd h (by norm_num)
    · exact h
  refine ⟨?_, ?_⟩
  · rw [rowStep, bignumVal_append, bignumVal_append, ltake, List.length_append, ltake]
    rw [addmulD_val _ _ _ lmid, hz2, Nat.mul_zero, Nat.add_zero]
    rw [hd, hd2, hz, Nat.mul_zero, Nat.add_zero]
    have hlen : (addmulD ((acc.drop j).take a.length) a v).length = a.length + 1 := by
      simp [addmulD]
    ring
  · simp only [rowStep, List.length_append, List.length_take, List.length_drop, addmulD,
      digits_length]
    omega

/-- The invariant of the rows: after `j ≤ |b|` rows the accumulator has `|a| + |b|` words and
    the value `value(a) · value(b[0..j))`. -/
theorem rowsUpTo_val (a b : List (BitVec 64)) :
    ∀ j, j ≤ b.length → (rowsUpTo a b j).length = a.length + b.length
      ∧ bignumVal (rowsUpTo a b j) = bignumVal a * bignumVal (b.take j) := by
  intro j
  induction j with
  | zero => intro _; simp [rowsUpTo, bignumVal_replicate_zero, bignumVal]
  | succ j ih =>
      intro hj
      obtain ⟨hl, hv⟩ := ih (by omega)
      have hb : b.take (j + 1) = b.take j ++ [b.getD j 0#64] := by
        rw [List.take_add_one, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem (by omega)]
        simp
      have hlt : bignumVal (rowsUpTo a b j) < W ^ (j + a.length) := by
        rw [hv, pow_add, Nat.mul_comm (W ^ j)]
        have h1 : bignumVal (b.take j) < W ^ j := by
          have := bignumVal_lt (b.take j)
          rw [List.length_take, Nat.min_eq_left (by omega : j ≤ b.length)] at this
          exact this
        have h2 : bignumVal a < W ^ a.length := bignumVal_lt a
        exact Nat.mul_lt_mul'' h2 h1
      obtain ⟨rv, rl⟩ := rowStep_val a (rowsUpTo a b j) (b.getD j 0#64) j (by omega) hlt
      refine ⟨by simp only [rowsUpTo]; rw [rl, hl], ?_⟩
      simp only [rowsUpTo]
      rw [rv, hv, hb, bignumVal_snoc]
      have : (b.take j).length = j := by simp [List.length_take]; omega
      rw [this]
      ring

/-- **The basecase by rows of `addmul_1` is the basecase product.** For all operands, the
    row-by-row schedule over the `addmul_1` denotation is `mulBaseD a b`: the `|a| + |b|` digits
    of `value(a) · value(b)`. -/
theorem rowsD_eq_mulBaseD (a b : List (BitVec 64)) : rowsD a b = mulBaseD a b := by
  obtain ⟨hl, hv⟩ := rowsUpTo_val a b b.length le_rfl
  apply mulBase_denote a b _ hl
  show bignumVal (rowsUpTo a b b.length) = _
  rw [hv, List.take_length]

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsDenote
