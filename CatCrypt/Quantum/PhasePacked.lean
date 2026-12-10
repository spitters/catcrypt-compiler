/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.PhaseTower
public import Transfer.Base.RelatedFun

/-!
# Packed integer arithmetic for the cyclotomic field `Z32`

An element of `Z32 = ℚ(ζ₃₂)` with dyadic coefficients is written in flat form `Fx`: sixteen
integer numerators `P` over `1, ζ, …, ζ¹⁵` and the exponent `e` of the shared denominator `2^e`.
The flat form has two encodings:

* `Fx.val : Fx → Z32`, the element `2^(-e) · P(ζ)`;
* `Fx.psi B : Fx → ℤ`, the packed image `P(2^B) · 2^(-e)` modulo `N = 2^(16B) + 1`, reduced to
  the balanced range `[-2^(16B-1), 2^(16B-1)]`.

The map `P ↦ P(2^B)` modulo `N` is a ring homomorphism from `ℤ[1/2][x]/(x¹⁶ + 1)`, since
`(2^B)¹⁶ = -1` and `2` is invertible modulo `N`. So a product of flat forms is one integer product
and one reduction on the packed side, a sum one integer sum. The packed image is not injective;
on flat forms of equal exponent whose `ℓ¹` norms add up to less than `2^(B-1)` it separates
elements, because balanced digits in base `2^B` are unique and `1, ζ, …, ζ¹⁵` are linearly
independent over ℚ.

## Main definitions

* `evalL x P`: Horner evaluation of an integer list at `x` in a commutative ring.
* `addL`, `xmul`, `mulL`: sum, multiplication by `x` and product modulo `x¹⁶ + 1` on lists.
* `Fx`, `Fx.mul`, `Fx.add`, `Fx.neg`, `Fx.l1`: the flat form, its operations and its `ℓ¹` norm.
* `modN B`, `bm B`, `inv2 B`, `pack B`: the modulus `2^(16B) + 1`, the balanced reduction, the
  inverse of 2 and the evaluation at `2^B`.
* `Fx.val`, `Fx.psi B`: the two encodings.

## Main results

The squares of `Transfer.Base.RelatedFun`, with the base `B` a parameter:

* `Fx.val_mul`, `Fx.psi_mul`: products, on lists of length 16.
* `Fx.val_add`, `Fx.psi_add`, `Fx.val_neg`, `Fx.psi_neg`: sums and negation, total.
* `Fx.psi_eq`: on flat forms of length 16 and equal exponent with
  `2 · (‖a‖₁ + ‖b‖₁) < 2^B`, the test `v = w` on packed images decides `a.val = b.val`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.PhasePacked

open Transfer Polynomial

/-! ## Horner evaluation of integer lists -/

section Horner

variable {R : Type*} [CommRing R]

/-- Horner evaluation of an integer list (lowest degree first) at `x`. -/
def evalL (x : R) : List ℤ → R
  | [] => 0
  | c :: cs => (c : R) + x * evalL x cs

/-- Unfolding lemma of `evalL` at the empty list. -/
@[simp] theorem evalL_nil (x : R) : evalL x [] = 0 := rfl

/-- Unfolding lemma of `evalL` at a cons. -/
@[simp] theorem evalL_cons (x : R) (c : ℤ) (cs : List ℤ) :
    evalL x (c :: cs) = (c : R) + x * evalL x cs := rfl

/-- Evaluation of a concatenation. -/
theorem evalL_append (x : R) (l m : List ℤ) :
    evalL x (l ++ m) = evalL x l + x ^ l.length * evalL x m := by
  induction l with
  | nil => simp
  | cons c cs ih => simp only [List.cons_append, evalL_cons, ih, List.length_cons]; ring

/-- A ring homomorphism commutes with evaluation. -/
theorem map_evalL {S : Type*} [CommRing S] (f : R →+* S) (x : R) (l : List ℤ) :
    f (evalL x l) = evalL (f x) l := by
  induction l with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- A list of zeros evaluates to zero. -/
theorem evalL_replicate_zero (x : R) (n : ℕ) : evalL x (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih]

/-- Evaluation of a scaled list. -/
theorem evalL_map_mul (x : R) (a : ℤ) (l : List ℤ) :
    evalL x (l.map (a * ·)) = (a : R) * evalL x l := by
  induction l with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons, evalL_cons, ih]; push_cast; ring

/-- Evaluation of a negated list. -/
theorem evalL_map_neg (x : R) (l : List ℤ) : evalL x (l.map (- ·)) = -evalL x l := by
  induction l with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons, evalL_cons, ih]; push_cast; ring

/-- Coefficientwise sum of integer lists, the shorter one padded with zeros. -/
def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q

/-- Evaluation of a coefficientwise sum. -/
theorem evalL_addL (x : R) (p q : List ℤ) : evalL x (addL p q) = evalL x p + evalL x q := by
  induction p generalizing q with
  | nil => simp [addL]
  | cons a p ih =>
    cases q with
    | nil => simp [addL]
    | cons b q => simp only [addL, evalL_cons, ih]; push_cast; ring

/-- The length of a coefficientwise sum. -/
theorem length_addL (p q : List ℤ) : (addL p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [addL]
  | cons a p ih =>
    cases q with
    | nil => simp [addL]
    | cons b q => simp [addL, ih, Nat.succ_max_succ]

/-- Multiplication by `x` modulo `x¹⁶ + 1` on a list of length 16: a negacyclic shift. -/
def xmul (l : List ℤ) : List ℤ := -(l.getLastD 0) :: l.dropLast

/-- The negacyclic shift has length 16 on a list of length 16. -/
theorem length_xmul (l : List ℤ) (hl : l.length = 16) : (xmul l).length = 16 := by
  simp [xmul, hl]

/-- The negacyclic shift is multiplication by a root of `x¹⁶ + 1`. -/
theorem evalL_xmul (x : R) (hx : x ^ 16 = -1) (l : List ℤ) (hl : l.length = 16) :
    evalL x (xmul l) = x * evalL x l := by
  have hne : l ≠ [] := by rintro rfl; simp at hl
  obtain ⟨l', c, rfl⟩ : ∃ l' c, l = l' ++ [c] :=
    ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have h' : l'.length = 15 := by simpa using hl
  simp only [xmul, List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_singleton,
    Option.some_or, Option.getD_some, List.dropLast_concat, evalL_cons, evalL_append, h',
    evalL_nil]
  push_cast
  linear_combination (-(c : R)) * hx

/-- The product modulo `x¹⁶ + 1` of two integer lists, by the schoolbook recursion on the
first factor. -/
def mulL : List ℤ → List ℤ → List ℤ
  | [], _ => List.replicate 16 0
  | a :: p, q => addL (q.map (a * ·)) (xmul (mulL p q))

/-- The product has length 16 when the second factor has. -/
theorem length_mulL (p q : List ℤ) (hq : q.length = 16) : (mulL p q).length = 16 := by
  induction p with
  | nil => simp [mulL]
  | cons a p ih => simp [mulL, length_addL, length_xmul _ ih, hq]

/-- The list product evaluates to the product at a root of `x¹⁶ + 1`. -/
theorem evalL_mulL (x : R) (hx : x ^ 16 = -1) (p q : List ℤ) (hq : q.length = 16) :
    evalL x (mulL p q) = evalL x p * evalL x q := by
  induction p with
  | nil => simp [mulL]
  | cons a p ih =>
    simp only [mulL, evalL_addL, evalL_map_mul, evalL_xmul x hx _ (length_mulL p q hq), ih,
      evalL_cons]
    ring

end Horner

/-! ## The `ℓ¹` norm of integer lists -/

/-- The `ℓ¹` norm of an integer list. -/
def l1L (l : List ℤ) : ℕ := (l.map Int.natAbs).sum

/-- The norm of a cons. -/
theorem l1L_cons (c : ℤ) (l : List ℤ) : l1L (c :: l) = c.natAbs + l1L l := by
  simp [l1L]

/-- The norm of a concatenation. -/
theorem l1L_append (l m : List ℤ) : l1L (l ++ m) = l1L l + l1L m := by
  simp [l1L]

/-- The norm is subadditive for the coefficientwise sum. -/
theorem l1L_addL (p q : List ℤ) : l1L (addL p q) ≤ l1L p + l1L q := by
  induction p generalizing q with
  | nil => simp [addL, l1L]
  | cons a p ih =>
    cases q with
    | nil => simp [addL, l1L]
    | cons b q =>
      simp only [addL, l1L_cons]
      have := Int.natAbs_add_le a b
      have := ih q
      omega

/-- The norm of a scaled list. -/
theorem l1L_map_mul (a : ℤ) (l : List ℤ) : l1L (l.map (a * ·)) = a.natAbs * l1L l := by
  induction l with
  | nil => simp [l1L]
  | cons c cs ih => simp only [List.map_cons, l1L_cons, ih, Int.natAbs_mul]; ring

/-- The negacyclic shift keeps the norm. -/
theorem l1L_xmul (l : List ℤ) : l1L (xmul l) = l1L l := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', c, rfl⟩
  · simp [xmul, l1L]
  · simp [xmul, l1L]
    omega

/-- The norm is submultiplicative for the product modulo `x¹⁶ + 1`. -/
theorem l1L_mulL (p q : List ℤ) : l1L (mulL p q) ≤ l1L p * l1L q := by
  induction p with
  | nil => simp [mulL, l1L]
  | cons a p ih =>
    have h := l1L_addL (q.map (a * ·)) (xmul (mulL p q))
    rw [l1L_map_mul, l1L_xmul] at h
    simp only [mulL, l1L_cons]
    nlinarith

/-! ## The flat form -/

/-- Flat form: numerators of the coefficients at `1, ζ, …, ζ¹⁵` and the exponent of the shared
denominator `2^e`. -/
structure Fx where
  /-- The numerators, lowest power first. -/
  P : List ℤ
  /-- The exponent of the denominator. -/
  e : ℕ

namespace Fx

/-- The negacyclic product of flat forms. -/
def mul (a b : Fx) : Fx := ⟨mulL a.P b.P, a.e + b.e⟩

/-- The sum of flat forms, over the larger of the two denominators. -/
def add (a b : Fx) : Fx :=
  ⟨addL (a.P.map ((2 : ℤ) ^ (max a.e b.e - a.e) * ·))
    (b.P.map ((2 : ℤ) ^ (max a.e b.e - b.e) * ·)), max a.e b.e⟩

/-- The negation of a flat form. -/
def neg (a : Fx) : Fx := ⟨a.P.map (- ·), a.e⟩

/-- The `ℓ¹` norm of the numerators. -/
def l1 (a : Fx) : ℕ := l1L a.P

/-- The norm is submultiplicative for the product of flat forms. -/
theorem l1_mul_le (a b : Fx) : (a.mul b).l1 ≤ a.l1 * b.l1 :=
  l1L_mulL a.P b.P

/-- The product has length 16 when the second factor has. -/
theorem length_mul (a b : Fx) (hb : b.P.length = 16) : (a.mul b).P.length = 16 :=
  length_mulL a.P b.P hb

end Fx

/-! ## The encoding into `Z32` -/

open PhaseData PhaseRing

/-- The element of `Z32` a flat form denotes: `2^(-e) · P(ζ₃₂)`. -/
def Fx.val (a : Fx) : Z32 := ofRat (1 / (2 : ℚ) ^ a.e) * evalL (zeta : Z32) a.P

/-- The image of `Fx.val` in ℂ. -/
theorem toComplex_val (a : Fx) :
    toComplex (F := Z32) a.val = (1 / (2 : ℂ) ^ a.e) * evalL (rootC 5) a.P := by
  have hz : toComplex (F := Z32) zeta = rootC 5 := toComplex_zeta
  simp only [Fx.val, map_mul, toComplex_ofRat, map_evalL, hz]
  push_cast
  ring

/-- `rootC 5` is a root of `x¹⁶ + 1`. -/
theorem rootC_five_pow : rootC 5 ^ 16 = -1 := by
  have h4 : rootC 5 ^ 16 = rootC 1 := by
    rw [show 16 = 2 * 2 * 2 * 2 from rfl, pow_mul, pow_mul, pow_mul, rootC_succ_sq, rootC_succ_sq,
      rootC_succ_sq, rootC_succ_sq]
  rw [h4]
  exact (by simpa using rootC_prim 1 : IsPrimitiveRoot (rootC 1) 2).eq_neg_one_of_two_right

/-- `2^(k-m) / 2^k = 1 / 2^m` for `m ≤ k`. -/
theorem two_pow_sub_div (k m : ℕ) (h : m ≤ k) :
    (1 / (2 : ℂ) ^ k) * (2 : ℂ) ^ (k - m) = 1 / (2 : ℂ) ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add]
  field_simp

/-- Products: the flat product denotes the product of `Z32`. -/
instance Fx.val_mul : RelatedFun2On Fx.val Fx.val Fx.val
    (fun a b => a.P.length = 16 ∧ b.P.length = 16) Fx.mul (· * ·) where
  comm a b h := by
    apply toComplex_injective (F := Z32)
    rw [map_mul, toComplex_val, toComplex_val, toComplex_val]
    simp only [Fx.mul, evalL_mulL _ rootC_five_pow _ _ h.2, pow_add]
    field_simp

/-- Sums: the flat sum denotes the sum of `Z32`. -/
instance Fx.val_add : RelatedFun2 Fx.val Fx.val Fx.val Fx.add (· + ·) where
  comm a b := by
    apply toComplex_injective (F := Z32)
    rw [map_add, toComplex_val, toComplex_val, toComplex_val]
    simp only [Fx.add, evalL_addL, evalL_map_mul]
    push_cast
    linear_combination evalL (rootC 5) a.P * two_pow_sub_div _ _ (le_max_left a.e b.e) +
      evalL (rootC 5) b.P * two_pow_sub_div _ _ (le_max_right a.e b.e)

/-- Negation: the flat negation denotes the negation of `Z32`. -/
instance Fx.val_neg : RelatedFun Fx.val Fx.val Fx.neg (- ·) where
  comm a := by
    apply toComplex_injective (F := Z32)
    rw [map_neg, toComplex_val, toComplex_val]
    simp only [Fx.neg, evalL_map_neg]
    ring

/-! ## The packed encoding -/

/-- The modulus `2^(16B) + 1`. -/
def modN (B : ℕ) : ℕ := 2 ^ (16 * B) + 1

/-- Half the modulus, rounded down: `2^(16B-1)`. -/
def half (B : ℕ) : ℤ := 2 ^ (16 * B - 1)

/-- The balanced reduction modulo `2^(16B) + 1`, into `[-2^(16B-1), 2^(16B-1)]`. -/
def bm (B : ℕ) (v : ℤ) : ℤ := (v + half B) % (modN B : ℤ) - half B

/-- The inverse of 2 modulo `2^(16B) + 1`, for `1 ≤ B`. -/
def inv2 (B : ℕ) : ℤ := half B + 1

/-- The packed value of a numerator list: its evaluation at `2^B`. -/
def pack (B : ℕ) (P : List ℤ) : ℤ := evalL ((2 : ℤ) ^ B) P

/-- The packed image of a flat form: `P(2^B) · 2^(-e)`, balanced modulo `2^(16B) + 1`. -/
def Fx.psi (B : ℕ) (a : Fx) : ℤ := bm B (pack B a.P * inv2 B ^ a.e)

section Packed

variable (B : ℕ)

/-- The modulus is `2 · half + 1`. -/
theorem modN_eq [NeZero B] : (modN B : ℤ) = 2 * half B + 1 := by
  have hB := NeZero.pos B
  have h : 16 * B = (16 * B - 1) + 1 := by omega
  simp only [modN, half]
  push_cast
  rw [h, pow_succ, Nat.add_sub_cancel]
  ring

/-- The balanced reduction does not change the residue. -/
theorem bm_cast (v : ℤ) : ((bm B v : ℤ) : ZMod (modN B)) = v := by
  simp only [bm]
  push_cast [ZMod.intCast_mod]
  ring

/-- Two balanced reductions agree exactly when the residues agree. -/
theorem bm_eq_iff (v w : ℤ) : bm B v = bm B w ↔ (v : ZMod (modN B)) = w := by
  constructor
  · intro h
    rw [← bm_cast B v, ← bm_cast B w, h]
  · intro h
    have h' := ((ZMod.intCast_eq_intCast_iff v w _).1 h).add_right (half B)
    simp only [bm]
    rw [h'.eq]

/-- The range of the balanced reduction. -/
theorem bm_bounds [NeZero B] (v : ℤ) : -half B ≤ bm B v ∧ bm B v ≤ half B := by
  have hN := modN_eq B
  have hh : (0 : ℤ) < half B := by unfold half; positivity
  have hpos : (0 : ℤ) < modN B := by omega
  have h1 := Int.emod_nonneg (v + half B) hpos.ne'
  have h2 := Int.emod_lt_of_pos (v + half B) hpos
  simp only [bm]
  omega

/-- A value in the balanced range with the residue of `v` is the balanced reduction of `v`. -/
theorem bm_eq_of_bounds [NeZero B] (v w : ℤ) (h1 : -half B ≤ w) (h2 : w ≤ half B)
    (h : (w : ZMod (modN B)) = v) : bm B v = w := by
  have hN := modN_eq B
  have hw : bm B w = w := by
    simp only [bm]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  rw [← hw, bm_eq_iff, h]

/-- `(2^B)¹⁶ = -1` modulo `2^(16B) + 1`. -/
theorem two_pow_pow : ((2 : ZMod (modN B)) ^ B) ^ 16 = -1 := by
  have h : ((modN B : ℕ) : ZMod (modN B)) = 0 := ZMod.natCast_self _
  change ((2 ^ (16 * B) + 1 : ℕ) : ZMod (modN B)) = 0 at h
  push_cast at h
  rw [← pow_mul, mul_comm]
  linear_combination h

/-- `2 · inv2 = 1` modulo `2^(16B) + 1`. -/
theorem two_mul_inv2 [NeZero B] : (2 : ZMod (modN B)) * (inv2 B : ZMod (modN B)) = 1 := by
  have h : ((modN B : ℤ) : ZMod (modN B)) = 0 := by
    rw [Int.cast_natCast]; exact ZMod.natCast_self _
  rw [modN_eq B] at h
  push_cast at h
  simp only [inv2]
  push_cast
  linear_combination h

/-- The residue of a packed value is the evaluation at `2^B` in `ZMod (modN B)`. -/
theorem pack_cast (P : List ℤ) :
    ((pack B P : ℤ) : ZMod (modN B)) = evalL ((2 : ZMod (modN B)) ^ B) P := by
  have h := map_evalL (Int.castRingHom (ZMod (modN B))) ((2 : ℤ) ^ B) P
  simpa [pack] using h

/-- The residue of a packed image. -/
theorem psi_cast (a : Fx) : ((a.psi B : ℤ) : ZMod (modN B)) =
    evalL ((2 : ZMod (modN B)) ^ B) a.P * (inv2 B : ZMod (modN B)) ^ a.e := by
  simp only [Fx.psi, bm_cast]
  push_cast [pack_cast]
  ring

/-- `2^(k-m) · inv2^k = inv2^m` modulo `2^(16B) + 1`, for `m ≤ k`. -/
theorem two_pow_mul_inv2_pow [NeZero B] (k m : ℕ) (h : m ≤ k) :
    (2 : ZMod (modN B)) ^ (k - m) * (inv2 B : ZMod (modN B)) ^ k =
      (inv2 B : ZMod (modN B)) ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_left_comm, ← mul_pow, two_mul_inv2, one_pow,
    mul_one]

end Packed

/-- Products: the packed image of a flat product is one integer product and one reduction. -/
instance Fx.psi_mul (B : ℕ) : RelatedFun2On (Fx.psi B) (Fx.psi B) (Fx.psi B)
    (fun a b => a.P.length = 16 ∧ b.P.length = 16) Fx.mul (fun v w => bm B (v * w)) where
  comm a b h := by
    simp only [Fx.psi, bm_eq_iff]
    push_cast [bm_cast, pack_cast]
    simp only [Fx.mul, evalL_mulL _ (two_pow_pow B) _ _ h.2, pow_add]
    ring

/-- Sums: the packed image of a flat sum is one integer sum and one reduction. -/
instance Fx.psi_add (B : ℕ) [NeZero B] : RelatedFun2 (Fx.psi B) (Fx.psi B) (Fx.psi B)
    Fx.add (fun v w => bm B (v + w)) where
  comm a b := by
    simp only [Fx.psi, bm_eq_iff]
    push_cast [bm_cast, pack_cast]
    simp only [Fx.add, evalL_addL, evalL_map_mul]
    push_cast
    linear_combination
      evalL ((2 : ZMod (modN B)) ^ B) a.P * two_pow_mul_inv2_pow B _ _ (le_max_left a.e b.e) +
      evalL ((2 : ZMod (modN B)) ^ B) b.P * two_pow_mul_inv2_pow B _ _ (le_max_right a.e b.e)

/-- Negation: the packed image of a flat negation is the integer negation. -/
instance Fx.psi_neg (B : ℕ) [NeZero B] : RelatedFun (Fx.psi B) (Fx.psi B) Fx.neg (- ·) where
  comm a := by
    have hb := bm_bounds B (pack B a.P * inv2 B ^ a.e)
    refine bm_eq_of_bounds B _ _ (by simp only [Fx.psi]; omega) (by simp only [Fx.psi]; omega) ?_
    push_cast [psi_cast]
    simp only [Fx.neg, pack_cast, evalL_map_neg]
    ring

/-! ## Separation -/

/-- The coefficients of the polynomial with numerator list `P`. -/
theorem coeff_evalL_X (P : List ℤ) (i : ℕ) :
    (evalL (X : ℚ[X]) P).coeff i = (P.getD i 0 : ℚ) := by
  induction P generalizing i with
  | nil => simp
  | cons c cs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [evalL_cons, Polynomial.coeff_add, Polynomial.coeff_X_mul, ih,
        ← Polynomial.C_eq_intCast, Polynomial.coeff_C_succ]
      simp

/-- The degree of `rootC 5` over ℚ is 16. -/
theorem natDegree_minpoly_rootC_five : (minpoly ℚ (rootC 5)).natDegree = 16 := by
  rw [← Polynomial.cyclotomic_eq_minpoly_rat (rootC_prim 5) (by positivity),
    Polynomial.natDegree_cyclotomic]
  decide

/-- `1, ζ, …, ζ¹⁵` are linearly independent over ℚ: two integer lists of length 16 with the
same value at `rootC 5` are equal. -/
theorem eq_of_evalL_rootC (P Q : List ℤ) (hP : P.length = 16) (hQ : Q.length = 16)
    (h : evalL (rootC 5) P = evalL (rootC 5) Q) : P = Q := by
  set D : ℚ[X] := evalL X P - evalL X Q with hD
  have hcoeff : ∀ i, D.coeff i = (P.getD i 0 : ℚ) - (Q.getD i 0 : ℚ) := by
    intro i; simp [hD, coeff_evalL_X]
  have haeval : aeval (rootC 5) D = 0 := by
    have hm := fun l => map_evalL (aeval (R := ℚ) (rootC 5)).toRingHom X l
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at hm
    rw [hD, map_sub, hm, hm, h, sub_self]
  have hD0 : D = 0 := by
    by_contra hne
    have hle := minpoly.degree_le_of_ne_zero ℚ (rootC 5) hne haeval
    have hlt : D.degree < (16 : ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [hcoeff]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show P.length ≤ m by omega),
        List.getElem?_eq_none (show Q.length ≤ m by omega)]
    have h16 : (minpoly ℚ (rootC 5)).degree = (16 : ℕ) := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero (rootC_isIntegral 5)),
        natDegree_minpoly_rootC_five]
    rw [h16] at hle
    exact absurd (hle.trans_lt hlt) (lt_irrefl _)
  apply List.ext_getElem (hP.trans hQ.symm)
  intro i hi hi'
  have h1 := hcoeff i
  rw [hD0, coeff_zero] at h1
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hi', Option.getD_some] at h1
  exact_mod_cast (sub_eq_zero.1 h1.symm)

/-- On flat forms of length 16 and equal exponent, the values agree exactly when the numerator
lists do. -/
theorem val_eq_iff (a b : Fx) (ha : a.P.length = 16) (hb : b.P.length = 16) (he : a.e = b.e) :
    a.val = b.val ↔ a.P = b.P := by
  constructor
  · intro h
    have h' := congrArg (toComplex (F := Z32)) h
    rw [toComplex_val, toComplex_val, he] at h'
    exact eq_of_evalL_rootC _ _ ha hb (mul_left_cancel₀ (by simp) h')
  · intro h
    simp only [Fx.val, h, he]

/-- The Horner bound: `|P(X)| · X ≤ ‖P‖₁ · X^(length P)` for `1 ≤ X`. -/
theorem abs_evalL_mul_le (X : ℤ) (hX : 1 ≤ X) (l : List ℤ) :
    |evalL X l| * X ≤ (l1L l : ℤ) * X ^ l.length := by
  induction l with
  | nil => simp [l1L]
  | cons c cs ih =>
    have hc : (l1L (c :: cs) : ℤ) = |c| + l1L cs := by
      simp [l1L]
    rw [hc, evalL_cons, List.length_cons]
    have hpow : X ≤ X ^ (cs.length + 1) := le_self_pow₀ hX (by omega)
    have habs : |c + X * evalL X cs| ≤ |c| + X * |evalL X cs| := by
      calc |c + X * evalL X cs| ≤ |c| + |X * evalL X cs| := abs_add_le _ _
        _ = |c| + X * |evalL X cs| := by rw [abs_mul, abs_of_pos (show (0 : ℤ) < X by omega)]
    have hc0 : 0 ≤ |c| := abs_nonneg c
    calc |c + X * evalL X cs| * X ≤ (|c| + X * |evalL X cs|) * X :=
          mul_le_mul_of_nonneg_right habs (by omega)
      _ = |c| * X + X * (|evalL X cs| * X) := by ring
      _ ≤ |c| * X ^ (cs.length + 1) + X * ((l1L cs : ℤ) * X ^ cs.length) := by
          gcongr
      _ = (|c| + l1L cs) * X ^ (cs.length + 1) := by ring

/-- Balanced digits in base `X` are unique: lists of equal length whose `ℓ¹` norms add up to
less than `X / 2` and with the same value at `X` are equal. -/
theorem eq_of_evalL_eq (X : ℤ) (hX : 0 < X) (P Q : List ℤ) (hlen : P.length = Q.length)
    (hb : 2 * ((l1L P : ℤ) + l1L Q) < X) (h : evalL X P = evalL X Q) : P = Q := by
  induction P generalizing Q with
  | nil => cases Q with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases Q with
    | nil => simp at hlen
    | cons d ds =>
      have hc : (l1L (c :: cs) : ℤ) = |c| + l1L cs := by simp [l1L]
      have hd : (l1L (d :: ds) : ℤ) = |d| + l1L ds := by simp [l1L]
      rw [hc, hd] at hb
      simp only [evalL_cons] at h
      have h0 : (0 : ℤ) ≤ l1L cs := by positivity
      have h0' : (0 : ℤ) ≤ l1L ds := by positivity
      have hcd : c = d := by
        have hdvd : X ∣ c - d := ⟨evalL X ds - evalL X cs, by linear_combination h⟩
        have hlt : |c - d| < X := by
          calc |c - d| ≤ |c| + |d| := abs_sub _ _
            _ < X := by omega
        exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd hlt)
      subst hcd
      have hs : evalL X cs = evalL X ds := mul_left_cancel₀ hX.ne' (by linear_combination h)
      rw [ih ds (by simpa using hlen) (by have := abs_nonneg c; omega) hs]

/-- On flat forms of length 16 and equal exponent with `2 · (‖a‖₁ + ‖b‖₁) < 2^B`, the packed
images agree exactly when the numerator lists do. -/
theorem psi_eq_iff (B : ℕ) (a b : Fx) (ha : a.P.length = 16) (hb : b.P.length = 16)
    (he : a.e = b.e) (hl : 2 * (a.l1 + b.l1) < 2 ^ B) : a.psi B = b.psi B ↔ a.P = b.P := by
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · subst hB0
    have h0 : a.l1 = 0 ∧ b.l1 = 0 := by simp at hl; omega
    have hz : ∀ l : List ℤ, l1L l = 0 → l = List.replicate l.length 0 := by
      intro l hl0
      rw [List.eq_replicate_iff]
      refine ⟨rfl, fun x hx => ?_⟩
      have := (List.sum_eq_zero_iff.1 hl0) x.natAbs (List.mem_map_of_mem hx)
      omega
    have hPQ : a.P = b.P := by
      rw [hz a.P h0.1, hz b.P h0.2, ha, hb]
    exact iff_of_true (by simp only [Fx.psi, hPQ, he]) hPQ
  have : NeZero B := ⟨hBpos.ne'⟩
  constructor
  · intro h
    have h1 : ((pack B a.P : ℤ) : ZMod (modN B)) = (pack B b.P : ℤ) := by
      have h' := congrArg (fun v : ℤ => (v : ZMod (modN B)) * 2 ^ a.e) h
      simp only [psi_cast, ← he, pack_cast] at h' ⊢
      have hu : (inv2 B : ZMod (modN B)) ^ a.e * 2 ^ a.e = 1 := by
        rw [← mul_pow, mul_comm, two_mul_inv2, one_pow]
      linear_combination h' + (evalL ((2 : ZMod (modN B)) ^ B) b.P -
        evalL ((2 : ZMod (modN B)) ^ B) a.P) * hu
    have hdvd : (modN B : ℤ) ∣ pack B b.P - pack B a.P :=
      ((ZMod.intCast_eq_intCast_iff _ _ _).1 h1).dvd
    have hl' : 2 * ((l1L a.P : ℤ) + l1L b.P) < 2 ^ B := by
      have := (Nat.cast_lt (α := ℤ)).2 hl
      push_cast at this
      exact this
    set X : ℤ := 2 ^ B with hXdef
    have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
    have hA := abs_evalL_mul_le X hX a.P
    have hB := abs_evalL_mul_le X hX b.P
    rw [ha] at hA
    rw [hb] at hB
    have hN : (modN B : ℤ) = X ^ 16 + 1 := by
      simp only [modN, hXdef]; push_cast; ring
    have hX16 : 0 < X ^ 16 := by positivity
    have hdiff : |pack B b.P - pack B a.P| < modN B := by
      have hsub : |pack B b.P - pack B a.P| ≤ |pack B b.P| + |pack B a.P| := abs_sub _ _
      have hmul : |pack B b.P - pack B a.P| * X * 2 < X ^ 16 * X := by
        simp only [pack] at hsub ⊢
        nlinarith
      have : |pack B b.P - pack B a.P| * 2 < X ^ 16 := by nlinarith
      rw [hN]; nlinarith [abs_nonneg (pack B b.P - pack B a.P)]
    have hpk : pack B a.P = pack B b.P :=
      (sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd hdiff)).symm
    exact eq_of_evalL_eq X (by omega) a.P b.P (ha.trans hb.symm) hl' hpk
  · intro h
    simp only [Fx.psi, h, he]

/-- Equality: on flat forms of length 16 and equal exponent with `2 · (‖a‖₁ + ‖b‖₁) < 2^B`,
equality of the packed images decides equality in `Z32`. The base `B` occurs only in the
encodings and the guard, which are out-parameters of `RelatedFun2On`, so the square is an
instance term for each `B`, to be introduced with `have := Fx.psi_eq B`. -/
theorem Fx.psi_eq (B : ℕ) : RelatedFun2On (Fx.psi B) (Fx.psi B) (id : Bool → Bool)
    (fun a b => a.P.length = 16 ∧ b.P.length = 16 ∧ a.e = b.e ∧ 2 * (a.l1 + b.l1) < 2 ^ B)
    (fun a b => decide (a.val = b.val)) (fun v w => decide (v = w)) where
  comm a b h := by
    obtain ⟨ha, hb, he, hl⟩ := h
    simp only [id]
    exact decide_eq_decide.2 ((val_eq_iff a b ha hb he).trans (psi_eq_iff B a b ha hb he hl).symm)

end CatCrypt.Quantum.PhasePacked
