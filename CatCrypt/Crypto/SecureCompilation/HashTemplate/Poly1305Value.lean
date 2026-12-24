/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Arith

/-!
# The value of the Poly1305 block step template

The program `polyBlockBody` returns the reference step `polyStep` of its input array: the words of
`(acc + m) r mod (2 ^ 130 - 5)` and of the tag. The proof reads each word of the let-list off its
equation (`evalLets_get`) as a natural number and applies the facts of
`HashTemplate.Poly1305Arith`.

## Main results

* `polyLets_nat`: the let-list computes the reference step.
* `polyBlockBody_value`: the value of the program.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open Poly1305Lets

/-! ## 1. The values of word expressions as numbers -/

/-- The low 26 bits as a remainder. -/
theorem poly_and26 (a : BitVec 64) : (a &&& 0x3ffffff#64).toNat = a.toNat % 2 ^ 26 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 26

/-- The low 32 bits as a remainder. -/
theorem poly_and32 (a : BitVec 64) : (a &&& 0xffffffff#64).toNat = a.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

/-- The low two bits as a remainder. -/
theorem poly_and2 (a : BitVec 64) : (a &&& 3#64).toNat = a.toNat % 4 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 2

/-- The low bit as a remainder. -/
theorem poly_and1 (a : BitVec 64) : (a &&& 1#64).toNat = a.toNat % 2 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

/-- The value of a word expression as a number. -/
def WExp.nat (ρ : Nat → BitVec 64) (e : WExp 64) : Nat := (e.eval ρ).toNat

section NatValues

variable (ρ : Nat → BitVec 64)

theorem nat_x (i : Nat) : (x i).nat ρ = (ρ i).toNat := rfl

theorem nat_ad (a b : WExp 64) : (ad a b).nat ρ = (a.nat ρ + b.nat ρ) % 2 ^ 64 :=
  BitVec.toNat_add _ _

theorem nat_ml (a b : WExp 64) : (ml a b).nat ρ = a.nat ρ * b.nat ρ % 2 ^ 64 :=
  BitVec.toNat_mul _ _

theorem nat_lo (a : WExp 64) : (lo a).nat ρ = a.nat ρ % 2 ^ 26 := poly_and26 _

theorem nat_lo32 (a : WExp 64) : (lo32 a).nat ρ = a.nat ρ % 2 ^ 32 := poly_and32 _

theorem nat_topA : topA.nat ρ = (ρ 2).toNat % 4 := poly_and2 _

theorem nat_topM : topM.nat ρ = (ρ 7).toNat % 2 := poly_and1 _

theorem nat_shr (k : Nat) (hk : k < 64) (a : WExp 64) :
    (WExp.shr k a).nat ρ = a.nat ρ / 2 ^ k := by
  simp only [WExp.nat, WExp.eval, shiftMask_of_lt hk, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]

theorem nat_sl (k : Nat) (hk : k < 64) (a : WExp 64) :
    (sl a k).nat ρ = a.nat ρ * 2 ^ k % 2 ^ 64 := by
  have : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  simp only [WExp.nat, WExp.eval, JasminBinOp.apply, this, shiftMask_of_lt hk,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem nat_c5 : (WExp.const (5 : BitVec 64)).nat ρ = 5 := rfl

theorem nat_c0 : (WExp.const (0 : BitVec 64)).nat ρ = 0 := rfl

/-- The limbs of a number with a top word below `4`. -/
theorem nat_limbs (a b : Nat) (c : WExp 64) (hc : c.nat ρ < 4) :
    (limb a b c 0).nat ρ + 2 ^ 26 * (limb a b c 1).nat ρ + 2 ^ 52 * (limb a b c 2).nat ρ +
        2 ^ 78 * (limb a b c 3).nat ρ + 2 ^ 104 * (limb a b c 4).nat ρ =
        (ρ a).toNat + 2 ^ 64 * (ρ b).toNat + 2 ^ 128 * c.nat ρ ∧
      (limb a b c 0).nat ρ < 2 ^ 26 ∧ (limb a b c 1).nat ρ < 2 ^ 26 ∧
      (limb a b c 2).nat ρ < 2 ^ 26 ∧ (limb a b c 3).nat ρ < 2 ^ 26 ∧
      (limb a b c 4).nat ρ < 2 ^ 26 := by
  refine poly_limbs (ρ a).isLt (ρ b).isLt hc ?_ ?_ ?_ ?_ ?_
  · rw [limb, nat_lo, nat_x]
  · rw [limb, nat_lo, nat_shr _ _ (by omega), nat_x]
  · rw [limb, nat_lo, nat_ad, nat_shr _ _ (by omega), nat_sl _ _ (by omega), nat_x, nat_x]
  · rw [limb, nat_lo, nat_shr _ _ (by omega), nat_x]
  · rw [limb, nat_ad, nat_shr _ _ (by omega), nat_sl _ _ (by omega), nat_x]
    all_goals simp

/-- The value of a diagonal whose factors are bounded. -/
theorem nat_dot (p q r s t : Nat × Nat)
    (hp : (ρ p.1).toNat < 2 ^ 27 ∧ (ρ p.2).toNat < 5 * 2 ^ 26)
    (hq : (ρ q.1).toNat < 2 ^ 27 ∧ (ρ q.2).toNat < 5 * 2 ^ 26)
    (hr : (ρ r.1).toNat < 2 ^ 27 ∧ (ρ r.2).toNat < 5 * 2 ^ 26)
    (hs : (ρ s.1).toNat < 2 ^ 27 ∧ (ρ s.2).toNat < 5 * 2 ^ 26)
    (ht : (ρ t.1).toNat < 2 ^ 27 ∧ (ρ t.2).toNat < 5 * 2 ^ 26) :
    (dot p q r s t).nat ρ = (ρ p.1).toNat * (ρ p.2).toNat + (ρ q.1).toNat * (ρ q.2).toNat +
        (ρ r.1).toNat * (ρ r.2).toNat + (ρ s.1).toNat * (ρ s.2).toNat +
        (ρ t.1).toNat * (ρ t.2).toNat ∧ (dot p q r s t).nat ρ < 2 ^ 58 := by
  have hlt := poly_dot_lt hp.1 hq.1 hr.1 hs.1 ht.1 hp.2 hq.2 hr.2 hs.2 ht.2
  have he : (dot p q r s t).nat ρ = _ := poly_dot_toNat _ _ _ _ _ _ _ _ _ _ hlt
  exact ⟨he, he ▸ hlt⟩

end NatValues

/-! ## 2. The equations of the let-list as numbers -/

/-- The words of an environment satisfy the equations of `polyLets`. -/
def PolyEqs (E : Nat → BitVec 64) : Prop :=
  ∀ j e, polyLets[j]? = some e → (E (10 + j)).toNat = e.nat E

/-- The final values of `polyLets` satisfy its equations. -/
theorem polyEqs_evalLets (ρ : Nat → BitVec 64) : PolyEqs (evalLets ρ 10 polyLets) :=
  fun j e h => congrArg BitVec.toNat (evalLets_get polyLets ρ 10 (by decide) j e h)

/-- **The product**: the words `26-30` are below `2 ^ 58`, and their weighted sum is
    `(acc + m) r` modulo the prime. -/
theorem polyEqs_mul {E : Nat → BitVec 64} (H : PolyEqs E) :
    ((E 26).toNat + 2 ^ 26 * (E 27).toNat + 2 ^ 52 * (E 28).toNat + 2 ^ 78 * (E 29).toNat +
        2 ^ 104 * (E 30).toNat) % 1361129467683753853853498429727072845819 =
      (((E 0).toNat + 2 ^ 64 * (E 1).toNat + 2 ^ 128 * ((E 2).toNat % 4) +
        ((E 5).toNat + 2 ^ 64 * (E 6).toNat + 2 ^ 128 * ((E 7).toNat % 2))) *
        ((E 10).toNat + 2 ^ 64 * (E 11).toNat)) % 1361129467683753853853498429727072845819 ∧
      (E 26).toNat < 2 ^ 58 ∧ (E 27).toNat < 2 ^ 58 ∧ (E 28).toNat < 2 ^ 58 ∧
      (E 29).toNat < 2 ^ 58 ∧ (E 30).toNat < 2 ^ 58 := by
  -- the limbs of `r`
  obtain ⟨hK, k0, k1, k2, k3, k4⟩ := nat_limbs E 10 11 (.const 0) (by rw [nat_c0]; omega)
  have h12 : (E 12).toNat = _ := H 2 _ rfl
  have h13 : (E 13).toNat = _ := H 3 _ rfl
  have h14 : (E 14).toNat = _ := H 4 _ rfl
  have h15 : (E 15).toNat = _ := H 5 _ rfl
  have h16 : (E 16).toNat = _ := H 6 _ rfl
  rw [← h12, ← h13, ← h14, ← h15, ← h16, nat_c0] at hK
  rw [← h12] at k0
  rw [← h13] at k1
  rw [← h14] at k2
  rw [← h15] at k3
  rw [← h16] at k4
  clear h12 h13 h14 h15 h16
  obtain ⟨e17, b17⟩ := poly_c5 k1 ((H 7 _ rfl).trans (nat_ml _ _ _))
  obtain ⟨e18, b18⟩ := poly_c5 k2 ((H 8 _ rfl).trans (nat_ml _ _ _))
  obtain ⟨e19, b19⟩ := poly_c5 k3 ((H 9 _ rfl).trans (nat_ml _ _ _))
  obtain ⟨e20, b20⟩ := poly_c5 k4 ((H 10 _ rfl).trans (nat_ml _ _ _))
  simp only [Nat.reduceAdd] at e17 e18 e19 e20 b17 b18 b19 b20
  -- the limbs of `acc + m`
  obtain ⟨hA, a0, a1, a2, a3, a4⟩ := nat_limbs E 0 1 topA (by rw [nat_topA]; omega)
  obtain ⟨hM, m0, m1, m2, m3, m4⟩ := nat_limbs E 5 6 topM (by rw [nat_topM]; omega)
  obtain ⟨e21, b21⟩ := poly_cadd a0 m0 ((H 11 _ rfl).trans (nat_ad _ _ _))
  obtain ⟨e22, b22⟩ := poly_cadd a1 m1 ((H 12 _ rfl).trans (nat_ad _ _ _))
  obtain ⟨e23, b23⟩ := poly_cadd a2 m2 ((H 13 _ rfl).trans (nat_ad _ _ _))
  obtain ⟨e24, b24⟩ := poly_cadd a3 m3 ((H 14 _ rfl).trans (nat_ad _ _ _))
  obtain ⟨e25, b25⟩ := poly_cadd a4 m4 ((H 15 _ rfl).trans (nat_ad _ _ _))
  simp only [Nat.reduceAdd] at e21 e22 e23 e24 e25 b21 b22 b23 b24 b25
  rw [nat_topA] at hA
  rw [nat_topM] at hM
  have hAM : (E 0).toNat + 2 ^ 64 * (E 1).toNat + 2 ^ 128 * ((E 2).toNat % 4) +
      ((E 5).toNat + 2 ^ 64 * (E 6).toNat + 2 ^ 128 * ((E 7).toNat % 2)) =
      (E 21).toNat + 2 ^ 26 * (E 22).toNat + 2 ^ 52 * (E 23).toNat + 2 ^ 78 * (E 24).toNat +
        2 ^ 104 * (E 25).toNat := by
    rw [e21, e22, e23, e24, e25, ← hA, ← hM]
    ring
  clear hA hM a0 a1 a2 a3 a4 m0 m1 m2 m3 m4 e21 e22 e23 e24 e25
  have w : ∀ {y : Nat}, y < 2 ^ 26 → y < 5 * 2 ^ 26 := fun h => h.trans (by decide)
  -- the diagonals
  obtain ⟨d0, l0⟩ := nat_dot E (21, 12) (22, 20) (23, 19) (24, 18) (25, 17)
    ⟨b21, w k0⟩ ⟨b22, b20⟩ ⟨b23, b19⟩ ⟨b24, b18⟩ ⟨b25, b17⟩
  obtain ⟨d1, l1⟩ := nat_dot E (21, 13) (22, 12) (23, 20) (24, 19) (25, 18)
    ⟨b21, w k1⟩ ⟨b22, w k0⟩ ⟨b23, b20⟩ ⟨b24, b19⟩ ⟨b25, b18⟩
  obtain ⟨d2, l2⟩ := nat_dot E (21, 14) (22, 13) (23, 12) (24, 20) (25, 19)
    ⟨b21, w k2⟩ ⟨b22, w k1⟩ ⟨b23, w k0⟩ ⟨b24, b20⟩ ⟨b25, b19⟩
  obtain ⟨d3, l3⟩ := nat_dot E (21, 15) (22, 14) (23, 13) (24, 12) (25, 20)
    ⟨b21, w k3⟩ ⟨b22, w k2⟩ ⟨b23, w k1⟩ ⟨b24, w k0⟩ ⟨b25, b20⟩
  obtain ⟨d4, l4⟩ := nat_dot E (21, 16) (22, 15) (23, 14) (24, 13) (25, 12)
    ⟨b21, w k4⟩ ⟨b22, w k3⟩ ⟨b23, w k2⟩ ⟨b24, w k1⟩ ⟨b25, w k0⟩
  have h26 : (E 26).toNat = _ := H 16 _ rfl
  have h27 : (E 27).toNat = _ := H 17 _ rfl
  have h28 : (E 28).toNat = _ := H 18 _ rfl
  have h29 : (E 29).toNat = _ := H 19 _ rfl
  have h30 : (E 30).toNat = _ := H 20 _ rfl
  rw [← h26] at d0 l0
  rw [← h27] at d1 l1
  rw [← h28] at d2 l2
  rw [← h29] at d3 l3
  rw [← h30] at d4 l4
  refine ⟨?_, l0, l1, l2, l3, l4⟩
  simp only [e17, e18, e19, e20] at d0 d1 d2 d3 d4
  have hmul := poly_mul_limbs (E 21).toNat (E 22).toNat (E 23).toNat (E 24).toNat (E 25).toNat
    (E 12).toNat (E 13).toNat (E 14).toNat (E 15).toNat (E 16).toNat
  rw [← d0, ← d1, ← d2, ← d3, ← d4, ← hAM, hK, Nat.mul_zero, Nat.add_zero] at hmul
  rw [hmul, Nat.add_mul_mod_self_left]

/-- **The reduction**: the words `43-45` are the words of the weighted sum of the words `26-30`
    modulo the prime. -/
theorem polyEqs_reduce {E : Nat → BitVec 64} (H : PolyEqs E) (l0 : (E 26).toNat < 2 ^ 58)
    (l1 : (E 27).toNat < 2 ^ 58) (l2 : (E 28).toNat < 2 ^ 58) (l3 : (E 29).toNat < 2 ^ 58)
    (l4 : (E 30).toNat < 2 ^ 58) :
    ((E 26).toNat + 2 ^ 26 * (E 27).toNat + 2 ^ 52 * (E 28).toNat + 2 ^ 78 * (E 29).toNat +
        2 ^ 104 * (E 30).toNat) % 1361129467683753853853498429727072845819 =
      (E 43).toNat + 2 ^ 64 * (E 44).toNat + 2 ^ 128 * (E 45).toNat := by
  have lm : ∀ y : Nat, y % 2 ^ 26 < 2 ^ 27 := fun y =>
    (Nat.mod_lt _ (by decide)).trans (by decide)
  -- the equations of the carries
  have t31 : (E 31).toNat = ((E 27).toNat + (E 26).toNat / 2 ^ 26) % 2 ^ 64 := by
    have h : (E 31).toNat = _ := H 21 _ rfl
    rw [h, nat_ad, nat_shr _ _ (by decide)]; rfl
  have t32 : (E 32).toNat = ((E 28).toNat + (E 31).toNat / 2 ^ 26) % 2 ^ 64 := by
    have h : (E 32).toNat = _ := H 22 _ rfl
    rw [h, nat_ad, nat_shr _ _ (by decide)]; rfl
  have t33 : (E 33).toNat = ((E 29).toNat + (E 32).toNat / 2 ^ 26) % 2 ^ 64 := by
    have h : (E 33).toNat = _ := H 23 _ rfl
    rw [h, nat_ad, nat_shr _ _ (by decide)]; rfl
  have t34 : (E 34).toNat = ((E 30).toNat + (E 33).toNat / 2 ^ 26) % 2 ^ 64 := by
    have h : (E 34).toNat = _ := H 24 _ rfl
    rw [h, nat_ad, nat_shr _ _ (by decide)]; rfl
  have t35 : (E 35).toNat =
      ((E 26).toNat % 2 ^ 26 + (E 34).toNat / 2 ^ 26 * 5 % 2 ^ 64) % 2 ^ 64 := by
    have h : (E 35).toNat = _ := H 25 _ rfl
    rw [h, nat_ad, nat_lo, nat_ml, nat_shr _ _ (by decide)]; rfl
  have t36 : (E 36).toNat = ((E 31).toNat % 2 ^ 26 + (E 35).toNat / 2 ^ 26) % 2 ^ 64 := by
    have h : (E 36).toNat = _ := H 26 _ rfl
    rw [h, nat_ad, nat_lo, nat_shr _ _ (by decide)]; rfl
  have t38 : (E 38).toNat = ((E 35).toNat % 2 ^ 26 + (E 37).toNat * 5 % 2 ^ 64) % 2 ^ 64 := by
    have h : (E 38).toNat = _ := H 28 _ rfl
    rw [h, nat_ad, nat_lo, nat_ml]; rfl
  have t39 : (E 39).toNat = ((E 36).toNat + (E 38).toNat / 2 ^ 26) % 2 ^ 64 := by
    have h : (E 39).toNat = _ := H 29 _ rfl
    rw [h, nat_ad, nat_shr _ _ (by decide)]; rfl
  have t40 : (E 40).toNat = ((E 32).toNat % 2 ^ 26 + (E 39).toNat / 2 ^ 26) % 2 ^ 64 := by
    have h : (E 40).toNat = _ := H 30 _ rfl
    rw [h, nat_ad, nat_lo, nat_shr _ _ (by decide)]; rfl
  have t41 : (E 41).toNat = ((E 33).toNat % 2 ^ 26 + (E 40).toNat / 2 ^ 26) % 2 ^ 64 := by
    have h : (E 41).toNat = _ := H 31 _ rfl
    rw [h, nat_ad, nat_lo, nat_shr _ _ (by decide)]; rfl
  have t42 : (E 42).toNat = ((E 34).toNat % 2 ^ 26 + (E 41).toNat / 2 ^ 26) % 2 ^ 64 := by
    have h : (E 42).toNat = _ := H 32 _ rfl
    rw [h, nat_ad, nat_lo, nat_shr _ _ (by decide)]; rfl
  obtain ⟨n31, b31⟩ := poly_c1 l1 (l0.trans (by decide)) t31
  obtain ⟨n32, b32⟩ := poly_c1 l2 b31 t32
  obtain ⟨n33, b33⟩ := poly_c1 l3 b32 t33
  obtain ⟨n34, b34⟩ := poly_c1 l4 b33 t34
  obtain ⟨n35, b35⟩ := poly_c2 b34 t35
  have n36 := (poly_c3 (lm _) b35 t36).1
  have b36 : (E 36).toNat < 2 ^ 27 := by
    rw [n36]
    have h1 : (E 31).toNat % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
    have h2 : (E 35).toNat / 2 ^ 26 < 2 ^ 11 := Nat.div_lt_of_lt_mul b35
    exact (Nat.add_lt_add h1 h2).trans (by decide)
  -- the quotient
  obtain ⟨q1, q2⟩ := poly_quot (lm (E 35).toNat) b36 (lm (E 32).toNat) (lm (E 33).toNat)
    (lm (E 34).toNat)
  have n37 : (E 37).toNat = ((E 34).toNat % 2 ^ 26 + ((E 33).toNat % 2 ^ 26 +
      ((E 32).toNat % 2 ^ 26 + ((E 36).toNat + ((E 35).toNat % 2 ^ 26 + 5) / 2 ^ 26) /
        2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 := by
    rw [← q1]
    have h : (E 37).toNat = _ := H 27 _ rfl
    rw [h]
    simp (config := {decide := true}) only [nat_shr, nat_ad, nat_lo, nat_x, nat_c5]
  rw [← n37] at q2
  -- the reduced limbs
  obtain ⟨n38, b38⟩ := poly_c4 q2 t38
  obtain ⟨n39, b39⟩ := poly_c3 b36 b38 t39
  obtain ⟨n40, b40⟩ := poly_c3 (lm _) b39 t40
  obtain ⟨n41, b41⟩ := poly_c3 (lm _) b40 t41
  have n42 := (poly_c3 (lm _) b41 t42).1
  have hred := poly_reduce _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl l0 l1 l2 l3 l4 n31 n32 n33
    n34 n35 n36 n37 n38 n39 n40 n41 n42
  refine poly_pack hred ((H 33 _ rfl).trans ?_) ((H 34 _ rfl).trans ?_) ((H 35 _ rfl).trans ?_)
  · rw [nat_ad, nat_ad, nat_lo, nat_sl _ _ (by decide), nat_lo, nat_sl _ _ (by decide), nat_x,
      nat_x, nat_x]
  · rw [nat_ad, nat_ad, nat_shr _ _ (by decide), nat_lo, nat_sl _ _ (by decide), nat_lo,
      nat_sl _ _ (by decide), nat_x, nat_x, nat_x]
  · rw [nat_shr _ _ (by decide), nat_lo, nat_x]

/-- **The tag**: the words `48-49` are the words of the sum of the accumulator and `s` modulo
    `2 ^ 128`. -/
theorem polyEqs_tag {E : Nat → BitVec 64} (H : PolyEqs E) :
    ((E 43).toNat + 2 ^ 64 * (E 44).toNat + 2 ^ 128 * (E 45).toNat +
        ((E 8).toNat + 2 ^ 64 * (E 9).toNat)) % 2 ^ 128 =
      (E 48).toNat + 2 ^ 64 * (E 49).toNat := by
  refine poly_tag (E 43).isLt (E 8).isLt ((H 36 _ rfl).trans ?_) ((H 37 _ rfl).trans ?_)
    ((H 38 _ rfl).trans ?_) ((H 39 _ rfl).trans ?_)
  · rw [nat_ad, nat_lo32, nat_lo32, nat_x, nat_x]
  · rw [nat_ad, nat_ad, nat_shr _ _ (by decide), nat_shr _ _ (by decide),
      nat_shr _ _ (by decide), nat_x, nat_x, nat_x]
  · rw [nat_ad, nat_x, nat_x]
  · rw [nat_ad, nat_ad, nat_shr _ _ (by decide), nat_x, nat_x, nat_x]

/-! ## 3. The value of the program -/

/-- **The let-list computes the reference step**: at input words `S` numbered `0, …, 9`, the
    words `43-45` are the words of the new accumulator and the words `48-49` those of the
    tag. -/
theorem polyLets_nat (S : Fin 10 → BitVec 64) (ρ : Nat → BitVec 64)
    (hρ : ∀ i (h : i < 10), ρ i = S ⟨i, h⟩) :
    polyNext S = (evalLets ρ 10 polyLets 43).toNat + 2 ^ 64 * (evalLets ρ 10 polyLets 44).toNat +
        2 ^ 128 * (evalLets ρ 10 polyLets 45).toNat ∧
      (polyNext S + polyS S) % 2 ^ 128 =
        (evalLets ρ 10 polyLets 48).toNat + 2 ^ 64 * (evalLets ρ 10 polyLets 49).toNat := by
  have H := polyEqs_evalLets ρ
  have hin : ∀ i (h : i < 10), evalLets ρ 10 polyLets i = S ⟨i, h⟩ := fun i h =>
    (evalLets_of_lt _ _ _ _ h).trans (hρ i h)
  generalize evalLets ρ 10 polyLets = E at *
  obtain ⟨hm, l0, l1, l2, l3, l4⟩ := polyEqs_mul H
  have hr := polyEqs_reduce H l0 l1 l2 l3 l4
  have ht := polyEqs_tag H
  have h10 : (E 10).toNat = (E 3 &&& polyClamp0).toNat := H 0 _ rfl
  have h11 : (E 11).toNat = (E 4 &&& polyClamp1).toNat := H 1 _ rfl
  rw [h10, h11] at hm
  have hN : polyNext S = (E 43).toNat + 2 ^ 64 * (E 44).toNat + 2 ^ 128 * (E 45).toNat := by
    rw [← hr, hm, hin 0 (by omega), hin 1 (by omega), hin 2 (by omega), hin 3 (by omega),
      hin 4 (by omega), hin 5 (by omega), hin 6 (by omega), hin 7 (by omega)]
    rfl
  refine ⟨hN, ?_⟩
  rw [hN, ← ht, hin 8 (by omega), hin 9 (by omega)]
  rfl

/-- The words of a number of three words. -/
theorem polyWords (a b c : BitVec 64) {N : Nat}
    (h : N = a.toNat + 2 ^ 64 * b.toNat + 2 ^ 128 * c.toNat) :
    BitVec.ofNat 64 N = a ∧ BitVec.ofNat 64 (N / 2 ^ 64) = b ∧
      BitVec.ofNat 64 (N / 2 ^ 128) = c := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩ <;>
    rw [BitVec.toNat_ofNat] <;> omega

/-- **The value of the Poly1305 step template**: at the input array `S` and any contents `O` of
    the output array, the program returns the reference step `polyStep S`. -/
theorem polyBlockBody_value (S : Fin 10 → BitVec 64) (O : Fin 5 → BitVec 64) :
    polyBlockBody.denote (.cons S (.cons O .nil)) = polyStep S := by
  obtain ⟨ρ, hρ, hv⟩ := polyBlockBody_lets S O
  rw [hv]
  obtain ⟨hN, hT⟩ := polyLets_nat S ρ hρ
  obtain ⟨e0, e1, e2⟩ := polyWords _ _ _ hN
  obtain ⟨e3, e4, -⟩ := polyWords (evalLets ρ 10 polyLets 48) (evalLets ρ 10 polyLets 49) 0
    (hT.trans (by simp))
  rw [polyStep, polyOut, e0, e1, e2, e3, e4]

end CatCrypt.Crypto.SecureCompilation.HashTemplate