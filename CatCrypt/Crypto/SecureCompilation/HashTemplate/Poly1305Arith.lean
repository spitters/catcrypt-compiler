/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Tactic

/-!
# The arithmetic of the Poly1305 step on limbs of 26 bits

Facts about natural numbers used by the value theorem of the Poly1305 template
(`HashTemplate.Poly1305Value`): the split of a number of 130 bits into five limbs of 26 bits, the
product of two such numbers modulo `2 ^ 130 - 5`, the carries with the final conditional
subtraction, and the packing of the limbs and of the tag into 64-bit words.

## Main results

* `poly_limbs`, `poly_mul_limbs`, `poly_dot_lt`, `poly_reduce`, `poly_pack`, `poly_tag`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

/-- The quotient and the remainder of a number by `2 ^ 26`. -/
theorem poly_split (X : Nat) : ∃ h l, X / 2 ^ 26 = h ∧ X % 2 ^ 26 = l ∧
    X = 67108864 * h + l ∧ l < 67108864 :=
  ⟨_, _, rfl, rfl, by omega, by omega⟩

/-- The five limbs of 26 bits of a number of 130 bits with the words `w0`, `w1`, `t`. -/
theorem poly_limbs {w0 w1 t l0 l1 l2 l3 l4 : Nat} (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64)
    (ht : t < 4) (e0 : l0 = w0 % 2 ^ 26) (e1 : l1 = w0 / 2 ^ 26 % 2 ^ 26)
    (e2 : l2 = (w0 / 2 ^ 52 + w1 * 2 ^ 12 % 2 ^ 64) % 2 ^ 64 % 2 ^ 26)
    (e3 : l3 = w1 / 2 ^ 14 % 2 ^ 26)
    (e4 : l4 = (w1 / 2 ^ 40 + t * 2 ^ 24 % 2 ^ 64) % 2 ^ 64) :
    l0 + 2 ^ 26 * l1 + 2 ^ 52 * l2 + 2 ^ 78 * l3 + 2 ^ 104 * l4 =
        w0 + 2 ^ 64 * w1 + 2 ^ 128 * t ∧
      l0 < 2 ^ 26 ∧ l1 < 2 ^ 26 ∧ l2 < 2 ^ 26 ∧ l3 < 2 ^ 26 ∧ l4 < 2 ^ 26 := by
  have e2' : l2 = w0 / 2 ^ 52 + 2 ^ 12 * (w1 % 2 ^ 14) := by
    clear e0 e1 e3 e4
    omega
  have e4' : l4 = w1 / 2 ^ 40 + 2 ^ 24 * t := by
    clear e0 e1 e2 e2' e3
    omega
  clear e2 e4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The product of two numbers in limbs of 26 bits is, modulo the prime, the sum of the five
    diagonals with the wrapped multiples. -/
theorem poly_mul_limbs (a0 a1 a2 a3 a4 k0 k1 k2 k3 k4 : Nat) :
    (a0 + 2 ^ 26 * a1 + 2 ^ 52 * a2 + 2 ^ 78 * a3 + 2 ^ 104 * a4) *
        (k0 + 2 ^ 26 * k1 + 2 ^ 52 * k2 + 2 ^ 78 * k3 + 2 ^ 104 * k4) =
      (a0 * k0 + a1 * (k4 * 5) + a2 * (k3 * 5) + a3 * (k2 * 5) + a4 * (k1 * 5)) +
      2 ^ 26 * (a0 * k1 + a1 * k0 + a2 * (k4 * 5) + a3 * (k3 * 5) + a4 * (k2 * 5)) +
      2 ^ 52 * (a0 * k2 + a1 * k1 + a2 * k0 + a3 * (k4 * 5) + a4 * (k3 * 5)) +
      2 ^ 78 * (a0 * k3 + a1 * k2 + a2 * k1 + a3 * k0 + a4 * (k4 * 5)) +
      2 ^ 104 * (a0 * k4 + a1 * k3 + a2 * k2 + a3 * k1 + a4 * k0) +
      1361129467683753853853498429727072845819 *
        ((a1 * k4 + a2 * k3 + a3 * k2 + a4 * k1) +
          2 ^ 26 * (a2 * k4 + a3 * k3 + a4 * k2) + 2 ^ 52 * (a3 * k4 + a4 * k3) +
          2 ^ 78 * (a4 * k4)) := by
  ring

/-- A sum of five products of a word below `2 ^ 27` and a word below `5 * 2 ^ 26` stays below
    `2 ^ 58`. -/
theorem poly_dot_lt {a b c d e a' b' c' d' e' : Nat} (ha : a < 2 ^ 27) (hb : b < 2 ^ 27)
    (hc : c < 2 ^ 27) (hd : d < 2 ^ 27) (he : e < 2 ^ 27) (ha' : a' < 5 * 2 ^ 26)
    (hb' : b' < 5 * 2 ^ 26) (hc' : c' < 5 * 2 ^ 26) (hd' : d' < 5 * 2 ^ 26)
    (he' : e' < 5 * 2 ^ 26) : a * a' + b * b' + c * c' + d * d' + e * e' < 2 ^ 58 := by
  have h1 := Nat.mul_le_mul ha.le ha'.le
  have h2 := Nat.mul_le_mul hb.le hb'.le
  have h3 := Nat.mul_le_mul hc.le hc'.le
  have h4 := Nat.mul_le_mul hd.le hd'.le
  have h5 := Nat.mul_le_mul he.le he'.le
  generalize a * a' = p1 at *
  generalize b * b' = p2 at *
  generalize c * c' = p3 at *
  generalize d * d' = p4 at *
  generalize e * e' = p5 at *
  omega

/-- The value of a sum of five products of words, when it stays below `2 ^ 58`. -/
theorem poly_dot_toNat (a b c d e a' b' c' d' e' : BitVec 64)
    (h : a.toNat * a'.toNat + b.toNat * b'.toNat + c.toNat * c'.toNat + d.toNat * d'.toNat +
      e.toNat * e'.toNat < 2 ^ 58) :
    (a * a' + b * b' + c * c' + d * d' + e * e').toNat =
      a.toNat * a'.toNat + b.toNat * b'.toNat + c.toNat * c'.toNat + d.toNat * d'.toNat +
        e.toNat * e'.toNat := by
  simp only [BitVec.toNat_add, BitVec.toNat_mul]
  generalize a.toNat * a'.toNat = p1 at *
  generalize b.toNat * b'.toNat = p2 at *
  generalize c.toNat * c'.toNat = p3 at *
  generalize d.toNat * d'.toNat = p4 at *
  generalize e.toNat * e'.toNat = p5 at *
  omega

/-- **The carries and the final subtraction**: five diagonals below `2 ^ 58` reduce to the
    limbs of their weighted sum modulo the prime. -/
theorem poly_reduce (D d0 d1 d2 d3 d4 e1 e2 e3 e4 f0 f1 q g0 g1 g2 g3 g4 : Nat)
    (hD : D = d0 + 2 ^ 26 * d1 + 2 ^ 52 * d2 + 2 ^ 78 * d3 + 2 ^ 104 * d4)
    (h0 : d0 < 2 ^ 58) (h1 : d1 < 2 ^ 58) (h2 : d2 < 2 ^ 58) (h3 : d3 < 2 ^ 58)
    (h4 : d4 < 2 ^ 58)
    (he1 : e1 = d1 + d0 / 2 ^ 26) (he2 : e2 = d2 + e1 / 2 ^ 26) (he3 : e3 = d3 + e2 / 2 ^ 26)
    (he4 : e4 = d4 + e3 / 2 ^ 26) (hf0 : f0 = d0 % 2 ^ 26 + e4 / 2 ^ 26 * 5)
    (hf1 : f1 = e1 % 2 ^ 26 + f0 / 2 ^ 26)
    (hq : q = (e4 % 2 ^ 26 + (e3 % 2 ^ 26 + (e2 % 2 ^ 26 + (f1 + (f0 % 2 ^ 26 + 5) / 2 ^ 26) /
      2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26)
    (hg0 : g0 = f0 % 2 ^ 26 + q * 5) (hg1 : g1 = f1 + g0 / 2 ^ 26)
    (hg2 : g2 = e2 % 2 ^ 26 + g1 / 2 ^ 26) (hg3 : g3 = e3 % 2 ^ 26 + g2 / 2 ^ 26)
    (hg4 : g4 = e4 % 2 ^ 26 + g3 / 2 ^ 26) :
    g0 % 2 ^ 26 + 2 ^ 26 * (g1 % 2 ^ 26) + 2 ^ 52 * (g2 % 2 ^ 26) + 2 ^ 78 * (g3 % 2 ^ 26) +
      2 ^ 104 * (g4 % 2 ^ 26) = D % 1361129467683753853853498429727072845819 := by
  obtain ⟨c0, l0, hc0, hl0, s0, b0⟩ := poly_split d0
  obtain ⟨c1, l1, hc1, hl1, s1, b1⟩ := poly_split e1
  obtain ⟨c2, l2, hc2, hl2, s2, b2⟩ := poly_split e2
  obtain ⟨c3, l3, hc3, hl3, s3, b3⟩ := poly_split e3
  obtain ⟨c4, l4, hc4, hl4, s4, b4⟩ := poly_split e4
  obtain ⟨c5, l5, hc5, hl5, s5, b5⟩ := poly_split f0
  rw [hc0] at he1
  rw [hc1] at he2
  rw [hc2] at he3
  rw [hc3] at he4
  rw [hl0, hc4] at hf0
  rw [hl1, hc5] at hf1
  rw [hl5, hl2, hl3, hl4] at hq
  rw [hl5] at hg0
  rw [hl2] at hg2
  rw [hl3] at hg3
  rw [hl4] at hg4
  -- the value after the first pass
  obtain ⟨V, hV⟩ : ∃ V, V = l5 + 2 ^ 26 * f1 + 2 ^ 52 * l2 + 2 ^ 78 * l3 + 2 ^ 104 * l4 :=
    ⟨_, rfl⟩
  have hDV : D = V + 1361129467683753853853498429727072845819 * c4 := by
    clear hq hg0 hg1 hg2 hg3 hg4 hc0 hc1 hc2 hc3 hc4 hc5 hl0 hl1 hl2 hl3 hl4 hl5
      h0 h1 h2 h3 h4 b0 b1 b2 b3 b4 b5
    subst hD hV
    linarith
  have hc4' : c4 < 2 ^ 33 := by
    have : c0 < 2 ^ 32 := by clear hq hD hV hDV; omega
    have : c1 < 2 ^ 33 := by clear hq hD hV hDV; omega
    have : c2 < 2 ^ 33 := by clear hq hD hV hDV; omega
    have : c3 < 2 ^ 33 := by clear hq hD hV hDV; omega
    clear hq hD hV hDV
    omega
  have hc5' : c5 < 2 ^ 11 := by clear hq hD hV hDV; omega
  have hf1' : f1 < 2 ^ 26 + 2 ^ 11 := by clear hq hD hV hDV; omega
  have hVlt : V < 2 * 1361129467683753853853498429727072845819 - 5 := by
    clear hq hD hDV hg0 hg1 hg2 hg3 hg4 hc0 hc1 hc2 hc3 hc4 hc5 hl0 hl1 hl2 hl3 hl4 hl5
    omega
  -- the quotient
  have hqV : q = (V + 5) / 2 ^ 130 := by
    clear hD hDV hg0 hg1 hg2 hg3 hg4 hc0 hc1 hc2 hc3 hc4 hc5 hl0 hl1 hl2 hl3 hl4 hl5
      s0 s1 s2 s3 s4 s5 he1 he2 he3 he4 hf0 hf1
    obtain ⟨u0, v0, hu0, -, t0, r0⟩ := poly_split (l5 + 5)
    rw [hu0] at hq
    obtain ⟨u1, v1, hu1, -, t1, r1⟩ := poly_split (f1 + u0)
    rw [hu1] at hq
    obtain ⟨u2, v2, hu2, -, t2, r2⟩ := poly_split (l2 + u1)
    rw [hu2] at hq
    obtain ⟨u3, v3, hu3, -, t3, r3⟩ := poly_split (l3 + u2)
    rw [hu3] at hq
    obtain ⟨u4, v4, hu4, -, t4, r4⟩ := poly_split (l4 + u3)
    rw [hu4] at hq
    subst hq
    clear hu0 hu1 hu2 hu3 hu4
    have : V + 5 = 2 ^ 130 * q + (v0 + 2 ^ 26 * v1 + 2 ^ 52 * v2 + 2 ^ 78 * v3 +
      2 ^ 104 * v4) := by subst hV; linarith
    have : v0 + 2 ^ 26 * v1 + 2 ^ 52 * v2 + 2 ^ 78 * v3 + 2 ^ 104 * v4 < 2 ^ 130 := by
      clear t0 t1 t2 t3 t4 hV this
      omega
    clear t0 t1 t2 t3 t4 hV r0 r1 r2 r3 r4
    omega
  have hG : g0 % 2 ^ 26 + 2 ^ 26 * (g1 % 2 ^ 26) + 2 ^ 52 * (g2 % 2 ^ 26) +
      2 ^ 78 * (g3 % 2 ^ 26) + 2 ^ 104 * (g4 % 2 ^ 26) = (V + q * 5) % 2 ^ 130 := by
    clear hD hDV hq hqV hc0 hc1 hc2 hc3 hc4 hc5 hl0 hl1 hl2 hl3 hl4 hl5
      s0 s1 s2 s3 s4 s5 he1 he2 he3 he4 hf0 hf1
    obtain ⟨u0, v0, hu0, hv0, t0, r0⟩ := poly_split g0
    obtain ⟨u1, v1, hu1, hv1, t1, r1⟩ := poly_split g1
    obtain ⟨u2, v2, hu2, hv2, t2, r2⟩ := poly_split g2
    obtain ⟨u3, v3, hu3, hv3, t3, r3⟩ := poly_split g3
    obtain ⟨u4, v4, hu4, hv4, t4, r4⟩ := poly_split g4
    rw [hv0, hv1, hv2, hv3, hv4]
    rw [hu0] at hg1
    rw [hu1] at hg2
    rw [hu2] at hg3
    rw [hu3] at hg4
    clear hu0 hu1 hu2 hu3 hu4 hv0 hv1 hv2 hv3 hv4
    have : V + q * 5 = 2 ^ 130 * u4 + (v0 + 2 ^ 26 * v1 + 2 ^ 52 * v2 + 2 ^ 78 * v3 +
      2 ^ 104 * v4) := by subst hV; linarith
    have : v0 + 2 ^ 26 * v1 + 2 ^ 52 * v2 + 2 ^ 78 * v3 + 2 ^ 104 * v4 < 2 ^ 130 := by
      clear t0 t1 t2 t3 t4 hV this hg0 hg1 hg2 hg3 hg4
      omega
    clear t0 t1 t2 t3 t4 hV r0 r1 r2 r3 r4 hg0 hg1 hg2 hg3 hg4
    omega
  rw [hG, hDV, Nat.add_mul_mod_self_left]
  clear hG hDV hV hD he1 he2 he3 he4 hf0 hf1 hq hg0 hg1 hg2 hg3 hg4 s0 s1 s2 s3 s4 s5
    hc0 hc1 hc2 hc3 hc4 hc5 hl0 hl1 hl2 hl3 hl4 hl5 h0 h1 h2 h3 h4 b0 b1 b2 b3 b4 b5
  have : (V + 5) / 2 ^ 130 = 0 ∨ (V + 5) / 2 ^ 130 = 1 := by omega
  rcases this with h | h <;> rw [hqV, h] <;> omega

/-- A wrapped multiple does not overflow. -/
theorem poly_c5 {y z : Nat} (h : y < 2 ^ 26) (e : z = y * 5 % 2 ^ 64) :
    z = y * 5 ∧ z < 5 * 2 ^ 26 := by
  rw [Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- A sum of two limbs does not overflow. -/
theorem poly_cadd {y z u : Nat} (h : y < 2 ^ 26) (h' : z < 2 ^ 26)
    (e : u = (y + z) % 2 ^ 64) : u = y + z ∧ u < 2 ^ 27 := by
  rw [Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- A carry into a diagonal does not overflow. -/
theorem poly_c1 {y z u : Nat} (h : y < 2 ^ 58) (h' : z < 2 ^ 59)
    (e : u = (y + z / 2 ^ 26) % 2 ^ 64) : u = y + z / 2 ^ 26 ∧ u < 2 ^ 59 := by
  have hz : z / 2 ^ 26 < 2 ^ 33 := by omega
  generalize z / 2 ^ 26 = c at *
  rw [Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- The top carry folded into the low limb does not overflow. -/
theorem poly_c2 {y z u : Nat} (h : z < 2 ^ 59)
    (e : u = (y % 2 ^ 26 + z / 2 ^ 26 * 5 % 2 ^ 64) % 2 ^ 64) :
    u = y % 2 ^ 26 + z / 2 ^ 26 * 5 ∧ u < 2 ^ 37 := by
  have hz : z / 2 ^ 26 < 2 ^ 33 := by omega
  have hy : y % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
  generalize z / 2 ^ 26 = c at *
  generalize y % 2 ^ 26 = l at *
  rw [Nat.mod_eq_of_lt (a := c * 5) (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- A carry into a limb does not overflow. -/
theorem poly_c3 {y z u : Nat} (h : y < 2 ^ 27) (h' : z < 2 ^ 37)
    (e : u = (y + z / 2 ^ 26) % 2 ^ 64) : u = y + z / 2 ^ 26 ∧ u < 2 ^ 37 := by
  have hz : z / 2 ^ 26 < 2 ^ 11 := by omega
  generalize z / 2 ^ 26 = c at *
  rw [Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- The quotient folded into the low limb does not overflow. -/
theorem poly_c4 {y q u : Nat} (h : q ≤ 4)
    (e : u = (y % 2 ^ 26 + q * 5 % 2 ^ 64) % 2 ^ 64) :
    u = y % 2 ^ 26 + q * 5 ∧ u < 2 ^ 37 := by
  have hy : y % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
  generalize y % 2 ^ 26 = l at *
  rw [Nat.mod_eq_of_lt (a := q * 5) (by omega), Nat.mod_eq_of_lt (by omega)] at e
  omega

/-- The quotient of the final subtraction, computed on words, has no overflow and is at
    most `4`. -/
theorem poly_quot {a0 a1 a2 a3 a4 : Nat} (h0 : a0 < 2 ^ 27) (h1 : a1 < 2 ^ 27)
    (h2 : a2 < 2 ^ 27) (h3 : a3 < 2 ^ 27) (h4 : a4 < 2 ^ 27) :
    (a4 + (a3 + (a2 + (a1 + (a0 + 5) % 2 ^ 64 / 2 ^ 26) % 2 ^ 64 / 2 ^ 26) % 2 ^ 64 /
        2 ^ 26) % 2 ^ 64 / 2 ^ 26) % 2 ^ 64 / 2 ^ 26 =
      (a4 + (a3 + (a2 + (a1 + (a0 + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 ∧
      (a4 + (a3 + (a2 + (a1 + (a0 + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 ≤ 4 := by
  have step : ∀ a b : Nat, a < 2 ^ 27 → b ≤ 5 →
      (a + b) % 2 ^ 64 = a + b ∧ (a + b) / 2 ^ 26 ≤ 5 := fun a b ha hb => by omega
  obtain ⟨e0, b0⟩ := step a0 5 h0 le_rfl
  rw [e0]
  obtain ⟨e1, b1⟩ := step a1 _ h1 b0
  rw [e1]
  obtain ⟨e2, b2⟩ := step a2 _ h2 b1
  rw [e2]
  obtain ⟨e3, b3⟩ := step a3 _ h3 b2
  rw [e3]
  obtain ⟨e4, -⟩ := step a4 _ h4 b3
  rw [e4]
  refine ⟨rfl, ?_⟩
  generalize (a3 + (a2 + (a1 + (a0 + 5) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26) / 2 ^ 26 = b at *
  clear e0 e1 e2 e3 e4 step b0 b1 b2
  omega

/-- The three words of a number of 130 bits from its limbs of 26 bits. -/
theorem poly_pack {g0 g1 g2 g3 g4 N w0 w1 w2 : Nat}
    (hN : g0 % 2 ^ 26 + 2 ^ 26 * (g1 % 2 ^ 26) + 2 ^ 52 * (g2 % 2 ^ 26) +
      2 ^ 78 * (g3 % 2 ^ 26) + 2 ^ 104 * (g4 % 2 ^ 26) = N)
    (h0 : w0 = ((g0 % 2 ^ 26 + g1 % 2 ^ 26 * 2 ^ 26 % 2 ^ 64) % 2 ^ 64 +
      g2 * 2 ^ 52 % 2 ^ 64) % 2 ^ 64)
    (h1 : w1 = ((g2 % 2 ^ 26 / 2 ^ 12 + g3 % 2 ^ 26 * 2 ^ 14 % 2 ^ 64) % 2 ^ 64 +
      g4 * 2 ^ 40 % 2 ^ 64) % 2 ^ 64)
    (h2 : w2 = g4 % 2 ^ 26 / 2 ^ 24) :
    N = w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 := by
  have e2 : g2 * 2 ^ 52 % 2 ^ 64 = 2 ^ 52 * (g2 % 2 ^ 26 % 2 ^ 12) := by
    rw [Nat.mod_mod_of_dvd g2 (pow_dvd_pow 2 (by decide : 12 ≤ 26)), Nat.mul_comm,
      ← Nat.mul_mod_mul_left, ← pow_add]
  have e4 : g4 * 2 ^ 40 % 2 ^ 64 = 2 ^ 40 * (g4 % 2 ^ 26 % 2 ^ 24) := by
    rw [Nat.mod_mod_of_dvd g4 (pow_dvd_pow 2 (by decide : 24 ≤ 26)), Nat.mul_comm,
      ← Nat.mul_mod_mul_left, ← pow_add]
  rw [e2] at h0
  rw [e4] at h1
  clear e2 e4
  have b0 : g0 % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
  have b1 : g1 % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
  have b2 : g2 % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
  have b3 : g3 % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
  have b4 : g4 % 2 ^ 26 < 2 ^ 26 := Nat.mod_lt _ (by decide)
  generalize g0 % 2 ^ 26 = l0 at *
  generalize g1 % 2 ^ 26 = l1 at *
  generalize g2 % 2 ^ 26 = l2 at *
  generalize g3 % 2 ^ 26 = l3 at *
  generalize g4 % 2 ^ 26 = l4 at *
  have h0' : w0 = l0 + 2 ^ 26 * l1 + 2 ^ 52 * (l2 % 2 ^ 12) := by
    clear h1 h2 hN
    omega
  have h1' : w1 = l2 / 2 ^ 12 + 2 ^ 14 * l3 + 2 ^ 40 * (l4 % 2 ^ 24) := by
    clear h0 h0' h2 hN
    omega
  clear h0 h1
  omega

/-- The two words of the sum of a number and the key half `s`, modulo `2 ^ 128`. -/
theorem poly_tag {w0 w1 w2 s0 s1 t u t0 t1 : Nat} (h0 : w0 < 2 ^ 64)
    (hs0 : s0 < 2 ^ 64) (ht : t = (w0 % 2 ^ 32 + s0 % 2 ^ 32) % 2 ^ 64)
    (hu : u = ((w0 / 2 ^ 32 + s0 / 2 ^ 32) % 2 ^ 64 + t / 2 ^ 32) % 2 ^ 64)
    (ht0 : t0 = (w0 + s0) % 2 ^ 64)
    (ht1 : t1 = ((w1 + s1) % 2 ^ 64 + u / 2 ^ 32) % 2 ^ 64) :
    (w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + (s0 + 2 ^ 64 * s1)) % 2 ^ 128 = t0 + 2 ^ 64 * t1 := by
  have hc : u / 2 ^ 32 = (w0 + s0) / 2 ^ 64 := by
    clear ht0 ht1
    omega
  rw [hc] at ht1
  clear hc hu ht
  omega

end CatCrypt.Crypto.SecureCompilation.HashTemplate