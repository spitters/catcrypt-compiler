/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPredGram

/-!
# Gate application without dense matrices

The matrix `gateF F g` of a gate on `n` qubits has `2ⁿ × 2ⁿ` entries, of which each row holds at
most two nonzero ones. This module applies a gate to a vector over a phase ring `F` row by row
from those entries: a one-qubit gate reads the two entries of the row that differ in the bit of
its qubit, `X` and `CNOT` permute the basis indices, and the diagonal gates (`Z`, `S`, `T`,
`T†`, `CZ`, `RzQ`) scale each entry. Products with a zero factor are skipped.

## Main definitions

* `qpos`, `bitAt`, `flipQ` — the bit of a qubit in a basis index and its flip.
* `ap1`, `diag1`, `cnotIdx`, `czS` — the one-qubit, diagonal, `CNOT` and `CZ` applications.
* `stepF` — one gate applied to a vector; `applyS` — a gate list.

## Main results

* `mulVec_embed1F` — a row of an embedded one-qubit matrix has two entries.
* `stepF_eq` — `stepF F g v` is `gateF F g` applied to `v` by `Matrix.mulVec`, for every gate.
* `applyS_eq` — `applyS` is the dense application of the gates of the list, in order.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.QPredCheck
open CatCrypt.Quantum.QPredGram

namespace CatCrypt.Quantum.QSparseApply

open PhaseData

variable {n : ℕ} {F : Type}

/-! ## Bits of basis indices -/

/-- The bit position of qubit `i` in a basis index of `n` qubits; qubit `0` is the most
significant bit, as in `embed1F`. -/
def qpos (i : Fin n) : ℕ := n - 1 - i.val

/-- The bit position of a qubit is below `n`. -/
theorem qpos_lt (i : Fin n) : qpos i < n := by
  have := i.isLt
  unfold qpos
  omega

/-- Distinct qubits have distinct bit positions. -/
theorem qpos_injective : Function.Injective (qpos (n := n)) := by
  intro i j h
  have := i.isLt
  have := j.isLt
  unfold qpos at h
  ext
  omega

/-- The bit of qubit `k` in the basis index `v`, as a row or column index of a one-qubit
matrix; the index formula of `embed1F` and `embed2F`. -/
def bitAt (v : ℕ) (k : Fin n) : Fin 2 := ⟨v / 2 ^ qpos k % 2, Nat.mod_lt _ (by omega)⟩

/-- The basis index `r` with the bit of qubit `i` flipped. -/
def flipQ (i : Fin n) (r : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨r.val ^^^ 2 ^ qpos i,
    Nat.xor_lt_two_pow r.isLt (Nat.pow_lt_pow_right (by norm_num) (qpos_lt i))⟩

/-- `bitAt` is the test of the bit at `qpos k`. -/
theorem bitAt_eq (v : ℕ) (k : Fin n) : bitAt v k = if v.testBit (qpos k) then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ qpos k) with h | h <;>
    simp [bitAt, Nat.testBit_eq_decide_div_mod_eq, h]

/-- The bits of `r ^^^ 2 ^ p`. -/
theorem testBit_xor_two_pow (r p m : ℕ) :
    (r ^^^ 2 ^ p).testBit m = (r.testBit m ^^ decide (p = m)) := by
  simp [Nat.testBit_xor, Nat.testBit_two_pow]

/-- Two indices below `2ⁿ` are equal when the bits of every qubit agree. -/
theorem eq_of_bitAt (a b : Fin (2 ^ n)) (h : ∀ k : Fin n, bitAt a.val k = bitAt b.val k) :
    a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m < n
  · have hq : qpos (⟨n - 1 - m, by omega⟩ : Fin n) = m := by
      unfold qpos
      simp only
      omega
    have h' := h ⟨n - 1 - m, by omega⟩
    rw [bitAt_eq, bitAt_eq, hq] at h'
    revert h'
    cases a.val.testBit m <;> cases b.val.testBit m <;> simp
  · have hle : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt hle)]

/-- The bit of qubit `k` after flipping qubit `i`. -/
theorem bitAt_flipQ (i k : Fin n) (r : Fin (2 ^ n)) :
    bitAt (flipQ i r).val k = if k = i then 1 - bitAt r.val i else bitAt r.val k := by
  rw [bitAt_eq, bitAt_eq, bitAt_eq]
  simp only [flipQ, testBit_xor_two_pow]
  by_cases hk : k = i
  · subst hk
    cases r.val.testBit (qpos k) <;> grind
  · have : qpos i ≠ qpos k := fun h => hk (qpos_injective h).symm
    simp [hk, this]

/-- Flipping qubit `i` changes its bit. -/
theorem bitAt_flipQ_ne (i : Fin n) (r : Fin (2 ^ n)) : bitAt (flipQ i r).val i ≠ bitAt r.val i := by
  rw [bitAt_flipQ, ite_eq_left rfl]
  generalize bitAt r.val i = a
  fin_cases a <;> decide

/-- Flipping a bit changes the index. -/
theorem flipQ_ne (i : Fin n) (r : Fin (2 ^ n)) : r ≠ flipQ i r := by
  intro h
  exact bitAt_flipQ_ne i r (by rw [← h])

/-- The condition of `embed1F`: the bits outside position `p` agree. -/
theorem cond1_iff (r c p : ℕ) :
    (r / 2 ^ (p + 1) = c / 2 ^ (p + 1) ∧ r % 2 ^ p = c % 2 ^ p) ↔
      ∀ m, m ≠ p → r.testBit m = c.testBit m := by
  constructor
  · rintro ⟨h1, h2⟩ m hm
    rcases Nat.lt_or_gt_of_ne hm with h | h
    · have := congrArg (Nat.testBit · m) h2
      simpa [Nat.testBit_mod_two_pow, h] using this
    · have := congrArg (Nat.testBit · (m - (p + 1))) h1
      simp only [Nat.testBit_div_two_pow] at this
      rwa [Nat.sub_add_cancel (by omega)] at this
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro m
      simp only [Nat.testBit_div_two_pow]
      exact h _ (by omega)
    · apply Nat.eq_of_testBit_eq
      intro m
      simp only [Nat.testBit_mod_two_pow]
      by_cases hm : m < p
      · simp [hm, h m (by omega)]
      · simp [hm]

/-- Indices whose bits agree outside position `p` are equal or differ in bit `p`. -/
theorem bits_iff (r c p : ℕ) :
    (∀ m, m ≠ p → r.testBit m = c.testBit m) ↔ c = r ∨ c = r ^^^ 2 ^ p := by
  constructor
  · intro h
    by_cases hp : c.testBit p = r.testBit p
    · left
      apply Nat.eq_of_testBit_eq
      intro m
      by_cases hm : m = p
      · subst hm
        exact hp
      · exact (h m hm).symm
    · right
      apply Nat.eq_of_testBit_eq
      intro m
      rw [testBit_xor_two_pow]
      by_cases hm : m = p
      · subst hm
        revert hp
        cases c.testBit m <;> cases r.testBit m <;> simp
      · simp [Ne.symm hm, h m hm]
  · rintro (rfl | rfl) m hm
    · rfl
    · simp [Ne.symm hm]

/-! ## One-qubit gates -/

/-- The entries of `embed1F`; an unfolding lemma of `embed1F`, proved by `rfl`. -/
theorem embed1F_apply [Zero F] (i : Fin n) (G : Matrix (Fin 2) (Fin 2) F) (r c : Fin (2 ^ n)) :
    embed1F n i G r c =
      if r.val / 2 ^ (qpos i + 1) = c.val / 2 ^ (qpos i + 1) ∧
          r.val % 2 ^ qpos i = c.val % 2 ^ qpos i then
        G (bitAt r.val i) (bitAt c.val i)
      else 0 := rfl

/-- A row of an embedded one-qubit matrix has two entries: at the row index and at the index with
the bit of the qubit flipped. -/
theorem mulVec_embed1F [CommRing F] (i : Fin n) (G : Matrix (Fin 2) (Fin 2) F)
    (v : Fin (2 ^ n) → F) (r : Fin (2 ^ n)) :
    (embed1F n i G *ᵥ v) r = G (bitAt r.val i) (bitAt r.val i) * v r +
      G (bitAt r.val i) (bitAt (flipQ i r).val i) * v (flipQ i r) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_add r (flipQ i r) (flipQ_ne i r)]
  · rw [embed1F_apply, embed1F_apply, ite_eq_left ⟨rfl, rfl⟩, ite_eq_left]
    exact (cond1_iff _ _ _).2 ((bits_iff _ _ _).2 (Or.inr rfl))
  · rintro c ⟨h1, h2⟩
    rw [embed1F_apply, ite_eq_right, zero_mul]
    intro h
    rcases (bits_iff _ _ _).1 ((cond1_iff _ _ _).1 h) with h' | h'
    · exact h1 (Fin.ext h')
    · exact h2 (Fin.ext h')

/-- The product `a * x`, computed as `0` when a factor is `0`. -/
def mul0 [CommRing F] [DecidableEq F] (a x : F) : F :=
  if a = 0 then 0 else if x = 0 then 0 else a * x

/-- `mul0` is the product. -/
theorem mul0_eq [CommRing F] [DecidableEq F] (a x : F) : mul0 a x = a * x := by
  unfold mul0
  split_ifs <;> simp_all

/-- A one-qubit matrix `G` on qubit `i` applied to `v`, two entries per row. -/
def ap1 [CommRing F] [DecidableEq F] (i : Fin n) (G : Matrix (Fin 2) (Fin 2) F)
    (v : Fin (2 ^ n) → F) : Fin (2 ^ n) → F := fun r =>
  mul0 (G (bitAt r.val i) (bitAt r.val i)) (v r) +
    mul0 (G (bitAt r.val i) (bitAt (flipQ i r).val i)) (v (flipQ i r))

/-- `ap1` is the application of the embedded matrix. -/
theorem ap1_eq [CommRing F] [DecidableEq F] (i : Fin n) (G : Matrix (Fin 2) (Fin 2) F)
    (v : Fin (2 ^ n) → F) : ap1 i G v = embed1F n i G *ᵥ v := by
  funext r
  simp only [ap1, mul0_eq, mulVec_embed1F]

/-- The Pauli `X` gate on qubit `i` permutes the entries. -/
theorem mulVec_embed1F_pauliX [PhaseData F] (i : Fin n) (v : Fin (2 ^ n) → F) :
    embed1F n i (pauliXF F) *ᵥ v = fun r => v (flipQ i r) := by
  funext r
  rw [mulVec_embed1F]
  have h := bitAt_flipQ_ne i r
  generalize bitAt (flipQ i r).val i = b at h ⊢
  generalize bitAt r.val i = a at h ⊢
  fin_cases a <;> fin_cases b <;> simp_all [pauliXF, mat2]

/-- The diagonal gate `diag(1, z)` on qubit `i` applied to `v`. -/
def diag1 [CommRing F] [DecidableEq F] (i : Fin n) (z : F) (v : Fin (2 ^ n) → F) :
    Fin (2 ^ n) → F := fun r => if bitAt r.val i = 1 then mul0 z (v r) else v r

/-- `diag1` is the application of the embedded diagonal matrix. -/
theorem diag1_eq [CommRing F] [DecidableEq F] (i : Fin n) (z : F) (v : Fin (2 ^ n) → F) :
    diag1 i z v = embed1F n i (mat2 1 0 0 z) *ᵥ v := by
  funext r
  rw [mulVec_embed1F, diag1, mul0_eq]
  have h := bitAt_flipQ_ne i r
  generalize bitAt (flipQ i r).val i = b at h ⊢
  generalize bitAt r.val i = a at h ⊢
  fin_cases a <;> fin_cases b <;> simp_all [mat2]

/-! ## Two-qubit gates -/

/-- The entries of `embed2F`; an unfolding lemma of `embed2F`, proved by `rfl`. -/
theorem embed2F_apply [Zero F] (i j : Fin n) (G : Matrix (Fin 4) (Fin 4) F) (r c : Fin (2 ^ n)) :
    embed2F n i j G r c =
      if ∀ k : Fin n, k ≠ i → k ≠ j → bitAt r.val k = bitAt c.val k then
        G ⟨(bitAt r.val i).val * 2 + (bitAt r.val j).val, by omega⟩
          ⟨(bitAt c.val i).val * 2 + (bitAt c.val j).val, by omega⟩
      else 0 := rfl

/-- The basis index that `CNOT` with control `c` and target `t` sends to `r`. -/
def cnotIdx (c t : Fin n) (r : Fin (2 ^ n)) : Fin (2 ^ n) :=
  if bitAt r.val c = 1 then flipQ t r else r

/-- The entries of `cnotF` at two-bit indices. -/
theorem cnotF_apply [PhaseData F] (a b a' b' : Fin 2) (h₁ : a.val * 2 + b.val < 4)
    (h₂ : a'.val * 2 + b'.val < 4) :
    cnotF F ⟨a.val * 2 + b.val, h₁⟩ ⟨a'.val * 2 + b'.val, h₂⟩ =
      if a' = a ∧ b' = (if a = 1 then 1 - b else b) then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> rfl

/-- The entries of the embedded `CNOT`: a permutation matrix. -/
theorem embed2F_cnotF_apply [PhaseData F] (c t : Fin n) (hct : c ≠ t) (r x : Fin (2 ^ n)) :
    embed2F n c t (cnotF F) r x = if x = cnotIdx c t r then 1 else 0 := by
  have hσ : ∀ k, bitAt (cnotIdx c t r).val k =
      if k = t ∧ bitAt r.val c = 1 then 1 - bitAt r.val t else bitAt r.val k := by
    intro k
    unfold cnotIdx
    by_cases hb : bitAt r.val c = 1
    · simp [hb, bitAt_flipQ]
    · simp [hb]
  rw [embed2F_apply, cnotF_apply]
  by_cases hx : x = cnotIdx c t r
  · subst hx
    rw [ite_eq_left rfl, ite_eq_left, ite_eq_left]
    · constructor
      · rw [hσ]
        simp [hct]
      · rw [hσ]
        by_cases hb : bitAt r.val c = 1 <;> simp [hb]
    · intro k _ hkt
      rw [hσ]
      simp [hkt]
  · rw [ite_eq_right hx, ite_eq_right_iff]
    intro h1
    rw [ite_eq_right_iff]
    rintro ⟨h2c, h2t⟩
    exfalso
    apply hx
    apply eq_of_bitAt
    intro k
    rw [hσ]
    by_cases hkt : k = t
    · subst hkt
      rw [h2t]
      by_cases hb : bitAt r.val c = 1 <;> simp [hb]
    · rw [ite_eq_right (fun h => hkt h.1)]
      by_cases hkc : k = c
      · subst hkc
        exact h2c
      · exact (h1 k hkc hkt).symm

/-- `CNOT` with control `c` and target `t` permutes the entries. -/
theorem mulVec_embed2F_cnotF [PhaseData F] (c t : Fin n) (hct : c ≠ t) (v : Fin (2 ^ n) → F) :
    embed2F n c t (cnotF F) *ᵥ v = fun r => v (cnotIdx c t r) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, embed2F_cnotF_apply c t hct, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The `CZ` gate on qubits `c` and `t` applied to `v`. -/
def czS [CommRing F] (c t : Fin n) (v : Fin (2 ^ n) → F) : Fin (2 ^ n) → F := fun r =>
  if bitAt r.val c = 1 ∧ bitAt r.val t = 1 then -v r else v r

/-- The entries of `czF` at two-bit indices. -/
theorem czF_apply [PhaseData F] (a b a' b' : Fin 2) (h₁ : a.val * 2 + b.val < 4)
    (h₂ : a'.val * 2 + b'.val < 4) :
    czF F ⟨a.val * 2 + b.val, h₁⟩ ⟨a'.val * 2 + b'.val, h₂⟩ =
      if a' = a ∧ b' = b then (if a = 1 ∧ b = 1 then -1 else 1) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> rfl

/-- The entries of the embedded `CZ`: a diagonal matrix. -/
theorem embed2F_czF_apply [PhaseData F] (c t : Fin n) (hct : c ≠ t) (r x : Fin (2 ^ n)) :
    embed2F n c t (czF F) r x =
      if x = r then (if bitAt r.val c = 1 ∧ bitAt r.val t = 1 then -1 else 1) else 0 := by
  rw [embed2F_apply, czF_apply]
  by_cases hx : x = r
  · subst hx
    simp
  · rw [ite_eq_right hx, ite_eq_right_iff]
    intro h1
    rw [ite_eq_right_iff]
    rintro ⟨h2c, h2t⟩
    exfalso
    apply hx
    apply eq_of_bitAt
    intro k
    by_cases hkc : k = c
    · subst hkc
      exact h2c
    · by_cases hkt : k = t
      · subst hkt
        exact h2t
      · exact (h1 k hkc hkt).symm

/-- `CZ` on qubits `c` and `t` scales the entries. -/
theorem mulVec_embed2F_czF [PhaseData F] (c t : Fin n) (hct : c ≠ t) (v : Fin (2 ^ n) → F) :
    embed2F n c t (czF F) *ᵥ v = czS c t v := by
  funext r
  simp only [Matrix.mulVec, dotProduct, embed2F_czF_apply c t hct, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, czS]
  split_ifs <;> simp

/-! ## Gates and gate lists -/

/-- One gate applied to a vector without its dense matrix; `none` where `gateF` is `none`. -/
def stepF (F : Type) [PhaseData F] [DecidableEq F] :
    Gate n → (Fin (2 ^ n) → F) → Option (Fin (2 ^ n) → F)
  | .H i, v => some (ap1 i (hadamardF F) v)
  | .X i, v => some fun r => v (flipQ i r)
  | .Y i, v => some (ap1 i (pauliYF F) v)
  | .Z i, v => some (diag1 i (-1) v)
  | .T i, v => some (diag1 i (zeta8F F) v)
  | .Tdg i, v => some (diag1 i (conj (zeta8F F)) v)
  | .S i, v => some (diag1 i (iF F) v)
  | .CNOT i j, v => some (if i = j then v else fun r => v (cnotIdx i j r))
  | .CZ i j, v => some (if i = j then v else czS i j v)
  | .Rz _ _, _ => none
  | .RzQ i a, v => if a.a = 0 then (phaseOf F a.b).map fun z => diag1 i z v else none

/-- **Sparse application is dense application**: `stepF F g v` is `gateF F g` applied to `v`. -/
theorem stepF_eq [PhaseData F] [DecidableEq F] (g : Gate n) (v : Fin (2 ^ n) → F) :
    stepF F g v = (gateF F g).map (· *ᵥ v) := by
  cases g with
  | H i => simp [stepF, gateF, ap1_eq]
  | X i => simp [stepF, gateF, mulVec_embed1F_pauliX]
  | Y i => simp [stepF, gateF, ap1_eq]
  | Z i => simp [stepF, gateF, diag1_eq, pauliZF]
  | T i => simp [stepF, gateF, diag1_eq, tGateF]
  | Tdg i => simp [stepF, gateF, diag1_eq, tDaggerF]
  | S i => simp [stepF, gateF, diag1_eq, phaseSF]
  | CNOT i j =>
    by_cases h : i = j
    · simp [stepF, gateF, h]
    · simp [stepF, gateF, h, mulVec_embed2F_cnotF i j h]
  | CZ i j =>
    by_cases h : i = j
    · simp [stepF, gateF, h]
    · simp [stepF, gateF, h, mulVec_embed2F_czF i j h]
  | Rz i θ => simp [stepF, gateF]
  | RzQ i a =>
    by_cases ha : a.a = 0
    · cases hp : phaseOf F a.b <;> simp [stepF, gateF, ha, hp, diag1_eq, phaseGateF]
    · simp [stepF, gateF, ha]

/-- A gate list applied to a vector without dense matrices, the vector tabulated after each
gate. -/
def applyS (F : Type) [PhaseData F] [DecidableEq F] :
    List (Gate n) → (Fin (2 ^ n) → F) → Option (Fin (2 ^ n) → F)
  | [], v => some v
  | g :: l, v => (stepF F g v).bind fun w => applyS F l (tabV w)

/-- `applyS` applies the matrices `gateF F g` of the list in order, by `Matrix.mulVec`. -/
theorem applyS_eq [PhaseData F] [DecidableEq F] (l : List (Gate n)) (v : Fin (2 ^ n) → F) :
    applyS F l v = l.foldlM (fun w g => (gateF F g).map (· *ᵥ w)) v := by
  induction l generalizing v with
  | nil => rfl
  | cons g l ih =>
    simp only [applyS, List.foldlM_cons, stepF_eq, tabV_eq, ih]
    cases gateF F g <;> rfl

end CatCrypt.Quantum.QSparseApply
