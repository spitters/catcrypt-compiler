/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.HQPL

/-!
# Gate lists on a sub-register and the transform at any offset

A gate list on `len` qubits placed on the qubits `[start, start + len)` of `n`
(qubit `i` becomes qubit `start + i`) realises the matrix
`I_{2^start} ⊗ M ⊗ I_{2^(n - start - len)}`, where `M` is the matrix of the
list. Qubit `0` is the most significant bit of the basis index
(`embedGate1`), so the basis index of `n` qubits is read through
`splitReg`: the triple `((h, m), l)` with `h < 2 ^ start`, `m < 2 ^ len`,
`l < 2 ^ (n - start - len)` is the index `(h * 2 ^ len + m) * 2 ^ (n - start - len) + l`,
which is `finProdFinEquiv` applied twice. The Kronecker product is taken in
the order `(I ⊗ M) ⊗ I` and reindexed along `splitReg`.

## Main definitions

* `splitReg h` — the basis index of `n` qubits as the indices of the qubits
  before, inside and after the sub-register `[start, start + len)`.
* `shiftReg h` — the qubit map `i ↦ start + i`.
* `padMatrix h M` — the matrix `I_{2^start} ⊗ M ⊗ I_{2^(n - start - len)}`.
* `padUnitary h U` — the same as an element of the unitary group.

## Main results

* `gateEmbedding_mapGate_shiftReg` — a gate relabelled into the sub-register
  embeds as the padded embedding of the gate.
* `listMatrix_map_shiftReg` — a gate list relabelled into the sub-register
  realises the padded matrix of the list.
* `listMatrix_registerGates` — the same for `HQPL.registerGates`.
* `unitaryDenote_registerGates` — the channel form.
* `unitaryDenote_lowerRegisterOp_qft_offset` — the lowered `qft start len`
  denotes the channel of `I ⊗ qftUnitary len ⊗ I`.
* `unitaryDenote_lowerRegisterOp_iqft_offset` — the lowered `iqft start len`
  denotes the channel of `I ⊗ (qftUnitary len)⁻¹ ⊗ I`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix Kronecker
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.UnitaryChannel
open CatCrypt.Quantum.Optimization.DisjointCommute
open CatCrypt.Quantum.Optimization.MixedCommute

noncomputable section

namespace CatCrypt.Quantum.QFT

variable {n start len : ℕ}

/-! ## The basis index split around a sub-register -/

theorem pow_splitReg (h : start + len ≤ n) :
    2 ^ start * 2 ^ len * 2 ^ (n - start - len) = 2 ^ n := by
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- The basis index of `n` qubits as the indices of the qubits before, inside
    and after the sub-register `[start, start + len)`; the first component is
    the most significant. -/
def splitReg (h : start + len ≤ n) :
    (Fin (2 ^ start) × Fin (2 ^ len)) × Fin (2 ^ (n - start - len)) ≃ Fin (2 ^ n) :=
  ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv).trans
    (finCongr (pow_splitReg h))

theorem splitReg_val (h : start + len ≤ n) (a : Fin (2 ^ start)) (m : Fin (2 ^ len))
    (l : Fin (2 ^ (n - start - len))) :
    (splitReg h ((a, m), l)).val = 2 ^ (n - start - len) * (2 ^ len * a.val + m.val) + l.val := by
  simp [splitReg, add_comm]

theorem testBit_splitReg (h : start + len ≤ n) (a : Fin (2 ^ start)) (m : Fin (2 ^ len))
    (l : Fin (2 ^ (n - start - len))) (p : ℕ) :
    (splitReg h ((a, m), l)).val.testBit p
      = if p < n - start - len then l.val.testBit p
        else if p - (n - start - len) < len then m.val.testBit (p - (n - start - len))
        else a.val.testBit (p - (n - start - len) - len) := by
  rw [splitReg_val, Nat.testBit_two_pow_mul_add _ l.isLt]
  split_ifs
  · rfl
  · rw [Nat.testBit_two_pow_mul_add _ m.isLt, ite_eq_left ‹_›]
  · rw [Nat.testBit_two_pow_mul_add _ m.isLt, ite_eq_right ‹_›]

private theorem testBit_fin_ge {k : ℕ} (b : Fin (2 ^ k)) {p : ℕ} (hp : k ≤ p) :
    b.val.testBit p = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by norm_num) hp))

private theorem fin_eq_of_testBit {k : ℕ} {b b' : Fin (2 ^ k)}
    (hb : ∀ p, p < k → b.val.testBit p = b'.val.testBit p) : b = b' := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hp : p < k
  · exact hb p hp
  · rw [testBit_fin_ge b (not_lt.mp hp), testBit_fin_ge b' (not_lt.mp hp)]

/-- Two split indices agree at every bit position outside the image of a set
    `Q` of positions of the sub-register exactly when they agree before and
    after the sub-register and agree inside it outside `Q`. -/
theorem splitReg_agree_iff (h : start + len ≤ n) (Q : ℕ → Prop) (hQ : ∀ q, Q q → q < len)
    (a a' : Fin (2 ^ start)) (m m' : Fin (2 ^ len)) (l l' : Fin (2 ^ (n - start - len))) :
    (∀ p, ¬ (n - start - len ≤ p ∧ Q (p - (n - start - len))) →
        (splitReg h ((a, m), l)).val.testBit p = (splitReg h ((a', m'), l')).val.testBit p)
      ↔ a = a' ∧ l = l' ∧ ∀ q, ¬ Q q → m.val.testBit q = m'.val.testBit q := by
  constructor
  · intro H
    refine ⟨fin_eq_of_testBit fun q _ => ?_, fin_eq_of_testBit fun q hq => ?_, fun q hq => ?_⟩
    · have hh := H (q + (n - start - len) + len) (fun ⟨_, hQq⟩ => by
        have := hQ _ hQq
        omega)
      rw [testBit_splitReg, testBit_splitReg, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)] at hh
      rwa [show q + (n - start - len) + len - (n - start - len) - len = q by omega] at hh
    · have hh := H q (fun ⟨hle, _⟩ => by omega)
      rwa [testBit_splitReg, testBit_splitReg, ite_eq_left hq, ite_eq_left hq] at hh
    · by_cases hql : q < len
      · have hq' : q + (n - start - len) - (n - start - len) = q := by omega
        have hh := H (q + (n - start - len)) (fun ⟨_, hQq⟩ => hq (hq' ▸ hQq))
        have h1 : ¬ q + (n - start - len) < n - start - len := by omega
        simpa only [testBit_splitReg, ite_eq_right h1, hq', ite_eq_left hql] using hh
      · rw [testBit_fin_ge m (not_lt.mp hql), testBit_fin_ge m' (not_lt.mp hql)]
  · rintro ⟨rfl, rfl, H⟩ p hp
    rw [testBit_splitReg, testBit_splitReg]
    split_ifs with h1 h2
    · rfl
    · exact H _ (fun hQq => hp ⟨not_lt.mp h1, hQq⟩)
    · rfl

/-! ## The qubit map into the sub-register -/

/-- The qubit map `i ↦ start + i` from `len` qubits into `n`. -/
def shiftReg (h : start + len ≤ n) (i : Fin len) : Fin n :=
  ⟨start + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt start) h⟩

theorem shiftReg_injective (h : start + len ≤ n) : Function.Injective (shiftReg h) := by
  intro i j hij
  apply Fin.ext
  have := congrArg Fin.val hij
  simp only [shiftReg] at this
  omega

theorem pos_shiftReg (h : start + len ≤ n) (i : Fin len) :
    pos n (shiftReg h i) = n - start - len + pos len i := by
  have := i.isLt
  simp only [pos, shiftReg]
  omega

theorem gbit_shiftReg_splitReg (h : start + len ≤ n) (i : Fin len) (a : Fin (2 ^ start))
    (m : Fin (2 ^ len)) (l : Fin (2 ^ (n - start - len))) :
    gbit n (shiftReg h i) (splitReg h ((a, m), l)).val = gbit len i m.val := by
  apply Fin.ext
  have := pos_lt i
  rw [gbit_eq_testBit, gbit_eq_testBit, testBit_splitReg, pos_shiftReg, ite_eq_right (by omega),
    ite_eq_left (by omega)]
  congr 2
  omega

theorem idx4_shiftReg_splitReg (h : start + len ≤ n) (i j : Fin len) (a : Fin (2 ^ start))
    (m : Fin (2 ^ len)) (l : Fin (2 ^ (n - start - len))) :
    idx4 n (shiftReg h i) (shiftReg h j) (splitReg h ((a, m), l)).val = idx4 len i j m.val := by
  simp only [idx4, gbit_shiftReg_splitReg]

theorem match_shiftReg_splitReg (h : start + len ≤ n) (i : Fin len) (a a' : Fin (2 ^ start))
    (m m' : Fin (2 ^ len)) (l l' : Fin (2 ^ (n - start - len))) :
    Match n (shiftReg h i) (splitReg h ((a, m), l)).val (splitReg h ((a', m'), l')).val
      ↔ a = a' ∧ l = l' ∧ Match len i m.val m'.val := by
  have hQ : ∀ q, q = pos len i → q < len := fun q hq => hq ▸ pos_lt i
  have key := splitReg_agree_iff h (fun q => q = pos len i) hQ a a' m m' l l'
  have e1 : (∀ p, p ≠ pos n (shiftReg h i) →
        (splitReg h ((a, m), l)).val.testBit p = (splitReg h ((a', m'), l')).val.testBit p)
      ↔ (∀ p, ¬ (n - start - len ≤ p ∧ p - (n - start - len) = pos len i) →
        (splitReg h ((a, m), l)).val.testBit p = (splitReg h ((a', m'), l')).val.testBit p) := by
    refine forall_congr' fun p => imp_congr_left ?_
    rw [pos_shiftReg]
    have := pos_lt i
    omega
  rw [Match, Match, e1, key]

theorem match2_shiftReg_splitReg (h : start + len ≤ n) (i j : Fin len) (a a' : Fin (2 ^ start))
    (m m' : Fin (2 ^ len)) (l l' : Fin (2 ^ (n - start - len))) :
    Match2 n (shiftReg h i) (shiftReg h j) (splitReg h ((a, m), l)).val
        (splitReg h ((a', m'), l')).val
      ↔ a = a' ∧ l = l' ∧ Match2 len i j m.val m'.val := by
  have hQ : ∀ q, (q = pos len i ∨ q = pos len j) → q < len := by
    rintro q (hq | hq) <;> exact hq ▸ pos_lt _
  have key := splitReg_agree_iff h (fun q => q = pos len i ∨ q = pos len j) hQ a a' m m' l l'
  have e1 : (∀ p, p ≠ pos n (shiftReg h i) → p ≠ pos n (shiftReg h j) →
        (splitReg h ((a, m), l)).val.testBit p = (splitReg h ((a', m'), l')).val.testBit p)
      ↔ (∀ p, ¬ (n - start - len ≤ p ∧ (p - (n - start - len) = pos len i
          ∨ p - (n - start - len) = pos len j)) →
        (splitReg h ((a, m), l)).val.testBit p = (splitReg h ((a', m'), l')).val.testBit p) := by
    refine forall_congr' fun p => ?_
    rw [pos_shiftReg, pos_shiftReg]
    have := pos_lt i
    have := pos_lt j
    constructor
    · intro H hp
      exact H (by omega) (by omega)
    · intro H h1 h2
      exact H (by omega)
  have e2 : (∀ q, ¬ (q = pos len i ∨ q = pos len j) → m.val.testBit q = m'.val.testBit q)
      ↔ Match2 len i j m.val m'.val := by
    refine forall_congr' fun q => ?_
    constructor
    · intro H h1 h2
      exact H (by omega)
    · intro H hq
      exact H (fun e => hq (Or.inl e)) (fun e => hq (Or.inr e))
  rw [Match2, e1, key, e2]

/-! ## The padded matrix -/

/-- The matrix `I_{2^start} ⊗ M ⊗ I_{2^(n - start - len)}` on `n` qubits, the
    Kronecker product reindexed along `splitReg`. -/
def padMatrix (h : start + len ≤ n) (M : Matrix (Fin (2 ^ len)) (Fin (2 ^ len)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.reindex (splitReg h) (splitReg h)
    (((1 : Matrix (Fin (2 ^ start)) (Fin (2 ^ start)) ℂ) ⊗ₖ M) ⊗ₖ
      (1 : Matrix (Fin (2 ^ (n - start - len))) (Fin (2 ^ (n - start - len))) ℂ))

theorem padMatrix_apply (h : start + len ≤ n) (M : Matrix (Fin (2 ^ len)) (Fin (2 ^ len)) ℂ)
    (a a' : Fin (2 ^ start)) (m m' : Fin (2 ^ len)) (l l' : Fin (2 ^ (n - start - len))) :
    padMatrix h M (splitReg h ((a, m), l)) (splitReg h ((a', m'), l'))
      = (1 : Matrix (Fin (2 ^ start)) (Fin (2 ^ start)) ℂ) a a' * M m m'
        * (1 : Matrix (Fin (2 ^ (n - start - len))) (Fin (2 ^ (n - start - len))) ℂ) l l' := by
  simp [padMatrix]

theorem padMatrix_mul (h : start + len ≤ n) (M M' : Matrix (Fin (2 ^ len)) (Fin (2 ^ len)) ℂ) :
    padMatrix h M * padMatrix h M' = padMatrix h (M * M') := by
  simp only [padMatrix, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]

theorem padMatrix_one (h : start + len ≤ n) :
    padMatrix h (1 : Matrix (Fin (2 ^ len)) (Fin (2 ^ len)) ℂ) = 1 := by
  simp only [padMatrix, Matrix.one_kronecker_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

theorem padMatrix_conjTranspose (h : start + len ≤ n)
    (M : Matrix (Fin (2 ^ len)) (Fin (2 ^ len)) ℂ) :
    (padMatrix h M)ᴴ = padMatrix h Mᴴ := by
  simp only [padMatrix, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Two matrices on `n` qubits are equal when they agree at all split
    indices. -/
theorem ext_splitReg (h : start + len ≤ n) {M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hMN : ∀ a m l a' m' l', M (splitReg h ((a, m), l)) (splitReg h ((a', m'), l'))
      = N (splitReg h ((a, m), l)) (splitReg h ((a', m'), l'))) :
    M = N := by
  ext r c
  obtain ⟨⟨⟨a, m⟩, l⟩, rfl⟩ := (splitReg h).surjective r
  obtain ⟨⟨⟨a', m'⟩, l'⟩, rfl⟩ := (splitReg h).surjective c
  exact hMN a m l a' m' l'

/-- `I ⊗ U ⊗ I` as an element of the unitary group. -/
def padUnitary (h : start + len ≤ n) (U : Matrix.unitaryGroup (Fin (2 ^ len)) ℂ) :
    Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  ⟨padMatrix h U.val, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, padMatrix_conjTranspose,
      padMatrix_mul, ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2,
      padMatrix_one]⟩

@[simp]
theorem padUnitary_val (h : start + len ≤ n) (U : Matrix.unitaryGroup (Fin (2 ^ len)) ℂ) :
    (padUnitary h U).val = padMatrix h U.val := rfl

/-! ## Gates relabelled into the sub-register -/

/-- A one-qubit gate on qubit `start + i` is the padded one-qubit gate on
    qubit `i`. -/
theorem embedGate1_shiftReg (h : start + len ≤ n) (i : Fin len) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    embedGate1 n (shiftReg h i) G = padMatrix h (embedGate1 len i G) := by
  refine ext_splitReg h fun a m l a' m' l' => ?_
  rw [padMatrix_apply, embedGate1_apply, embedGate1_apply, gbit_shiftReg_splitReg,
    gbit_shiftReg_splitReg, Matrix.one_apply, Matrix.one_apply]
  by_cases haa : a = a'
  · by_cases hll : l = l'
    · by_cases hM : Match len i m.val m'.val
      · rw [ite_eq_left ((match_shiftReg_splitReg h i a a' m m' l l').mpr ⟨haa, hll, hM⟩),
          ite_eq_left haa, ite_eq_left hll, ite_eq_left hM, one_mul, mul_one]
      · rw [ite_eq_right (fun e => hM ((match_shiftReg_splitReg h i a a' m m' l l').mp e).2.2),
          ite_eq_right hM, mul_zero, zero_mul]
    · rw [ite_eq_right (fun e => hll ((match_shiftReg_splitReg h i a a' m m' l l').mp e).2.1),
        ite_eq_right hll, mul_zero]
  · rw [ite_eq_right (fun e => haa ((match_shiftReg_splitReg h i a a' m m' l l').mp e).1),
      ite_eq_right haa, zero_mul, zero_mul]

/-- A two-qubit gate on qubits `start + i`, `start + j` is the padded
    two-qubit gate on qubits `i`, `j`. -/
theorem embedGate2_shiftReg (h : start + len ≤ n) {i j : Fin len} (hij : i ≠ j)
    (G : Matrix (Fin 4) (Fin 4) ℂ) :
    embedGate2 n (shiftReg h i) (shiftReg h j) G
        (fun e => hij (shiftReg_injective h e))
      = padMatrix h (embedGate2 len i j G hij) := by
  refine ext_splitReg h fun a m l a' m' l' => ?_
  rw [padMatrix_apply, embedGate2_apply, embedGate2_apply, idx4_shiftReg_splitReg,
    idx4_shiftReg_splitReg, Matrix.one_apply, Matrix.one_apply]
  by_cases haa : a = a'
  · by_cases hll : l = l'
    · by_cases hM : Match2 len i j m.val m'.val
      · rw [ite_eq_left ((match2_shiftReg_splitReg h i j a a' m m' l l').mpr ⟨haa, hll, hM⟩),
          ite_eq_left haa, ite_eq_left hll, ite_eq_left hM, one_mul, mul_one]
      · rw [ite_eq_right (fun e => hM ((match2_shiftReg_splitReg h i j a a' m m' l l').mp e).2.2),
          ite_eq_right hM, mul_zero, zero_mul]
    · rw [ite_eq_right (fun e => hll ((match2_shiftReg_splitReg h i j a a' m m' l l').mp e).2.1),
        ite_eq_right hll, mul_zero]
  · rw [ite_eq_right (fun e => haa ((match2_shiftReg_splitReg h i j a a' m m' l l').mp e).1),
      ite_eq_right haa, zero_mul, zero_mul]

/-- A gate relabelled into the sub-register embeds as the padded embedding of
    the gate. -/
theorem gateEmbedding_mapGate_shiftReg (h : start + len ≤ n) (g : Gate len) :
    gateEmbedding (mapGate (shiftReg h) g) = padMatrix h (gateEmbedding g) := by
  cases g with
  | CNOT c t =>
    by_cases hct : c = t
    · simp only [mapGate, gateEmbedding, hct, dite_eq_left, padMatrix_one]
    · have h' : shiftReg h c ≠ shiftReg h t := fun e => hct (shiftReg_injective h e)
      simp only [mapGate, gateEmbedding, dite_eq_right hct, dite_eq_right h']
      exact embedGate2_shiftReg h hct _
  | CZ c t =>
    by_cases hct : c = t
    · simp only [mapGate, gateEmbedding, hct, dite_eq_left, padMatrix_one]
    · have h' : shiftReg h c ≠ shiftReg h t := fun e => hct (shiftReg_injective h e)
      simp only [mapGate, gateEmbedding, dite_eq_right hct, dite_eq_right h']
      exact embedGate2_shiftReg h hct _
  | _ => simp only [mapGate, gateEmbedding, embedGate1_shiftReg]

/-- A gate list relabelled into the sub-register realises the padded matrix
    of the list. -/
theorem listMatrix_map_shiftReg (h : start + len ≤ n) (l : List (Gate len)) :
    listMatrix (l.map (mapGate (shiftReg h))) = padMatrix h (listMatrix l) := by
  induction l with
  | nil => rw [List.map_nil, listMatrix_nil, listMatrix_nil, padMatrix_one]
  | cons g l ih =>
    rw [List.map_cons, listMatrix_cons, listMatrix_cons, ih, gateEmbedding_mapGate_shiftReg,
      padMatrix_mul]

end CatCrypt.Quantum.QFT

namespace CatCrypt.Quantum.HQPL

open CatCrypt.Quantum.QFT

variable {n start len : ℕ}

/-- `registerGates` is the relabelling along `shiftReg` when the
    sub-register fits. -/
theorem registerGates_eq_map (h : start + len ≤ n) (l : List (Gate len)) :
    (registerGates start len l : List (Gate n)) = l.map (mapGate (shiftReg h)) := by
  rw [registerGates, dite_eq_left h]
  rfl

/-- A gate list placed on the sub-register `[start, start + len)` realises
    `I_{2^start} ⊗ M ⊗ I_{2^(n - start - len)}`, `M` the matrix of the list. -/
theorem listMatrix_registerGates (h : start + len ≤ n) (l : List (Gate len)) :
    listMatrix (registerGates start len l : List (Gate n)) = padMatrix h (listMatrix l) := by
  rw [registerGates_eq_map h, listMatrix_map_shiftReg]

/-- A gate list placed on the sub-register `[start, start + len)` denotes the
    channel of `I ⊗ U ⊗ I` when the list denotes the channel of `U`. -/
theorem unitaryDenote_registerGates (h : start + len ≤ n) (l : List (Gate len))
    (U : Matrix.unitaryGroup (Fin (2 ^ len)) ℂ) (hU : listMatrix l = U.val) :
    unitaryDenote (Circuit.ofList (registerGates start len l : List (Gate n)))
      = unitaryChannel (padUnitary h U) := by
  rw [unitaryDenote_ofList]
  congr 1
  exact Subtype.ext ((listMatrix_registerGates h l).trans (by rw [hU]; rfl))

/-- The lowered `qft start len` denotes the channel of
    `I_{2^start} ⊗ qftUnitary len ⊗ I_{2^(n - start - len)}`. -/
theorem unitaryDenote_lowerRegisterOp_qft_offset (h : start + len ≤ n) :
    unitaryDenote (Circuit.ofList (lowerRegisterOp (.qft start len : RegisterOps n)))
      = unitaryChannel (padUnitary h (qftUnitary len)) :=
  unitaryDenote_registerGates h _ _ (qftGates_matrix len)

/-- The lowered `iqft start len` denotes the channel of
    `I_{2^start} ⊗ (qftUnitary len)⁻¹ ⊗ I_{2^(n - start - len)}`. -/
theorem unitaryDenote_lowerRegisterOp_iqft_offset (h : start + len ≤ n) :
    unitaryDenote (Circuit.ofList (lowerRegisterOp (.iqft start len : RegisterOps n)))
      = unitaryChannel (padUnitary h (qftUnitary len)⁻¹) :=
  unitaryDenote_registerGates h _ _ (qftInvGates_matrix len)

end CatCrypt.Quantum.HQPL
