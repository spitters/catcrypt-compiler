/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPredCheck

/-!
# Structural reduction of quantum predicate formulas to a Gram matrix

The positivity of a formula `A = ∑ λᵢ Nᵢ` in additive normal form is decided on a Gram matrix
whose size is the number of rank-one terms of the expansion, not on the `2ⁿ × 2ⁿ` matrix of
`A` (Ying, arXiv 2612.00595, Lemma 6.1 and equations 21 to 25).

Every nomial `N` has a factor `K_N` with `⟦N⟧ = K_N K_Nᴴ` (`factor`); `K_N` acts on the closed
support of `N` (its atoms and every qubit a shift, gate or measurement node touches), and
`K_N = K_N P_N` for the product `P_N` of the atom projectors (`atomProj`), a diagonal 0/1
matrix. Hence `⟦N⟧ = ∑ₓ |K_N x⟩⟨K_N x|` over the basis states `x` that agree with the atoms
(`seed`), and a nomial whose atoms cover every qubit is rank one (Lemma 6.1). The rank-one terms
are vectors on the full register; the vectors `|v_N⟩` of the paper on the support of `N` are not
constructed. For columns `J` with real coefficients `D`,
`J D Jᴴ` is positive semidefinite iff `(JᴴJ) D (JᴴJ)` is.

## Main definitions

* `supp`, `WFs` — the closed support of a nomial and well-formedness with respect to it.
* `qsupp`, `QWFs` — the same for formulas.
* `factor`, `atomProj`, `seed` — the factor `K_N`, the atom projector and its diagonal.
* `rankSum`, `colMat`, `coeffs` — a sum of real multiples of rank-one terms as `J D Jᴴ`.
* `expand` — the rank-one expansion of an additive normal form.
* `applyZ8`, `expandZ8`, `gramT`, `gramCheck` — the expansion and the Gram test over `Z8`.

## Main results

* `denote_eq_factor_mul` — `⟦N⟧ = K_N K_Nᴴ` (Lemma 6.1, factor form).
* `denote_eq_sum_seed` — `⟦N⟧` is the sum of the rank-one terms of the columns of `K_N` at the
  seeds (Lemma 6.1 (a), expansion into rank-one terms).
* `denote_rankOne_of_qv_eq_univ` — a nomial whose atoms cover every qubit is rank one.
* `qwfs_of_wf`, `normalize_wfs` — the normal form of a well-formed formula consists of nomials
  well formed on closed supports (Lemma 6.1 (b), corrected); `normalize_not_wf` shows that the
  nomials need not satisfy `WF`.
* `posSemidef_iff_gram` — `J D Jᴴ ⪰ 0 ↔ (JᴴJ) D (JᴴJ) ⪰ 0`.
* `positive_of_gram` — the structural reduction for a formula.
* `posSemidef_of_gramCheck` — soundness of the exact Gram test.
* `ghz_positive` — `P₀₀₀ + P₁₁₁ - |GHZ⟩⟨GHZ| ⪰ 0` on three qubits by a `3 × 3` Gram test.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open CatCrypt.Quantum CatCrypt.Quantum.QPredSat CatCrypt.Quantum.QPredCheck
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.QubitSupport CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.Optimization.DisjointCommute CatCrypt.Quantum.QRegister
open CatCrypt.Quantum.QPred

namespace CatCrypt.Quantum.QPredGram

variable {n : ℕ}

/-! ## Closed supports -/

/-- The closed support of a formula. -/
def qsupp : QPred n → Finset (Fin n)
  | .zero q => {q}
  | .one q => {q}
  | .smul _ A => qsupp A
  | .add A B => qsupp A ∪ qsupp B
  | .tensor A B => qsupp A ∪ qsupp B
  | .shift _ _ q A => insert q (qsupp A)
  | .gate g A => (wires g).toFinset ∪ qsupp A
  | .meas _ q A => insert q (qsupp A)

/-- Well-formedness of a formula on closed supports. -/
def QWFs : QPred n → Prop
  | .zero _ => True
  | .one _ => True
  | .smul _ A => QWFs A
  | .add A B => QWFs A ∧ QWFs B
  | .tensor A B => QWFs A ∧ QWFs B ∧ Disjoint (qsupp A) (qsupp B)
  | .shift _ _ _ A => QWFs A
  | .gate _ A => QWFs A
  | .meas _ _ A => QWFs A

/-- Decidability of `QWFs`. -/
instance decQWFs : (A : QPred n) → Decidable (QWFs A)
  | .zero _ => isTrue trivial
  | .one _ => isTrue trivial
  | .smul _ A => decQWFs A
  | .add A B =>
    haveI := decQWFs A; haveI := decQWFs B
    inferInstanceAs (Decidable (QWFs A ∧ QWFs B))
  | .tensor A B =>
    haveI := decQWFs A; haveI := decQWFs B
    inferInstanceAs (Decidable (QWFs A ∧ QWFs B ∧ Disjoint (qsupp A) (qsupp B)))
  | .shift _ _ _ A => decQWFs A
  | .gate _ A => decQWFs A
  | .meas _ _ A => decQWFs A

/-- The closed support of a nomial: its atoms and every qubit that a shift, gate or measurement
    node touches. -/
def supp (N : Nomial n) : Finset (Fin n) := qsupp N.toQPred

/-- Well-formedness of a nomial on closed supports: the factors of every tensor have disjoint
    closed supports. -/
def WFs (N : Nomial n) : Prop := QWFs N.toQPred

/-- Decidability of `WFs`. -/
instance decWFs (N : Nomial n) : Decidable (WFs N) := decQWFs N.toQPred

/-- On a well-formed formula the closed support is the support. -/
theorem qsupp_eq_qv : ∀ {A : QPred n}, WF A → qsupp A = qv A
  | .zero _, _ => rfl
  | .one _, _ => rfl
  | .smul _ A, h => qsupp_eq_qv (A := A) h
  | .add _ _, h => by rw [qsupp, qv, qsupp_eq_qv h.1, qsupp_eq_qv h.2]
  | .tensor _ _, h => by rw [qsupp, qv, qsupp_eq_qv h.1, qsupp_eq_qv h.2.1]
  | .shift _ _ _ _, h => by
    rw [qsupp, qv, qsupp_eq_qv h.1, Finset.insert_eq_of_mem h.2]
  | .gate _ _, h => by
    rw [qsupp, qv, qsupp_eq_qv h.1]
    exact Finset.union_eq_right.2 fun q hq => h.2 q (by simpa using hq)
  | .meas _ _ _, h => by
    rw [qsupp, qv, qsupp_eq_qv h.1, Finset.insert_eq_of_mem h.2]

/-- A well-formed formula is well formed on closed supports. -/
theorem qwfs_of_wf : ∀ {A : QPred n}, WF A → QWFs A
  | .zero _, _ => trivial
  | .one _, _ => trivial
  | .smul _ A, h => qwfs_of_wf (A := A) h
  | .add _ _, h => ⟨qwfs_of_wf h.1, qwfs_of_wf h.2⟩
  | .tensor _ _, h => ⟨qwfs_of_wf h.1, qwfs_of_wf h.2.1, by
      rw [qsupp_eq_qv h.1, qsupp_eq_qv h.2.1]; exact h.2.2⟩
  | .shift _ _ _ A, h => qwfs_of_wf (A := A) h.1
  | .gate _ A, h => qwfs_of_wf (A := A) h.1
  | .meas _ _ A, h => qwfs_of_wf (A := A) h.1

/-- A well-formed nomial is well formed on closed supports. -/
theorem wfs_of_wf {N : Nomial n} (h : WF N.toQPred) : WFs N :=
  qwfs_of_wf h

/-- **Lemma 6.1 (b), corrected.** Every nomial of the normal form of a formula well formed on
    closed supports is well formed on closed supports, with closed support inside that of the
    formula. -/
theorem normalize_wfs : ∀ {A : QPred n}, QWFs A →
    ∀ p ∈ QPred.normalize A, WFs p.2 ∧ supp p.2 ⊆ qsupp A
  | .zero _, _ => by simp [QPred.normalize, WFs, supp, qsupp, Nomial.toQPred, QWFs]
  | .one _, _ => by simp [QPred.normalize, WFs, supp, qsupp, Nomial.toQPred, QWFs]
  | .smul _ A, h => by
    have ih := normalize_wfs (A := A) h
    simp only [QPred.normalize, List.mem_map, qsupp]
    rintro p ⟨a, ha, rfl⟩
    exact ih a ha
  | .add A B, h => by
    have ihA := normalize_wfs (A := A) h.1
    have ihB := normalize_wfs (A := B) h.2
    simp only [QPred.normalize, List.mem_append, qsupp]
    rintro p (hp | hp)
    · exact ⟨(ihA p hp).1, (ihA p hp).2.trans Finset.subset_union_left⟩
    · exact ⟨(ihB p hp).1, (ihB p hp).2.trans Finset.subset_union_right⟩
  | .tensor A B, h => by
    have ihA := normalize_wfs (A := A) h.1
    have ihB := normalize_wfs (A := B) h.2.1
    simp only [QPred.normalize, List.mem_flatMap, List.mem_map]
    rintro p ⟨a, ha, b, hb, rfl⟩
    refine ⟨⟨(ihA a ha).1, (ihB b hb).1, ?_⟩, ?_⟩
    · exact Finset.disjoint_of_subset_left (ihA a ha).2
        (Finset.disjoint_of_subset_right (ihB b hb).2 h.2.2)
    · simp only [supp, qsupp, Nomial.toQPred]
      exact Finset.union_subset_union (ihA a ha).2 (ihB b hb).2
  | .shift _ _ _ A, h => by
    have ih := normalize_wfs (A := A) h
    simp only [QPred.normalize, List.mem_map]
    rintro p ⟨a, ha, rfl⟩
    exact ⟨(ih a ha).1, Finset.insert_subset_insert _ (ih a ha).2⟩
  | .gate _ A, h => by
    have ih := normalize_wfs (A := A) h
    simp only [QPred.normalize, List.mem_map]
    rintro p ⟨a, ha, rfl⟩
    exact ⟨(ih a ha).1, Finset.union_subset_union subset_rfl (ih a ha).2⟩
  | .meas _ _ A, h => by
    have ih := normalize_wfs (A := A) h
    simp only [QPred.normalize, List.mem_map]
    rintro p ⟨a, ha, rfl⟩
    exact ⟨(ih a ha).1, Finset.insert_subset_insert _ (ih a ha).2⟩

/-- The nomials of the normal form of a well-formed formula need not satisfy `WF`:
    `[0 ▷ 0]₀ (0₀ + 0₁)` is well formed, and its nomial `[0 ▷ 0]₀ 0₁` is not. -/
theorem normalize_not_wf : ∃ A : QPred 2, WF A ∧ ∃ p ∈ QPred.normalize A, ¬ WF p.2.toQPred := by
  refine ⟨.shift false false 0 (.add (.zero 0) (.zero 1)), ?_,
    (1, .shift false false 0 (.zero 1)), ?_, ?_⟩
  · simp [WF, qv]
  · simp [QPred.normalize]
  · simp [Nomial.toQPred, WF, qv]

/-! ## The factor of a nomial -/

/-- The factor `K_N` of a nomial, with `⟦N⟧ = K_N K_Nᴴ` (`denote_eq_factor_mul`). -/
noncomputable def factor : Nomial n → Mat n
  | .zero q => embedGate1 n q proj0
  | .one q => embedGate1 n q proj1
  | .shift i j q N => embedGate1 n q (ket i j) * factor N
  | .tensor N M => factor N * factor M
  | .gate g N => (gateEmbedding g)ᴴ * factor N
  | .meas m q N => embedGate1 n q (projB m) * factor N

/-- The product `P_N` of the atom projectors of a nomial. -/
noncomputable def atomProj : Nomial n → Mat n
  | .zero q => embedGate1 n q proj0
  | .one q => embedGate1 n q proj1
  | .shift _ _ _ N => atomProj N
  | .tensor N M => atomProj N * atomProj M
  | .gate _ N => atomProj N
  | .meas _ _ N => atomProj N

/-- The basis states that agree with every atom of a nomial: the diagonal of `P_N`. -/
def seed : Nomial n → Fin (2 ^ n) → Bool
  | .zero q, x => decide (gbit n q x.val = 0)
  | .one q, x => decide (gbit n q x.val = 1)
  | .shift _ _ _ N, x => seed N x
  | .tensor N M, x => seed N x && seed M x
  | .gate _ N, x => seed N x
  | .meas _ _ N, x => seed N x

/-- The factor acts on the closed support. -/
theorem acts_factor : ∀ N : Nomial n, Acts (supp N) (factor N)
  | .zero q => acts_embedGate1 (by simp [supp, qsupp, Nomial.toQPred]) _
  | .one q => acts_embedGate1 (by simp [supp, qsupp, Nomial.toQPred]) _
  | .shift _ _ q N =>
    (acts_embedGate1 (by simp [supp, qsupp, Nomial.toQPred]) _).mul
      ((acts_factor N).mono (by simp [supp, qsupp, Nomial.toQPred]))
  | .tensor N M =>
    ((acts_factor N).mono Finset.subset_union_left).mul
      ((acts_factor M).mono Finset.subset_union_right)
  | .gate g N => by
    have hU : Acts (supp (.gate g N)) (gateEmbedding g) :=
      actsOn_gateEmbedding fun q hq =>
        avoids_of_not_mem fun hw => hq (by simp [supp, qsupp, Nomial.toQPred, hw])
    exact hU.conjTranspose.mul ((acts_factor N).mono Finset.subset_union_right)
  | .meas _ q N =>
    (acts_embedGate1 (by simp [supp, qsupp, Nomial.toQPred]) _).mul
      ((acts_factor N).mono (by simp [supp, qsupp, Nomial.toQPred]))

/-- The atom projector acts on the closed support. -/
theorem acts_atomProj : ∀ N : Nomial n, Acts (supp N) (atomProj N)
  | .zero q => acts_embedGate1 (by simp [supp, qsupp, Nomial.toQPred]) _
  | .one q => acts_embedGate1 (by simp [supp, qsupp, Nomial.toQPred]) _
  | .shift _ _ q N => (acts_atomProj N).mono (by simp [supp, qsupp, Nomial.toQPred])
  | .tensor N M =>
    ((acts_atomProj N).mono Finset.subset_union_left).mul
      ((acts_atomProj M).mono Finset.subset_union_right)
  | .gate g N => (acts_atomProj N).mono Finset.subset_union_right
  | .meas _ q N => (acts_atomProj N).mono (by simp [supp, qsupp, Nomial.toQPred])

/-- Matrices acting on disjoint sets of qubits commute. -/
theorem commute_of_acts {S T : Finset (Fin n)} {A B : Mat n} (hA : Acts S A) (hB : Acts T B)
    (h : Disjoint S T) : Commute A B :=
  hA.commute hB fun q hq hq' =>
    Finset.disjoint_left.mp h (by simpa using hq) (by simpa using hq')

/-- The embedded projector `0_q` is the diagonal matrix of the basis states reading `0` at `q`. -/
theorem embed_proj0_eq_diagonal (q : Fin n) :
    embedGate1 n q proj0 = Matrix.diagonal fun x : Fin (2 ^ n) =>
      if gbit n q x.val = 0 then 1 else 0 := by
  rw [embedGate1_eq_diagonal q isDiagonal_proj0]
  congr 1
  funext x
  generalize gbit n q x.val = a
  fin_cases a <;> simp [proj0]

/-- The embedded projector `1_q` is the diagonal matrix of the basis states reading `1` at `q`. -/
theorem embed_proj1_eq_diagonal (q : Fin n) :
    embedGate1 n q proj1 = Matrix.diagonal fun x : Fin (2 ^ n) =>
      if gbit n q x.val = 1 then 1 else 0 := by
  rw [embedGate1_eq_diagonal q isDiagonal_proj1]
  congr 1
  funext x
  generalize gbit n q x.val = a
  fin_cases a <;> simp [proj1]

/-- The atom projector is the diagonal matrix of the seeds. -/
theorem atomProj_eq_diagonal : ∀ N : Nomial n,
    atomProj N = Matrix.diagonal fun x => if seed N x then 1 else 0
  | .zero q => by simp [atomProj, seed, embed_proj0_eq_diagonal]
  | .one q => by simp [atomProj, seed, embed_proj1_eq_diagonal]
  | .shift _ _ _ N => by rw [atomProj, atomProj_eq_diagonal N]; rfl
  | .tensor N M => by
    rw [atomProj, atomProj_eq_diagonal N, atomProj_eq_diagonal M, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    change _ = if (seed N x && seed M x) = true then _ else _
    rcases seed N x with _ | _ <;> rcases seed M x with _ | _ <;> simp
  | .gate _ N => by rw [atomProj, atomProj_eq_diagonal N]; rfl
  | .meas _ _ N => by rw [atomProj, atomProj_eq_diagonal N]; rfl

/-- **Lemma 6.1, projector form.** `K_N = K_N P_N`: the factor reads its input only on the basis
    states that agree with the atoms. -/
theorem factor_mul_atomProj : ∀ {N : Nomial n}, WFs N → factor N * atomProj N = factor N
  | .zero q, _ => by
    rw [factor, atomProj, embedGate1_mul, ← projB_false, projB_mul_self]
  | .one q, _ => by
    rw [factor, atomProj, embedGate1_mul, ← projB_true, projB_mul_self]
  | .shift _ _ _ N, h => by
    rw [factor, atomProj, Matrix.mul_assoc, factor_mul_atomProj (N := N) h]
  | .tensor N M, h => by
    have hc : Commute (atomProj N) (factor M) :=
      commute_of_acts (acts_atomProj N) (acts_factor M) h.2.2
    calc factor N * factor M * (atomProj N * atomProj M)
        = factor N * (factor M * atomProj N) * atomProj M := by simp only [Matrix.mul_assoc]
      _ = factor N * atomProj N * (factor M * atomProj M) := by
        rw [← hc.eq]; simp only [Matrix.mul_assoc]
      _ = factor N * factor M := by
        rw [factor_mul_atomProj h.1, factor_mul_atomProj h.2.1]
  | .gate _ N, h => by
    rw [factor, atomProj, Matrix.mul_assoc, factor_mul_atomProj (N := N) h]
  | .meas _ _ N, h => by
    rw [factor, atomProj, Matrix.mul_assoc, factor_mul_atomProj (N := N) h]

/-- **Lemma 6.1, factor form.** A nomial well formed on closed supports denotes `K_N K_Nᴴ`. -/
theorem denote_eq_factor_mul : ∀ {N : Nomial n}, WFs N →
    denote N.toQPred = factor N * (factor N)ᴴ
  | .zero q, _ => by
    simp only [Nomial.toQPred, denote, factor]
    rw [← projB_false, embed_projB_conjTranspose, embed_projB_mul_self]
  | .one q, _ => by
    simp only [Nomial.toQPred, denote, factor]
    rw [← projB_true, embed_projB_conjTranspose, embed_projB_mul_self]
  | .shift i j q N, h => by
    simp only [Nomial.toQPred, denote, factor]
    rw [denote_eq_factor_mul (N := N) h, Matrix.conjTranspose_mul, embedGate1_conjTranspose,
      ket_conjTranspose]
    simp only [Matrix.mul_assoc]
  | .tensor N M, h => by
    simp only [Nomial.toQPred, denote, factor]
    rw [denote_eq_factor_mul h.1, denote_eq_factor_mul h.2.1, Matrix.conjTranspose_mul]
    have hc : Commute (factor N)ᴴ (factor M * (factor M)ᴴ) :=
      commute_of_acts (acts_factor N).conjTranspose
        ((acts_factor M).mul (acts_factor M).conjTranspose) h.2.2
    calc factor N * (factor N)ᴴ * (factor M * (factor M)ᴴ)
        = factor N * ((factor N)ᴴ * (factor M * (factor M)ᴴ)) := by
          simp only [Matrix.mul_assoc]
      _ = factor N * ((factor M * (factor M)ᴴ) * (factor N)ᴴ) := by rw [hc.eq]
      _ = factor N * factor M * ((factor M)ᴴ * (factor N)ᴴ) := by simp only [Matrix.mul_assoc]
  | .gate g N, h => by
    simp only [Nomial.toQPred, denote, factor]
    rw [denote_eq_factor_mul (N := N) h, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  | .meas m q N, h => by
    simp only [Nomial.toQPred, denote, factor]
    rw [denote_eq_factor_mul (N := N) h, Matrix.conjTranspose_mul, embed_projB_conjTranspose]
    simp only [Matrix.mul_assoc]

/-- `K D Kᴴ` for a diagonal `D` is the sum of the rank-one terms of the columns of `K`. -/
theorem mul_diagonal_mul_conjTranspose {m l : Type*} [Fintype l] [DecidableEq l]
    (K : Matrix m l ℂ) (d : l → ℂ) :
    K * Matrix.diagonal d * Kᴴ =
      ∑ x, d x • Matrix.vecMulVec (fun r => K r x) (star fun r => K r x) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply, Pi.star_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- **Lemma 6.1 (a), expansion into rank-one terms.** A nomial well formed on closed supports
    denotes the sum of `|K_N x⟩⟨K_N x|` over the basis states `x` that agree with its atoms. -/
theorem denote_eq_sum_seed {N : Nomial n} (h : WFs N) :
    denote N.toQPred = ∑ x, if seed N x then
      Matrix.vecMulVec (fun r => factor N r x) (star fun r => factor N r x) else 0 := by
  have hP : (atomProj N)ᴴ = atomProj N := by
    rw [atomProj_eq_diagonal, Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    by_cases hs : seed N x = true <;> simp [hs]
  have hPP : atomProj N * atomProj N = atomProj N := by
    rw [atomProj_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases hs : seed N x = true <;> simp [hs]
  have e : denote N.toQPred = factor N * atomProj N * (factor N)ᴴ := by
    rw [denote_eq_factor_mul h]
    conv_lhs => rw [← factor_mul_atomProj h]
    rw [Matrix.conjTranspose_mul, hP, ← Matrix.mul_assoc, Matrix.mul_assoc (factor N), hPP]
  rw [e, atomProj_eq_diagonal, mul_diagonal_mul_conjTranspose]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hs : seed N x = true <;> simp [hs]

/-- Two seeds of a nomial agree on every atom qubit. -/
theorem gbit_eq_of_seed : ∀ (N : Nomial n) {x y : Fin (2 ^ n)}, seed N x = true →
    seed N y = true → ∀ q ∈ qv N.toQPred, gbit n q x.val = gbit n q y.val
  | .zero _, _, _, hx, hy, q, hq => by
    simp_all [seed, Nomial.toQPred, qv]
  | .one _, _, _, hx, hy, q, hq => by
    simp_all [seed, Nomial.toQPred, qv]
  | .shift _ _ _ N, _, _, hx, hy, q, hq => gbit_eq_of_seed N hx hy q hq
  | .tensor N M, _, _, hx, hy, q, hq => by
    simp only [seed, Bool.and_eq_true] at hx hy
    simp only [Nomial.toQPred, qv, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact gbit_eq_of_seed N hx.1 hy.1 q hq
    · exact gbit_eq_of_seed M hx.2 hy.2 q hq
  | .gate _ N, _, _, hx, hy, q, hq => gbit_eq_of_seed N hx hy q hq
  | .meas _ _ N, _, _, hx, hy, q, hq => gbit_eq_of_seed N hx hy q hq

/-- **Lemma 6.1 of the paper.** A nomial well formed on closed supports whose atoms cover every
    qubit denotes a rank-one matrix `|v⟩⟨v|`. -/
theorem denote_rankOne_of_qv_eq_univ {N : Nomial n} (h : WFs N)
    (hq : qv N.toQPred = Finset.univ) :
    ∃ v : Fin (2 ^ n) → ℂ, denote N.toQPred = Matrix.vecMulVec v (star v) := by
  rw [denote_eq_sum_seed h]
  by_cases hx : ∃ x, seed N x = true
  · obtain ⟨x, hx⟩ := hx
    refine ⟨fun r => factor N r x, ?_⟩
    rw [Finset.sum_eq_single x]
    · simp [hx]
    · intro y _ hyx
      have hy : seed N y = false := by
        by_contra hy
        exact hyx (eq_of_gbit fun q =>
          gbit_eq_of_seed N (Bool.eq_true_of_not_eq_false hy) hx q (hq ▸ Finset.mem_univ q))
      simp [hy]
    · simp
  · refine ⟨0, ?_⟩
    push Not at hx
    simp [hx]

/-! ## Gram reduction -/

section Gram

variable {m l : Type*} [Fintype m] [Fintype l]

/-- The range of `JᴴJ` is the range of `Jᴴ`. -/
theorem range_conjTranspose_mul_self (J : Matrix m l ℂ) :
    LinearMap.range (Jᴴ * J).mulVecLin = LinearMap.range Jᴴ.mulVecLin := by
  classical
  have hle : LinearMap.range (Jᴴ * J).mulVecLin ≤ LinearMap.range Jᴴ.mulVecLin := by
    rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 : (Jᴴ * J).rank = J.rank := Matrix.rank_conjTranspose_mul_self J
  have h2 : Jᴴ.rank = J.rank := Matrix.rank_conjTranspose J
  unfold Matrix.rank at h1 h2
  rw [h1, h2]

/-- **Structural reduction.** For columns `J` and real coefficients `D`, `J D Jᴴ` is positive
    semidefinite iff `T = (JᴴJ) D (JᴴJ)` is. -/
theorem posSemidef_iff_gram [DecidableEq l] (J : Matrix m l ℂ) (D : l → ℝ) :
    (J * Matrix.diagonal (fun k => (D k : ℂ)) * Jᴴ).PosSemidef ↔
      (Jᴴ * J * Matrix.diagonal (fun k => (D k : ℂ)) * (Jᴴ * J)).PosSemidef := by
  set Dc : Matrix l l ℂ := Matrix.diagonal fun k => (D k : ℂ) with hDc
  have hDh : Dcᴴ = Dc := by
    rw [hDc, Matrix.diagonal_conjTranspose]
    congr 1
    funext k
    simp
  constructor
  · intro hA
    have e : Jᴴ * J * Dc * (Jᴴ * J) = Jᴴ * (J * Dc * Jᴴ) * J := by
      simp only [Matrix.mul_assoc]
    rw [e]
    exact hA.conjTranspose_mul_mul_same J
  · intro hT
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hT ⊢
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hDh, Matrix.mul_assoc]
    · have hy : Jᴴ *ᵥ x ∈ LinearMap.range (Jᴴ * J).mulVecLin := by
        rw [range_conjTranspose_mul_self]
        exact ⟨x, rfl⟩
      obtain ⟨w, hw⟩ := hy
      rw [Matrix.mulVecLin_apply] at hw
      have e1 : star x ⬝ᵥ (J * Dc * Jᴴ) *ᵥ x = star (Jᴴ *ᵥ x) ⬝ᵥ Dc *ᵥ (Jᴴ *ᵥ x) := by
        simp only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      have e2 : star ((Jᴴ * J) *ᵥ w) ⬝ᵥ Dc *ᵥ ((Jᴴ * J) *ᵥ w) =
          star w ⬝ᵥ (Jᴴ * J * Dc * (Jᴴ * J)) *ᵥ w := by
        simp only [Matrix.star_mulVec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
      rw [e1, ← hw, e2]
      exact hT.2 w

end Gram


/-! ## Rank-one expansions -/

section RankOne

variable {m : Type*}

/-- A sum of real multiples of rank-one terms, `∑ₖ cₖ |vₖ⟩⟨vₖ|`. -/
noncomputable def rankSum (l : List (ℝ × (m → ℂ))) : Matrix m m ℂ :=
  (l.map fun p => (p.1 : ℂ) • Matrix.vecMulVec p.2 (star p.2)).sum

/-- The matrix `J` whose columns are the vectors of a list of rank-one terms. -/
def colMat (l : List (ℝ × (m → ℂ))) : Matrix m (Fin l.length) ℂ :=
  Matrix.of fun r k => (l.get k).2 r

/-- The coefficients `D` of a list of rank-one terms. -/
def coeffs (l : List (ℝ × (m → ℂ))) : Fin l.length → ℝ := fun k => (l.get k).1

/-- A sum of rank-one terms indexed by a list `cs` through `g` is `J D Jᴴ`. -/
theorem rankSum_map_eq {α : Type*} (cs : List α) (g : α → ℝ × (m → ℂ)) :
    rankSum (cs.map g) = (Matrix.of fun r k => (g (cs.get k)).2 r) *
      Matrix.diagonal (fun k => ((g (cs.get k)).1 : ℂ)) *
      (Matrix.of fun r k => (g (cs.get k)).2 r)ᴴ := by
  rw [mul_diagonal_mul_conjTranspose, rankSum, List.map_map]
  exact (Fin.sum_univ_fun_getElem cs _).symm

/-- A sum of rank-one terms is `J D Jᴴ` for its columns `J` and coefficients `D`. -/
theorem rankSum_eq (l : List (ℝ × (m → ℂ))) :
    rankSum l = colMat l * Matrix.diagonal (fun k => (coeffs l k : ℂ)) * (colMat l)ᴴ := by
  have h := rankSum_map_eq l id
  rw [List.map_id] at h
  exact h

end RankOne

/-- Summing a conditional along a list is summing along the filtered list. -/
theorem sum_map_ite_eq_filter {α β : Type*} [AddCommMonoid β] (p : α → Bool) (f : α → β)
    (xs : List α) :
    (xs.map fun x => if p x then f x else 0).sum = ((xs.filter p).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : p x = true <;> simp [hx, ih]

/-- The columns `K_N |x⟩` of a nomial at its seeds. -/
noncomputable def nomialCols (N : Nomial n) : List (Fin (2 ^ n) → ℂ) :=
  ((List.finRange (2 ^ n)).filter (seed N)).map fun x r => factor N r x

/-- The rank-one expansion of an additive normal form: each nomial contributes its columns at
    its seeds, with its coefficient. -/
noncomputable def expand (l : List (ℝ × Nomial n)) : List (ℝ × (Fin (2 ^ n) → ℂ)) :=
  l.flatMap fun p => (nomialCols p.2).map fun v => (p.1, v)

/-- A nomial well formed on closed supports is the sum of the rank-one terms of its columns. -/
theorem denote_eq_sum_cols {N : Nomial n} (h : WFs N) :
    denote N.toQPred = ((nomialCols N).map fun v => Matrix.vecMulVec v (star v)).sum := by
  rw [denote_eq_sum_seed h, Fin.sum_univ_def, nomialCols, List.map_map]
  exact sum_map_ite_eq_filter (seed N) _ _

/-- **Expansion.** An additive normal form of nomials well formed on closed supports denotes
    the sum of the rank-one terms of its expansion. -/
theorem sumDenote_eq_rankSum (l : List (ℝ × Nomial n)) (h : ∀ p ∈ l, WFs p.2) :
    sumDenote l = rankSum (expand l) := by
  induction l with
  | nil => simp [expand, rankSum]
  | cons p l ih =>
    rw [sumDenote_cons, ih fun q hq => h q (List.mem_cons_of_mem _ hq),
      denote_eq_sum_cols (h p List.mem_cons_self)]
    simp [expand, rankSum, List.flatMap_cons, List.smul_sum, Function.comp_def]

/-- **Structural reduction for a formula.** A formula well formed on closed supports is
    positive iff the Gram form `(JᴴJ) D (JᴴJ)` of the expansion of its normal form is positive
    semidefinite. -/
theorem positive_iff_gram {A : QPred n} (hA : QWFs A) :
    Positive A ↔
      ((colMat (expand (QPred.normalize A)))ᴴ * colMat (expand (QPred.normalize A)) *
        Matrix.diagonal (fun k => (coeffs (expand (QPred.normalize A)) k : ℂ)) *
        ((colMat (expand (QPred.normalize A)))ᴴ * colMat (expand (QPred.normalize A)))).PosSemidef
    := by
  have hw : ∀ p ∈ QPred.normalize A, WFs p.2 := fun p hp => (normalize_wfs hA p hp).1
  rw [Positive, ← denote_normalize, sumDenote_eq_rankSum _ hw, rankSum_eq, posSemidef_iff_gram]

/-- **Soundness of the structural reduction.** A positive semidefinite Gram form gives a positive
    formula. -/
theorem positive_of_gram {A : QPred n} (hA : QWFs A)
    (hT : ((colMat (expand (QPred.normalize A)))ᴴ * colMat (expand (QPred.normalize A)) *
        Matrix.diagonal (fun k => (coeffs (expand (QPred.normalize A)) k : ℂ)) *
        ((colMat (expand (QPred.normalize A)))ᴴ *
          colMat (expand (QPred.normalize A)))).PosSemidef) :
    Positive A :=
  (positive_iff_gram hA).2 hT

/-! ## The Gram test over Z8 -/

/-- The matrix–vector product over `Z8` along `List.finRange`, skipping zero entries. -/
def mulVecZ {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) (v : Fin k → Z8) : Fin k → Z8 :=
  fun i => (List.finRange k).foldr (fun j acc => if M i j = 0 then acc else M i j * v j + acc) 0

/-- `mulVecZ` is the matrix–vector product. -/
theorem mulVecZ_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) (v : Fin k → Z8) :
    mulVecZ M v = M *ᵥ v := by
  funext i
  simp only [mulVecZ, Matrix.mulVec, dotProduct, Fin.sum_univ_def]
  generalize List.finRange k = l
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [h, zero_mul, zero_add]; exact ih
    · rw [ih]

/-- Tabulation of a vector: each entry is computed once and stored in a list. -/
def tabV {k : ℕ} (v : Fin k → Z8) : Fin k → Z8 :=
  let l : List Z8 := (List.finRange k).map v
  fun i => l.getD i.val 0

/-- Tabulation does not change the vector. -/
theorem tabV_eq {k : ℕ} (v : Fin k → Z8) : tabV v = v := by
  funext i
  simp [tabV]

/-- The complex vector of a vector over `Z8`. -/
noncomputable def toCv {k : ℕ} (v : Fin k → Z8) : Fin k → ℂ := fun i => Z8.toComplex (v i)

/-- `toCv` of a matrix–vector product. -/
theorem toCv_mulVec {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) (v : Fin k → Z8) :
    toCv (M *ᵥ v) = toC M *ᵥ toCv v := by
  funext i
  simp [toCv, toC, Matrix.mulVec, dotProduct, map_sum]

/-- The basis vector `|x⟩` over `Z8`. -/
def basisZ {k : ℕ} (x : Fin k) : Fin k → Z8 := fun r => if r = x then 1 else 0

/-- The complex vector of `basisZ x` is `|x⟩`. -/
theorem toCv_basisZ {k : ℕ} (x : Fin k) : toCv (basisZ x) = Pi.single x 1 := by
  funext r
  by_cases hr : r = x
  · subst hr; simp [toCv, basisZ, Z8.toComplex_apply, Z8.toComplexFun]
  · simp [toCv, basisZ, hr]

/-- The factor of a nomial applied to a vector over `Z8`, `none` when a gate is `Rz` or `RzQ`. -/
def applyZ8 : Nomial n → (Fin (2 ^ n) → Z8) → Option (Fin (2 ^ n) → Z8)
  | .zero q, v => some (tabV (mulVecZ (embed1Z8 n q proj0Z) v))
  | .one q, v => some (tabV (mulVecZ (embed1Z8 n q proj1Z) v))
  | .shift i j q N, v => (applyZ8 N v).map fun w => tabV (mulVecZ (embed1Z8 n q (ketZ i j)) w)
  | .tensor N M, v => (applyZ8 M v).bind fun w => applyZ8 N w
  | .gate g N, v =>
    (gateZ8 g).bind fun G => (applyZ8 N v).map fun w => tabV (mulVecZ (adjZ8 G) w)
  | .meas m q N, v => (applyZ8 N v).map fun w => tabV (mulVecZ (embed1Z8 n q (projBZ m)) w)

/-- **Soundness of `applyZ8`**: it computes `K_N v`. -/
theorem applyZ8_sound : ∀ (N : Nomial n) (v w : Fin (2 ^ n) → Z8),
    applyZ8 N v = some w → toCv w = factor N *ᵥ toCv v
  | .zero q, v, w, h => by
    simp only [applyZ8, Option.some.injEq] at h
    subst h
    rw [tabV_eq, mulVecZ_eq, toCv_mulVec, toC_embed1Z8, show proj0Z.map Z8.toComplex = proj0 by
      simpa [projBZ, QPred.projB] using projBZ_map false]
    rfl
  | .one q, v, w, h => by
    simp only [applyZ8, Option.some.injEq] at h
    subst h
    rw [tabV_eq, mulVecZ_eq, toCv_mulVec, toC_embed1Z8, show proj1Z.map Z8.toComplex = proj1 by
      simpa [projBZ, QPred.projB] using projBZ_map true]
    rfl
  | .shift i j q N, v, w, h => by
    rcases hN : applyZ8 N v with _ | w' <;>
      simp only [applyZ8, hN, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h
    subst h
    rw [tabV_eq, mulVecZ_eq, toCv_mulVec, toC_embed1Z8, ketZ_map, applyZ8_sound N v w' hN,
      factor, Matrix.mulVec_mulVec]
  | .tensor N M, v, w, h => by
    rcases hM : applyZ8 M v with _ | u <;>
      simp only [applyZ8, hM, Option.bind_none, Option.bind_some, reduceCtorEq] at h
    rw [applyZ8_sound N u w h, applyZ8_sound M v u hM, factor, Matrix.mulVec_mulVec]
  | .gate g N, v, w, h => by
    rcases hG : gateZ8 g with _ | G <;> rcases hN : applyZ8 N v with _ | w' <;>
      simp only [applyZ8, hG, hN, Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [tabV_eq, mulVecZ_eq, toCv_mulVec, toC_adjZ8, gateZ8_sound g G hG,
      applyZ8_sound N v w' hN, factor, Matrix.mulVec_mulVec]
  | .meas m q N, v, w, h => by
    rcases hN : applyZ8 N v with _ | w' <;>
      simp only [applyZ8, hN, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h
    subst h
    rw [tabV_eq, mulVecZ_eq, toCv_mulVec, toC_embed1Z8, projBZ_map, applyZ8_sound N v w' hN,
      factor, Matrix.mulVec_mulVec]

/-- The columns of a nomial at a list of basis states, over `Z8`. -/
def colsZ8 (N : Nomial n) : List (Fin (2 ^ n)) → Option (List (Fin (2 ^ n) → Z8))
  | [] => some []
  | x :: xs => (applyZ8 N (basisZ x)).bind fun v => (colsZ8 N xs).map (v :: ·)

/-- **Soundness of `colsZ8`**: it computes the columns `K_N |x⟩`. -/
theorem colsZ8_sound (N : Nomial n) : ∀ (xs : List (Fin (2 ^ n))) (vs : List (Fin (2 ^ n) → Z8)),
    colsZ8 N xs = some vs → vs.map toCv = xs.map fun x r => factor N r x
  | [], vs, h => by
    simp only [colsZ8, Option.some.injEq] at h
    subst h
    rfl
  | x :: xs, vs, h => by
    rcases hx : applyZ8 N (basisZ x) with _ | v <;> rcases hxs : colsZ8 N xs with _ | ws <;>
      simp only [colsZ8, hx, hxs, Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hv := applyZ8_sound N _ v hx
    rw [toCv_basisZ, Matrix.mulVec_single_one] at hv
    rw [List.map_cons, List.map_cons, colsZ8_sound N xs ws hxs, hv]
    rfl

/-- The rank-one expansion of a list of rational multiples of nomials, over `Z8`. -/
def expandZ8 : List (ℚ × Nomial n) → Option (List (ℚ × (Fin (2 ^ n) → Z8)))
  | [] => some []
  | p :: l => (colsZ8 p.2 ((List.finRange (2 ^ n)).filter (seed p.2))).bind fun vs =>
      (expandZ8 l).map fun rest => vs.map (fun v => (p.1, v)) ++ rest

/-- Rational coefficients read as real coefficients. -/
def realTerms (l : List (ℚ × Nomial n)) : List (ℝ × Nomial n) :=
  l.map fun p => ((p.1 : ℝ), p.2)

/-- **Soundness of `expandZ8`**: it computes the expansion. -/
theorem expandZ8_sound : ∀ (l : List (ℚ × Nomial n)) (cs : List (ℚ × (Fin (2 ^ n) → Z8))),
    expandZ8 l = some cs → cs.map (fun p => ((p.1 : ℝ), toCv p.2)) = expand (realTerms l)
  | [], cs, h => by
    simp only [expandZ8, Option.some.injEq] at h
    subst h
    rfl
  | p :: l, cs, h => by
    rcases hp : colsZ8 p.2 ((List.finRange (2 ^ n)).filter (seed p.2)) with _ | vs <;>
      rcases hl : expandZ8 l with _ | rest <;>
      simp only [expandZ8, hp, hl, Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hv := colsZ8_sound p.2 _ vs hp
    have ih := expandZ8_sound l rest hl
    simp only [realTerms, List.map_cons] at ih ⊢
    simp only [expand, List.flatMap_cons, List.map_append, List.map_map]
    simp only [expand] at ih
    rw [ih]
    congr 1
    simp only [nomialCols, ← hv, List.map_map]
    rfl

/-- The sum `∑_r f r` along `List.finRange`. -/
theorem foldr_add_eq_sum {k : ℕ} (f : Fin k → Z8) :
    (List.finRange k).foldr (fun r acc => f r + acc) 0 = ∑ r, f r := by
  rw [Fin.sum_univ_def]
  generalize List.finRange k = l
  induction l with
  | nil => simp
  | cons r l ih => simp [ih]

/-- The Gram matrix `JᴴJ` of the columns of an expansion over `Z8`. -/
def gramZ8 (cs : List (ℚ × (Fin (2 ^ n) → Z8))) : Matrix (Fin cs.length) (Fin cs.length) Z8 :=
  tab (Matrix.of fun a b =>
    (List.finRange (2 ^ n)).foldr (fun r acc => Z8.conj ((cs.get a).2 r) * (cs.get b).2 r + acc) 0)

/-- The coefficients of an expansion as a diagonal matrix over `Z8`. -/
def coeffZ8 (cs : List (ℚ × (Fin (2 ^ n) → Z8))) : Matrix (Fin cs.length) (Fin cs.length) Z8 :=
  Matrix.diagonal fun k => Z8.ofRat (cs.get k).1

/-- The matrix `T = (JᴴJ) D (JᴴJ)` of the Gram test over `Z8`. -/
def gramT (cs : List (ℚ × (Fin (2 ^ n) → Z8))) : Matrix (Fin cs.length) (Fin cs.length) Z8 :=
  tab (mulZ (tab (mulZ (gramZ8 cs) (coeffZ8 cs))) (gramZ8 cs))

/-- The complex matrix of `gramT cs` is `(JᴴJ) D (JᴴJ)` for the complex columns `J`. -/
theorem toC_gramT (cs : List (ℚ × (Fin (2 ^ n) → Z8))) :
    toC (gramT cs) =
      (Matrix.of fun r k => toCv (cs.get k).2 r)ᴴ * (Matrix.of fun r k => toCv (cs.get k).2 r) *
        Matrix.diagonal (fun k => (((cs.get k).1 : ℝ) : ℂ)) *
        ((Matrix.of fun r k => toCv (cs.get k).2 r)ᴴ *
          (Matrix.of fun r k => toCv (cs.get k).2 r)) := by
  have hG : toC (gramZ8 cs) = (Matrix.of fun r k => toCv (cs.get k).2 r)ᴴ *
      (Matrix.of fun r k => toCv (cs.get k).2 r) := by
    ext a b
    simp only [gramZ8, tab_eq, toC, Matrix.of_apply, foldr_add_eq_sum, map_sum, map_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, toCv, Z8.toComplex_conj]
  have hD : toC (coeffZ8 cs) = Matrix.diagonal (fun k => (((cs.get k).1 : ℝ) : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [toC, coeffZ8, toComplex_ofRat]
    · simp [toC, coeffZ8, hab]
  rw [gramT, tab_eq, mulZ_eq, tab_eq, mulZ_eq, toC_mul, toC_mul, hG, hD]

/-- The Gram test: the expansion exists and `psdCheck` accepts `T`. -/
def gramCheck (l : List (ℚ × Nomial n)) : Bool :=
  match expandZ8 l with
  | some cs => psdCheck cs.length (gramT cs)
  | none => false

/-- **Soundness of the Gram test.** For nomials well formed on closed supports, a passing test
    gives a positive semidefinite `∑ λᵢ ⟦Nᵢ⟧`. -/
theorem posSemidef_of_gramCheck (l : List (ℚ × Nomial n)) (hw : ∀ p ∈ l, WFs p.2)
    (h : gramCheck l = true) : (sumDenote (realTerms l)).PosSemidef := by
  unfold gramCheck at h
  rcases hE : expandZ8 l with _ | cs
  · simp [hE] at h
  · rw [hE] at h
    have hT : (toC (gramT cs)).PosSemidef := (psdCheck_sound _ _ h).2
    have hw' : ∀ p ∈ realTerms l, WFs p.2 := by
      intro p hp
      simp only [realTerms, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hw q hq
    rw [sumDenote_eq_rankSum _ hw', ← expandZ8_sound l cs hE, rankSum_map_eq,
      posSemidef_iff_gram]
    rw [toC_gramT] at hT
    exact hT

/-! ## Three qubits: a GHZ projector -/

/-- `P₀₀₀ = 0₀ ⊗ 0₁ ⊗ 0₂`. -/
def p000 : Nomial 3 := .tensor (.zero 0) (.tensor (.zero 1) (.zero 2))

/-- `P₁₁₁ = 1₀ ⊗ 1₁ ⊗ 1₂`. -/
def p111 : Nomial 3 := .tensor (.one 0) (.tensor (.one 1) (.one 2))

/-- `|GHZ⟩⟨GHZ|` for `|GHZ⟩ = (|000⟩ + |111⟩)/√2`: `CNOT[1,2] CNOT[0,1] H[0] P₀₀₀`. -/
def ghz : Nomial 3 := .gate (.CNOT 1 2) (.gate (.CNOT 0 1) (.gate (.H 0) p000))

/-- The normal form `P₀₀₀ + P₁₁₁ - |GHZ⟩⟨GHZ|`. -/
def ghzTerms : List (ℚ × Nomial 3) := [(1, p000), (1, p111), (-1, ghz)]

/-- The expansion of `ghzTerms` has three columns: the Gram test runs on `3 × 3` matrices, not
    on the `8 × 8` matrix of the formula. -/
theorem ghzTerms_expand_length : (expandZ8 ghzTerms).map List.length = some 3 := by
  decide +kernel

/-- The Gram test accepts `ghzTerms`. -/
theorem ghzTerms_gramCheck : gramCheck ghzTerms = true := by
  decide +kernel

/-- `P₀₀₀ + P₁₁₁ - |GHZ⟩⟨GHZ| ⪰ 0`, by the `3 × 3` Gram test. -/
theorem ghz_positive :
    Positive (.add (.add p000.toQPred p111.toQPred) (.smul (-1) ghz.toQPred)) := by
  have h := posSemidef_of_gramCheck ghzTerms (by decide) ghzTerms_gramCheck
  unfold Positive
  convert h using 1
  simp [sumDenote, realTerms, ghzTerms, denote, add_assoc]

end CatCrypt.Quantum.QPredGram
