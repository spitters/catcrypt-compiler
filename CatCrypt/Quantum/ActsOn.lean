/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QRegister

/-!
# Matrices that act only on a set of qubits

A matrix `M` on `n` qubits acts only on the qubits `S` when it commutes with every
single-qubit operator on every qubit outside `S`. The predicate is closed under the ring
operations and the conjugate transpose, and two matrices acting on disjoint sets of qubits
commute. More generally, a matrix acting only on `S` commutes with every matrix that commutes
with the single-qubit operators on the qubits of `S`.

The proof of commutation peels one qubit at a time. For a qubit `a` and the matrix units
`e i j` of `Fin 2`, every matrix is `∑ i j, Mᵢⱼ * (e i j)_a` with coefficients
`Mᵢⱼ = ∑ c, (e c i)_a * M * (e j c)_a` that commute with the operators on `a` and with
every operator on another qubit that `M` commutes with. After all qubits are peeled, both
matrices commute with every single-qubit operator, hence are diagonal.

## Main definitions

* `ActsOn S M` — `M` commutes with every single-qubit operator on every qubit outside `S`.

## Main results

* `actsOn_one`, `ActsOn.mul`, `ActsOn.add`, `ActsOn.sub`, `ActsOn.smul`,
  `ActsOn.conjTranspose`, `ActsOn.mono` — closure and monotonicity.
* `actsOn_embedGate1`, `actsOn_embedGate2`, `actsOn_gateEmbedding`, `actsOn_listMatrix` —
  embedded gates and gate lists act on the qubits they do not avoid.
* `actsOn_of_phaseOn` — a diagonal phase on `S` acts only on `S`.
* `actsOn_lift`, `actsOn_listMatrix_place` — a matrix placed on a register acts only on the
  qubits of the register.
* `commute_of_forall_commOn_or` — two matrices commute when, at every qubit, one of them
  commutes with the single-qubit operators.
* `ActsOn.commute` — matrices acting on disjoint sets of qubits commute.
* `ActsOn.frame`, `ActsOn.conj_eq` — the frame rule for conjugation: a matrix on qubits
  disjoint from those of `U` moves out of `Uᴴ * (F * Q) * U`, and `Uᴴ * F * U = F` for an
  isometry `U`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix Kronecker
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.Optimization.DisjointCommute
open CatCrypt.Quantum.Optimization.MixedCommute
open CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.AndAncilla
open CatCrypt.Quantum.QRegister
open CatCrypt.Quantum.QFT (listMatrix)

noncomputable section

namespace CatCrypt.Quantum.QubitSupport

variable {n w : ℕ}

/-! ## The predicate and its closure properties -/

/-- `M` acts only on the qubits `S`: it commutes with every single-qubit operator on every
    qubit outside `S`. -/
def ActsOn (S : List (Fin n)) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Prop :=
  ∀ q, q ∉ S → CommOn q M

/-- The identity acts on no qubit. -/
theorem actsOn_one (S : List (Fin n)) : ActsOn S (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
  fun q _ => commOn_one q

/-- A matrix acting only on `S` acts only on every superset of `S`. -/
theorem ActsOn.mono {S T : List (Fin n)} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : ActsOn S M) (hST : S ⊆ T) : ActsOn T M :=
  fun q hq => hM q fun h => hq (hST h)

/-- The product of two matrices acting only on `S` acts only on `S`. -/
theorem ActsOn.mul {S : List (Fin n)} {M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : ActsOn S M) (hN : ActsOn S N) : ActsOn S (M * N) :=
  fun q hq => (hM q hq).mul (hN q hq)

/-- The sum of two matrices acting only on `S` acts only on `S`. -/
theorem ActsOn.add {S : List (Fin n)} {M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : ActsOn S M) (hN : ActsOn S N) : ActsOn S (M + N) :=
  fun q hq => CommOn.add (hM q hq) (hN q hq)

/-- The difference of two matrices acting only on `S` acts only on `S`. -/
theorem ActsOn.sub {S : List (Fin n)} {M N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : ActsOn S M) (hN : ActsOn S N) : ActsOn S (M - N) :=
  fun q hq G => by rw [mul_sub, sub_mul, hM q hq G, hN q hq G]

/-- A scalar multiple of a matrix acting only on `S` acts only on `S`. -/
theorem ActsOn.smul {S : List (Fin n)} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : ActsOn S M) (c : ℂ) : ActsOn S (c • M) :=
  fun q hq G => by rw [Matrix.mul_smul, Matrix.smul_mul, hM q hq G]

/-- The conjugate transpose of a matrix acting only on `S` acts only on `S`. -/
theorem ActsOn.conjTranspose {S : List (Fin n)} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : ActsOn S M) : ActsOn S Mᴴ := fun q hq G => by
  simpa only [Matrix.conjTranspose_mul, embedGate1_conjTranspose,
    Matrix.conjTranspose_conjTranspose] using (congrArg Matrix.conjTranspose (hM q hq Gᴴ)).symm

/-! ## Gates, phases and registers -/

/-- A single-qubit operator on a qubit of `S` acts only on `S`. -/
theorem actsOn_embedGate1 {S : List (Fin n)} {t : Fin n} (ht : t ∈ S)
    (G : Matrix (Fin 2) (Fin 2) ℂ) : ActsOn S (embedGate1 n t G) :=
  fun q hq => commOn_embedGate1 (fun e : t = q => hq (e ▸ ht)) G

/-- A two-qubit operator on qubits of `S` acts only on `S`. -/
theorem actsOn_embedGate2 {S : List (Fin n)} {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (G : Matrix (Fin 4) (Fin 4) ℂ) : ActsOn S (embedGate2 n i j G hij) :=
  fun q hq =>
    commOn_embedGate2 (fun e : i = q => hq (e ▸ hi)) (fun e : j = q => hq (e ▸ hj)) hij G

/-- A gate that avoids every qubit outside `S` acts only on `S`. -/
theorem actsOn_gateEmbedding {S : List (Fin n)} {g : Gate n}
    (h : ∀ q, q ∉ S → Avoids q g) : ActsOn S (gateEmbedding g) :=
  fun q hq => commOn_gateEmbedding (h q hq)

/-- A gate list that avoids every qubit outside `S` acts only on `S`. -/
theorem actsOn_listMatrix {S : List (Fin n)} {L : List (Gate n)}
    (h : ∀ q, q ∉ S → ∀ g ∈ L, Avoids q g) : ActsOn S (listMatrix L) :=
  fun q hq => commOn_listMatrix (h q hq)

/-- A diagonal phase on `S` acts only on `S`. -/
theorem actsOn_of_phaseOn {S : List (Fin n)} {D : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hD : PhaseOn S D) : ActsOn S D := fun q hq G =>
  (hD.commute_of_keepsBits
    (keepsBits_embedGate1 (fun q' hq' (e : q = q') => hq (e ▸ hq')) G)).eq.symm

open Classical in
/-- A single-qubit operator on a qubit outside a register is the identity on the register,
    tensored with an operator on the qubits outside it. -/
private theorem embedGate1_eq_kronecker (r : Reg n w) {q : Fin n} (hq : q ∉ Set.range r.q)
    (G : Matrix (Fin 2) (Fin 2) ℂ) :
    embedGate1 n q G = ((1 : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) ⊗ₖ
      (Matrix.of fun f f' : r.Rest → Fin 2 =>
        if ∀ c : r.Rest, c ≠ ⟨q, hq⟩ → f c = f' c then G (f ⟨q, hq⟩) (f' ⟨q, hq⟩)
        else 0)).submatrix r.split r.split := by
  ext x y
  have key : Match n q x.val y.val ↔ (r.val x = r.val y ∧
      ∀ c : r.Rest, c ≠ ⟨q, hq⟩ → gbit n c.1 x.val = gbit n c.1 y.val) := by
    rw [match_iff_gbit, r.val_eq_iff]
    simp only [r.gbit_regVal]
    constructor
    · intro h
      exact ⟨fun i => h _ fun e => hq ⟨i, e⟩, fun c hc => h c.1 fun e => hc (Subtype.ext e)⟩
    · rintro ⟨h1, h2⟩ k hk
      by_cases hr : k ∈ Set.range r.q
      · obtain ⟨i, rfl⟩ := hr
        exact h1 i
      · exact h2 ⟨k, hr⟩ fun e => hk (congrArg Subtype.val e)
  rw [embedGate1_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, r.split_fst,
    r.split_fst, r.split_snd, r.split_snd, Matrix.one_apply, Matrix.of_apply]
  by_cases hm : Match n q x.val y.val
  · obtain ⟨h1, h2⟩ := key.mp hm
    rw [ite_eq_left hm, ite_eq_left h1, ite_eq_left h2, one_mul]
  · rw [ite_eq_right hm]
    by_cases h1 : r.val x = r.val y
    · rw [ite_eq_right fun h2 => hm (key.mpr ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- A matrix placed on a register acts only on the qubits of the register. -/
theorem actsOn_lift (r : Reg n w) (M : Matrix (Fin (2 ^ w)) (Fin (2 ^ w)) ℂ) :
    ActsOn (List.ofFn r.q) (r.lift M) := by
  intro q hq G
  have hq' : q ∉ Set.range r.q := fun ⟨i, e⟩ => hq (List.mem_ofFn.mpr ⟨i, e⟩)
  rw [embedGate1_eq_kronecker r hq' G, Reg.lift, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [one_mul, mul_one]

/-- A gate list placed on a register acts only on the qubits of the register. -/
theorem actsOn_listMatrix_place (r : Reg n w) (l : List (Gate w)) :
    ActsOn (List.ofFn r.q) (listMatrix (r.place l)) := by
  rw [r.listMatrix_place]
  exact actsOn_lift r _

/-! ## Peeling one qubit -/

/-- The embedding of single-qubit operators is additive. -/
private theorem embedGate1_add (a : Fin n) (G H : Matrix (Fin 2) (Fin 2) ℂ) :
    embedGate1 n a (G + H) = embedGate1 n a G + embedGate1 n a H := by
  ext x y
  rw [Matrix.add_apply, embedGate1_apply, embedGate1_apply, embedGate1_apply]
  split_ifs <;> simp

/-- The coefficient of the matrix unit `e i j` on qubit `a` in `M`:
    `∑ c, (e c i)_a * M * (e j c)_a`. -/
private def peel (a : Fin n) (i j : Fin 2) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  ∑ c : Fin 2,
    embedGate1 n a (Matrix.single c i 1) * M * embedGate1 n a (Matrix.single j c 1)

/-- The coefficients of `M` on qubit `a` commute with the operators on `a`. -/
private theorem commOn_peel (a : Fin n) (i j : Fin 2) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    CommOn a (peel a i j M) := by
  intro G
  have e1 : ∀ A B K : Matrix (Fin 2) (Fin 2) ℂ, embedGate1 n a K *
      (embedGate1 n a A * M * embedGate1 n a B)
        = embedGate1 n a (K * A) * M * embedGate1 n a B := fun A B K => by
    rw [← mul_assoc, ← mul_assoc, embedGate1_mul]
  have e2 : ∀ A B K : Matrix (Fin 2) (Fin 2) ℂ, embedGate1 n a A * M * embedGate1 n a B *
      embedGate1 n a K = embedGate1 n a A * M * embedGate1 n a (B * K) := fun A B K => by
    rw [mul_assoc, embedGate1_mul]
  refine Matrix.induction_on' G ?_ ?_ ?_
  · rw [embedGate1_map_zero, zero_mul, mul_zero]
  · intro G H hG hH
    rw [embedGate1_add, add_mul, mul_add, hG, hH]
  · intro k l x
    have hx : embedGate1 n a (Matrix.single k l x)
        = x • embedGate1 n a (Matrix.single k l 1) := by
      rw [← embedGate1_smul, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hx, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    simp only [peel, Fin.sum_univ_two, mul_add, add_mul, e1, e2]
    fin_cases k <;> fin_cases l <;>
      simp [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, embedGate1_map_zero]

/-- The coefficients of `M` on qubit `a` commute with the operators on every other qubit
    that `M` commutes with. -/
private theorem commOn_peel_of_ne {a q : Fin n} (h : a ≠ q)
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hM : CommOn q M) (i j : Fin 2) :
    CommOn q (peel a i j M) := by
  simp only [peel, Fin.sum_univ_two]
  exact CommOn.add (((commOn_embedGate1 h _).mul hM).mul (commOn_embedGate1 h _))
    (((commOn_embedGate1 h _).mul hM).mul (commOn_embedGate1 h _))

/-- A matrix is the sum of its coefficients on qubit `a` times the matrix units on `a`. -/
private theorem peel_sum (a : Fin n) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    ∑ i : Fin 2, ∑ j : Fin 2, peel a i j M * embedGate1 n a (Matrix.single i j 1) = M := by
  have h1 : embedGate1 n a (Matrix.single 0 0 1) + embedGate1 n a (Matrix.single 1 1 1)
      = 1 := by
    rw [← embedGate1_add, ← embedGate1_one n a]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have e2 : ∀ A B K : Matrix (Fin 2) (Fin 2) ℂ, embedGate1 n a A * M * embedGate1 n a B *
      embedGate1 n a K = embedGate1 n a A * M * embedGate1 n a (B * K) := fun A B K => by
    rw [mul_assoc, embedGate1_mul]
  have h2 : M = (embedGate1 n a (Matrix.single 0 0 1) + embedGate1 n a (Matrix.single 1 1 1))
      * M * (embedGate1 n a (Matrix.single 0 0 1) + embedGate1 n a (Matrix.single 1 1 1)) := by
    rw [h1, one_mul, mul_one]
  conv_rhs => rw [h2]
  simp only [peel, Fin.sum_univ_two, add_mul, mul_add, e2]
  simp [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, embedGate1_map_zero]
  abel

/-! ## Commutation -/

/-- A matrix commuting with the operators on `q` has no entry between indices that differ
    at `q`. -/
private theorem gbit_eq_of_commOn {q : Fin n} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : CommOn q M) {x y : Fin (2 ^ n)} (hxy : M x y ≠ 0) :
    gbit n q x.val = gbit n q y.val := by
  have h' := congrFun (congrFun (h proj0) x) y
  rw [embedGate1_eq_diagonal q isDiagonal_proj0, Matrix.diagonal_mul,
    Matrix.mul_diagonal] at h'
  have key : ∀ i j : Fin 2, proj0 i i * M x y = M x y * proj0 j j → i = j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [proj0, hxy, Ne.symm hxy] at hij ⊢
  exact key _ _ h'

/-- A matrix commuting with every single-qubit operator is diagonal. -/
private theorem eq_diagonal_of_forall_commOn {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ q, CommOn q M) : M = Matrix.diagonal fun x => M x x := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    by_contra hne
    exact hxy (eq_of_gbit fun q => gbit_eq_of_commOn (h q) hne)

/-- Two matrices commuting with every single-qubit operator commute. -/
private theorem commute_of_forall_commOn {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : ∀ q, CommOn q A) (hB : ∀ q, CommOn q B) : Commute A B := by
  change A * B = B * A
  rw [eq_diagonal_of_forall_commOn hA, eq_diagonal_of_forall_commOn hB,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  ring

/-- Commutation by peeling the qubits of `L`: outside `L` both matrices commute with the
    single-qubit operators, and at every qubit one of them does. -/
private theorem commute_of_peel : ∀ (L : List (Fin n))
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
    (∀ q, q ∉ L → CommOn q A ∧ CommOn q B) → (∀ q, CommOn q A ∨ CommOn q B) → Commute A B
  | [], _, _, h, _ =>
    commute_of_forall_commOn (fun q => (h q List.not_mem_nil).1) fun q => (h q List.not_mem_nil).2
  | a :: L, A, B, h, hor => by
    have hout : ∀ q, q ≠ a → q ∉ L → CommOn q A ∧ CommOn q B := fun q hqa hq =>
      h q fun hmem => (List.mem_cons.mp hmem).elim hqa hq
    rcases hor a with ha | ha
    · have hB := peel_sum a B
      rw [← hB]
      refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
      refine Commute.mul_right ?_ (CommOn.commute ha _)
      refine commute_of_peel L A (peel a i j B) (fun q hq => ?_) fun q => ?_
      · by_cases hqa : q = a
        · subst hqa
          exact ⟨ha, commOn_peel q i j B⟩
        · exact ⟨(hout q hqa hq).1, commOn_peel_of_ne (Ne.symm hqa) (hout q hqa hq).2 i j⟩
      · by_cases hqa : q = a
        · subst hqa
          exact Or.inl ha
        · exact (hor q).imp id fun hq => commOn_peel_of_ne (Ne.symm hqa) hq i j
    · have hA := peel_sum a A
      rw [← hA]
      refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
      refine Commute.mul_left ?_ (CommOn.commute ha _).symm
      refine commute_of_peel L (peel a i j A) B (fun q hq => ?_) fun q => ?_
      · by_cases hqa : q = a
        · subst hqa
          exact ⟨commOn_peel q i j A, ha⟩
        · exact ⟨commOn_peel_of_ne (Ne.symm hqa) (hout q hqa hq).1 i j, (hout q hqa hq).2⟩
      · by_cases hqa : q = a
        · subst hqa
          exact Or.inr ha
        · exact (hor q).imp (fun hq => commOn_peel_of_ne (Ne.symm hqa) hq i j) id

/-- **Qubitwise commutation.** Two matrices commute when, at every qubit, one of them
    commutes with the single-qubit operators on that qubit. -/
theorem commute_of_forall_commOn_or {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (h : ∀ q, CommOn q A ∨ CommOn q B) : Commute A B :=
  commute_of_peel (List.finRange n) A B (fun q hq => absurd (List.mem_finRange q) hq) h

/-- A matrix acting only on `S` commutes with every matrix that commutes with the
    single-qubit operators on the qubits of `S`. -/
theorem ActsOn.commute_of_forall_commOn {S : List (Fin n)}
    {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : ActsOn S A)
    (hB : ∀ q ∈ S, CommOn q B) : Commute A B := by
  refine commute_of_forall_commOn_or fun q => ?_
  by_cases hq : q ∈ S
  · exact Or.inr (hB q hq)
  · exact Or.inl (hA q hq)

/-- **Matrices acting on disjoint sets of qubits commute.** -/
theorem ActsOn.commute {S T : List (Fin n)} {A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hA : ActsOn S A) (hB : ActsOn T B) (hST : ∀ q ∈ S, q ∉ T) : Commute A B :=
  hA.commute_of_forall_commOn fun q hq => hB q (hST q hq)

/-! ## The frame rule for conjugation -/

/-- **Frame rule.** A matrix `F` acting on qubits disjoint from those of `U` moves out of
    the conjugation of a product by `U`. -/
theorem ActsOn.frame {S T : List (Fin n)} {F U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hF : ActsOn T F) (hU : ActsOn S U) (hTS : ∀ q ∈ T, q ∉ S)
    (Q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Uᴴ * (F * Q) * U = F * (Uᴴ * Q * U) := by
  have hc : F * Uᴴ = Uᴴ * F := (hF.commute hU.conjTranspose hTS).eq
  simp only [mul_assoc]
  rw [← mul_assoc, ← hc, mul_assoc]

/-- **Frame rule for an isometry.** Conjugation by an isometry `U` fixes every matrix acting
    on qubits disjoint from those of `U`. -/
theorem ActsOn.conj_eq {S T : List (Fin n)} {F U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hF : ActsOn T F) (hU : ActsOn S U) (hTS : ∀ q ∈ T, q ∉ S) (hUU : Uᴴ * U = 1) :
    Uᴴ * F * U = F := by
  rw [← (hF.commute hU.conjTranspose hTS).eq, mul_assoc, hUU, mul_one]

end CatCrypt.Quantum.QubitSupport
