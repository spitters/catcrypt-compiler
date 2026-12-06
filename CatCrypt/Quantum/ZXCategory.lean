/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXHeavy
public import CatCryptCore.ForMathlib.CategoryTheory.Monoidal.Traced
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The symmetric monoidal category of ZX diagrams

Two categories with the wire counts `ℕ` as objects.

* `QubitMat`: a morphism `m ⟶ n` is a complex `2 ^ n × 2 ^ m` matrix, composition is matrix
  multiplication, the tensor product is `tensorMatrix` (the Kronecker product on power-of-two
  dimensions) with unit `0`, and the associator, unitors and braiding are permutation matrices.
  It is a symmetric monoidal category.
* `ZXCat`: a morphism `m ⟶ n` is a ZX diagram `ZXDiagram m n` modulo `strictEquiv`, the
  denotational equivalence `denote d₁ = denote d₂`. The category is the image of `denote`;
  its hom-sets carry no syntactic rewrite relation. Composition is `compose`, the tensor product
  is `tensor` with unit `0`, the braiding is built from the `swap` generator, and every object
  is self-dual by the `cap` and `cup` generators.

`denoteFunctor : ZXCat ⥤ QubitMat` is the identity on objects and `denote` on morphisms. It is
faithful, strict monoidal (its tensorator and unit morphism are identities) and braided. The
monoidal, symmetric and rigid structures of `ZXCat` are induced along it, and `ZXCat` is traced
by the partial trace of its duals.

## Main definitions

* `QubitMat`, `ZXCat`, `denoteFunctor`
* `ZXCat.selfDual`: the exact pairing `n ⊣ n` built from `cap` and `cup`

## Main results

* `denoteFunctor_map_tensorHom`: `denote` sends the tensor of diagrams to `tensorMatrix`.
* `denoteFunctor_map_braiding`: `denote` sends the braiding of `ZXCat` to that of `QubitMat`.
* `ZXCat.capCupPairing`: `cap` and `cup` form an exact pairing `1 ⊣ 1` (the snake equations
  `snake_equation_denote` and `mirror_snake_equation_denote`).
* `denoteFunctor_μ`, `denoteFunctor_ε`: the tensorator and unit morphism of `denoteFunctor`
  are identities.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.ZXCalculus

open CategoryTheory MonoidalCategory Matrix ZXDiagram

/-! ## Matrix lemmas -/

/-- The permutation matrix of a bijection of qubit basis indices. -/
def permMat {m n : ℕ} (e : Fin (2 ^ m) ≃ Fin (2 ^ n)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ :=
  (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix (Equiv.refl _) e

theorem permMat_apply {m n : ℕ} (e : Fin (2 ^ m) ≃ Fin (2 ^ n)) (i : Fin (2 ^ n))
    (j : Fin (2 ^ m)) : permMat e i j = if i = e j then 1 else 0 := by
  simp [permMat, Matrix.one_apply]

theorem permMat_mul {m n k : ℕ} (e : Fin (2 ^ m) ≃ Fin (2 ^ n))
    (M : Matrix (Fin (2 ^ m)) (Fin (2 ^ k)) ℂ) :
    permMat e * M = M.submatrix e.symm id := by
  rw [permMat, one_submatrix_mul]
  rfl

theorem mul_permMat {m n k : ℕ} (e : Fin (2 ^ m) ≃ Fin (2 ^ n))
    (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ) :
    M * permMat e = M.submatrix id e := by
  rw [permMat, mul_submatrix_one]
  rfl

theorem permMat_mul_permMat {k m n : ℕ} (e : Fin (2 ^ k) ≃ Fin (2 ^ m))
    (e' : Fin (2 ^ m) ≃ Fin (2 ^ n)) :
    permMat e' * permMat e = permMat (e.trans e') := by
  rw [permMat_mul]
  ext i j
  simp only [permMat, submatrix_apply, Matrix.one_apply, id_eq]
  simp only [Equiv.refl_apply, Equiv.trans_apply]
  grind

@[simp]
theorem permMat_refl (n : ℕ) : permMat (Equiv.refl (Fin (2 ^ n))) = 1 := by
  simp [permMat]

theorem tensorMatrix_apply_fp {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) ℂ)
    (i : Fin (2 ^ (n₁ + n₂))) (j : Fin (2 ^ (m₁ + m₂))) :
    tensorMatrix A B i j =
      A (finPow2Equiv n₁ n₂ i).1 (finPow2Equiv m₁ m₂ j).1 *
        B (finPow2Equiv n₁ n₂ i).2 (finPow2Equiv m₁ m₂ j).2 := by
  rw [tensorMatrix_apply]
  rfl

@[simp]
theorem finPow2Equiv_symm_val (m n : ℕ) (x : Fin (2 ^ m)) (y : Fin (2 ^ n)) :
    ((finPow2Equiv m n).symm (x, y)).val = x.val * 2 ^ n + y.val :=
  rfl

theorem tensorMatrix_permMat {m₁ n₁ m₂ n₂ : ℕ} (e : Fin (2 ^ m₁) ≃ Fin (2 ^ n₁))
    (e' : Fin (2 ^ m₂) ≃ Fin (2 ^ n₂)) :
    tensorMatrix (permMat e) (permMat e') =
      permMat ((finPow2Equiv m₁ m₂).trans
        ((e.prodCongr e').trans (finPow2Equiv n₁ n₂).symm)) := by
  ext i j
  rw [tensorMatrix_apply_fp]
  simp only [permMat_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.eq_symm_apply,
    Prod.ext_iff, Prod.map_fst, Prod.map_snd, ite_zero_mul_ite_zero, one_mul]

/-- Reassociation of `tensorMatrix` along the cast `2 ^ ((a + b) + c) = 2 ^ (a + (b + c))`. -/
theorem tensorMatrix_assoc_apply {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (A : Matrix (Fin (2 ^ n₁)) (Fin (2 ^ m₁)) ℂ)
    (B : Matrix (Fin (2 ^ n₂)) (Fin (2 ^ m₂)) ℂ)
    (C : Matrix (Fin (2 ^ n₃)) (Fin (2 ^ m₃)) ℂ)
    (i : Fin (2 ^ (n₁ + n₂ + n₃))) (j : Fin (2 ^ (m₁ + m₂ + m₃))) :
    tensorMatrix (tensorMatrix A B) C i j =
      tensorMatrix A (tensorMatrix B C)
        (Fin.cast (congrArg (2 ^ ·) (Nat.add_assoc n₁ n₂ n₃)) i)
        (Fin.cast (congrArg (2 ^ ·) (Nat.add_assoc m₁ m₂ m₃)) j) := by
  have h₁ : ∀ x b c : ℕ, x / 2 ^ c / 2 ^ b = x / 2 ^ (b + c) := fun x b c => by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm c]
  have h₂ : ∀ x b c : ℕ, x % 2 ^ (b + c) / 2 ^ c = x / 2 ^ c % 2 ^ b := fun x b c => by
    rw [Nat.add_comm b, pow_add, Nat.mod_mul_right_div_self]
  have h₃ : ∀ x b c : ℕ, x % 2 ^ (b + c) % 2 ^ c = x % 2 ^ c := fun x b c => by
    rw [Nat.add_comm b, pow_add, Nat.mod_mul_right_mod]
  simp only [tensorMatrix_apply, Fin.val_cast, h₁, h₂, h₃]
  rw [mul_assoc]

/-- The basis permutation exchanging the first `a` and the last `b` qubits. -/
def swapEquiv (a b : ℕ) : Fin (2 ^ (a + b)) ≃ Fin (2 ^ (b + a)) :=
  (finPow2Equiv a b).trans ((Equiv.prodComm _ _).trans (finPow2Equiv b a).symm)

@[simp]
theorem swapEquiv_symm_apply_pair (a b : ℕ) (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) :
    swapEquiv a b ((finPow2Equiv a b).symm (x, y)) = (finPow2Equiv b a).symm (y, x) := by
  simp [swapEquiv]

@[simp]
theorem swapEquiv_trans_swapEquiv (a b : ℕ) :
    (swapEquiv a b).trans (swapEquiv b a) = Equiv.refl _ :=
  Equiv.ext fun x => by simp [swapEquiv]

/-- Reassociation of a three-block basis index along `2 ^ ((a + b) + c) = 2 ^ (a + (b + c))`. -/
@[simp]
theorem finCongr_finPow2Equiv_assoc (a b c : ℕ) (h : 2 ^ (a + b + c) = 2 ^ (a + (b + c)))
    (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) (z : Fin (2 ^ c)) :
    finCongr h ((finPow2Equiv (a + b) c).symm ((finPow2Equiv a b).symm (x, y), z)) =
      (finPow2Equiv a (b + c)).symm (x, (finPow2Equiv b c).symm (y, z)) := by
  ext
  simp only [finCongr_apply, Fin.val_cast, finPow2Equiv_symm_val, pow_add]
  ring

/-- Reassociation of a three-block basis index along `2 ^ (a + (b + c)) = 2 ^ ((a + b) + c)`. -/
@[simp]
theorem finCongr_finPow2Equiv_assoc_symm (a b c : ℕ) (h : 2 ^ (a + (b + c)) = 2 ^ (a + b + c))
    (x : Fin (2 ^ a)) (y : Fin (2 ^ b)) (z : Fin (2 ^ c)) :
    finCongr h ((finPow2Equiv a (b + c)).symm (x, (finPow2Equiv b c).symm (y, z))) =
      (finPow2Equiv (a + b) c).symm ((finPow2Equiv a b).symm (x, y), z) := by
  ext
  simp only [finCongr_apply, Fin.val_cast, finPow2Equiv_symm_val, pow_add]
  ring

/-! ## The category of qubit matrices -/

/-- The category of qubit matrices: objects are wire counts, a morphism `m ⟶ n` is a
complex `2 ^ n × 2 ^ m` matrix, composition is matrix multiplication. -/
structure QubitMat where
  /-- The number of qubit wires. -/
  n : ℕ

namespace QubitMat

instance : Category QubitMat where
  Hom a b := Matrix (Fin (2 ^ b.n)) (Fin (2 ^ a.n)) ℂ
  id a := (1 : Matrix (Fin (2 ^ a.n)) (Fin (2 ^ a.n)) ℂ)
  comp f g := g * f
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm

/-- Unfolding lemma of composition in `QubitMat`. -/
theorem comp_def {a b c : QubitMat} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = (show Matrix (Fin (2 ^ c.n)) (Fin (2 ^ b.n)) ℂ from g) *
      (show Matrix (Fin (2 ^ b.n)) (Fin (2 ^ a.n)) ℂ from f) :=
  rfl

/-- Unfolding lemma of identities in `QubitMat`. -/
theorem id_def (a : QubitMat) : 𝟙 a = (1 : Matrix (Fin (2 ^ a.n)) (Fin (2 ^ a.n)) ℂ) :=
  rfl

theorem eqToHom_eq_permMat {a b : QubitMat} (h : a = b) :
    eqToHom h = permMat (finCongr (congrArg (fun x : QubitMat => 2 ^ x.n) h)) := by
  subst h
  simp [id_def]

instance : MonoidalCategoryStruct QubitMat where
  tensorObj a b := ⟨a.n + b.n⟩
  whiskerLeft a _ _ f := tensorMatrix (1 : Matrix (Fin (2 ^ a.n)) (Fin (2 ^ a.n)) ℂ) f
  whiskerRight f b := tensorMatrix f (1 : Matrix (Fin (2 ^ b.n)) (Fin (2 ^ b.n)) ℂ)
  tensorHom f g := tensorMatrix f g
  tensorUnit := ⟨0⟩
  associator a b c := eqToIso (congrArg QubitMat.mk (Nat.add_assoc a.n b.n c.n))
  leftUnitor a := eqToIso (congrArg QubitMat.mk (Nat.zero_add a.n))
  rightUnitor a := eqToIso (congrArg QubitMat.mk (Nat.add_zero a.n))

@[simp]
theorem tensorObj_n (a b : QubitMat) : (a ⊗ b).n = a.n + b.n :=
  rfl

@[simp]
theorem tensorUnit_n : (𝟙_ QubitMat).n = 0 :=
  rfl

/-- Unfolding lemma of the tensor product of objects of `QubitMat`. -/
theorem tensorObj_eq (a b : QubitMat) : a ⊗ b = ⟨a.n + b.n⟩ :=
  rfl

/-- Unfolding lemma of the tensor unit of `QubitMat`. -/
theorem tensorUnit_eq : 𝟙_ QubitMat = ⟨0⟩ :=
  rfl

/-- Unfolding lemma of the tensor product of morphisms in `QubitMat`. -/
theorem tensorHom_def' {a b c d : QubitMat} (f : a ⟶ b) (g : c ⟶ d) :
    f ⊗ₘ g = tensorMatrix (m₁ := a.n) (n₁ := b.n) (m₂ := c.n) (n₂ := d.n) f g :=
  rfl

/-- Unfolding lemma of left whiskering in `QubitMat`. -/
theorem whiskerLeft_def (a : QubitMat) {b c : QubitMat} (f : b ⟶ c) :
    a ◁ f = tensorMatrix (m₂ := b.n) (n₂ := c.n)
      (1 : Matrix (Fin (2 ^ a.n)) (Fin (2 ^ a.n)) ℂ) f :=
  rfl

/-- Unfolding lemma of right whiskering in `QubitMat`. -/
theorem whiskerRight_def {a b : QubitMat} (f : a ⟶ b) (c : QubitMat) :
    f ▷ c = tensorMatrix (m₁ := a.n) (n₁ := b.n) f
      (1 : Matrix (Fin (2 ^ c.n)) (Fin (2 ^ c.n)) ℂ) :=
  rfl

theorem whiskerRight_eqToHom {a b : QubitMat} (h : a = b) (c : QubitMat) :
    eqToHom h ▷ c = eqToHom (congrArg (fun x : QubitMat => x ⊗ c) h) := by
  subst h
  exact tensorMatrix_one_one

theorem whiskerLeft_eqToHom (c : QubitMat) {a b : QubitMat} (h : a = b) :
    c ◁ eqToHom h = eqToHom (congrArg (fun x : QubitMat => c ⊗ x) h) := by
  subst h
  exact tensorMatrix_one_one

/-- Unfolding lemma of the associator of `QubitMat`. -/
theorem associator_hom_def (a b c : QubitMat) :
    (α_ a b c).hom = eqToHom (congrArg QubitMat.mk (Nat.add_assoc a.n b.n c.n)) :=
  rfl

/-- Unfolding lemma of the left unitor of `QubitMat`. -/
theorem leftUnitor_hom_def (a : QubitMat) :
    (λ_ a).hom = eqToHom (congrArg QubitMat.mk (Nat.zero_add a.n)) :=
  rfl

/-- Unfolding lemma of the right unitor of `QubitMat`. -/
theorem rightUnitor_hom_def (a : QubitMat) :
    (ρ_ a).hom = eqToHom (congrArg QubitMat.mk (Nat.add_zero a.n)) :=
  rfl

instance : MonoidalCategory QubitMat where
  tensorHom_def f g := by
    rw [tensorHom_def', comp_def, whiskerLeft_def, whiskerRight_def]
    exact (congrArg₂ tensorMatrix (Matrix.one_mul _) (Matrix.mul_one _)).symm.trans
      (tensorMatrix_mul _ _ _ _).symm
  id_tensorHom_id a b := tensorMatrix_one_one
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    rw [tensorHom_def', tensorHom_def', comp_def, comp_def, comp_def]
    exact tensorMatrix_mul _ _ _ _
  whiskerLeft_id a b := tensorMatrix_one_one
  id_whiskerRight a b := tensorMatrix_one_one
  associator_naturality f₁ f₂ f₃ := by
    simp only [comp_def, tensorHom_def']
    rw [associator_hom_def, associator_hom_def, eqToHom_eq_permMat, eqToHom_eq_permMat,
      mul_permMat, permMat_mul]
    refine Matrix.ext fun i j => ?_
    exact tensorMatrix_assoc_apply _ _ _ _ _
  leftUnitor_naturality {X Y} f := by
    rw [comp_def, comp_def, whiskerLeft_def, leftUnitor_hom_def, leftUnitor_hom_def,
      eqToHom_eq_permMat, eqToHom_eq_permMat, mul_permMat, permMat_mul]
    refine Matrix.ext fun i j => ?_
    have hj : j.val < 2 ^ X.n := by simpa using j.isLt
    have hi : i.val < 2 ^ Y.n := i.isLt
    simp [tensorMatrix_apply, Matrix.one_apply, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
      Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hi]
    rfl
  rightUnitor_naturality f := by
    rw [comp_def, comp_def, whiskerRight_def, rightUnitor_hom_def, rightUnitor_hom_def,
      eqToHom_eq_permMat, eqToHom_eq_permMat, mul_permMat, permMat_mul]
    refine Matrix.ext fun i j => ?_
    simp [tensorMatrix_apply, Matrix.one_apply, Nat.mod_one]
  pentagon a b c d := by
    simp only [associator_hom_def, whiskerRight_eqToHom, whiskerLeft_eqToHom, eqToHom_trans]
  triangle a b := by
    simp only [associator_hom_def, leftUnitor_hom_def, rightUnitor_hom_def,
      whiskerRight_eqToHom, whiskerLeft_eqToHom, eqToHom_trans]

/-- Unfolding lemma of the inverse associator of `QubitMat`. -/
theorem associator_inv_def (a b c : QubitMat) :
    (α_ a b c).inv = eqToHom (congrArg QubitMat.mk (Nat.add_assoc a.n b.n c.n)).symm :=
  rfl

theorem whiskerRight_permMat {a b : QubitMat} (e : Fin (2 ^ a.n) ≃ Fin (2 ^ b.n)) (c : QubitMat) :
    (permMat e : a ⟶ b) ▷ c =
      permMat ((finPow2Equiv a.n c.n).trans
        ((e.prodCongr (Equiv.refl _)).trans (finPow2Equiv b.n c.n).symm)) := by
  rw [whiskerRight_def, ← permMat_refl, tensorMatrix_permMat]

theorem whiskerLeft_permMat (c : QubitMat) {a b : QubitMat} (e : Fin (2 ^ a.n) ≃ Fin (2 ^ b.n)) :
    c ◁ (permMat e : a ⟶ b) =
      permMat ((finPow2Equiv c.n a.n).trans
        (((Equiv.refl _).prodCongr e).trans (finPow2Equiv c.n b.n).symm)) := by
  rw [whiskerLeft_def, ← permMat_refl, tensorMatrix_permMat]

/-- The braiding of `QubitMat`: the permutation matrix exchanging the two blocks of qubits. -/
def braidingIso (a b : QubitMat) : a ⊗ b ≅ b ⊗ a where
  hom := permMat (swapEquiv a.n b.n)
  inv := permMat (swapEquiv b.n a.n)
  hom_inv_id := by
    rw [comp_def, permMat_mul_permMat, swapEquiv_trans_swapEquiv]
    exact permMat_refl _
  inv_hom_id := by
    rw [comp_def, permMat_mul_permMat, swapEquiv_trans_swapEquiv]
    exact permMat_refl _

/-- Unfolding lemma of `braidingIso`. -/
theorem braidingIso_hom (a b : QubitMat) :
    (braidingIso a b).hom = permMat (swapEquiv a.n b.n) :=
  rfl

instance : BraidedCategory QubitMat where
  braiding := braidingIso
  braiding_naturality_right a {b c} f := by
    rw [comp_def, comp_def, braidingIso_hom, braidingIso_hom, permMat_mul, mul_permMat,
      whiskerLeft_def, whiskerRight_def]
    refine Matrix.ext fun i j => ?_
    simp only [submatrix_apply, id_eq, tensorMatrix_apply_fp, swapEquiv, Equiv.trans_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodComm_apply, Equiv.prodComm_symm]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [Prod.fst_swap, Prod.snd_swap]
    exact mul_comm _ _
  braiding_naturality_left {a b} f c := by
    rw [comp_def, comp_def, braidingIso_hom, braidingIso_hom, permMat_mul, mul_permMat,
      whiskerLeft_def, whiskerRight_def]
    refine Matrix.ext fun i j => ?_
    simp only [submatrix_apply, id_eq, tensorMatrix_apply_fp, swapEquiv, Equiv.trans_apply,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodComm_apply, Equiv.prodComm_symm]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    simp only [Prod.fst_swap, Prod.snd_swap]
    exact mul_comm _ _
  hexagon_forward a b c := by
    simp only [associator_hom_def, braidingIso_hom, eqToHom_eq_permMat, whiskerRight_permMat,
      whiskerLeft_permMat, comp_def, permMat_mul_permMat]
    congr 1
    refine Equiv.ext fun x => ?_
    obtain ⟨⟨u, z⟩, rfl⟩ := (finPow2Equiv (a.n + b.n) c.n).symm.surjective x
    obtain ⟨⟨x, y⟩, rfl⟩ := (finPow2Equiv a.n b.n).symm.surjective u
    dsimp only [tensorObj_n]
    simp only [Equiv.trans_apply, finCongr_finPow2Equiv_assoc, swapEquiv_symm_apply_pair,
      Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  hexagon_reverse a b c := by
    simp only [associator_inv_def, braidingIso_hom, eqToHom_eq_permMat, whiskerRight_permMat,
      whiskerLeft_permMat, comp_def, permMat_mul_permMat]
    congr 1
    refine Equiv.ext fun x => ?_
    obtain ⟨⟨u, z⟩, rfl⟩ := (finPow2Equiv a.n (b.n + c.n)).symm.surjective x
    obtain ⟨⟨y, z⟩, rfl⟩ := (finPow2Equiv b.n c.n).symm.surjective z
    dsimp only [tensorObj_n]
    simp only [Equiv.trans_apply, finCongr_finPow2Equiv_assoc_symm, swapEquiv_symm_apply_pair,
      Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]

/-- `QubitMat` is symmetric: the block exchange is an involution. -/
instance : SymmetricCategory QubitMat where
  symmetry a b := (braidingIso a b).hom_inv_id

end QubitMat

/-! ## Diagram lemmas -/

/-- The second snake equation: a wire bent by a cap on the left and straightened by a cup on
the right denotes the identity wire. -/
theorem mirror_snake_equation_denote :
    ((ZXDiagram.cap ⊗ᵈ ZXDiagram.wire : ZXDiagram 1 3) ⊚
     (ZXDiagram.wire ⊗ᵈ ZXDiagram.cup : ZXDiagram 3 1))
      ≡zx (ZXDiagram.wire : ZXDiagram 1 1) := by
  change ZXDiagram.denote _ = ZXDiagram.denote _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ZXDiagram.denote, tensorMatrix, capMatrix, cupMatrix,
      Matrix.mul_apply, Fin.sum_univ_eight, finProdFinEquiv,
      Fin.divNat, Fin.modNat, Matrix.one_apply_eq] <;>
    simp [Matrix.one_apply, finProdFinEquiv, Fin.divNat, Fin.modNat]

/-- The identity diagram on `n` wires: `n` parallel `wire`s. -/
def idDiagram : (n : ℕ) → ZXDiagram n n
  | 0 => .empty
  | n + 1 => .tensor (idDiagram n) .wire

theorem denote_idDiagram (n : ℕ) : (idDiagram n).denote = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tensorMatrix (idDiagram n).denote (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) = 1
    rw [ih]
    exact tensorMatrix_one_one

/-- Denotational equivalence of diagrams: equality of the denoted matrices. -/
instance diagramSetoid (m n : ℕ) : Setoid (ZXDiagram m n) :=
  Setoid.ker ZXDiagram.denote

/-- The matrix denoted by a class of diagrams. -/
def toMat {m n : ℕ} : Quotient (diagramSetoid m n) → Matrix (Fin (2 ^ n)) (Fin (2 ^ m)) ℂ :=
  Quotient.lift ZXDiagram.denote fun _ _ h => h

@[simp]
theorem toMat_mk {m n : ℕ} (d : ZXDiagram m n) : toMat ⟦d⟧ = d.denote :=
  rfl

theorem toMat_injective {m n : ℕ} : Function.Injective (toMat (m := m) (n := n)) := by
  intro f g h
  induction f using Quotient.ind
  induction g using Quotient.ind
  exact Quotient.sound h

/-- Sequential composition of classes of diagrams. -/
def qcomp {m n k : ℕ} : Quotient (diagramSetoid m n) → Quotient (diagramSetoid n k) →
    Quotient (diagramSetoid m k) :=
  Quotient.map₂ ZXDiagram.compose fun _ _ h₁ _ _ h₂ =>
    show _ * _ = _ * _ from congrArg₂ (· * ·) h₂ h₁

/-- Parallel composition of classes of diagrams. -/
def qtensor {m₁ n₁ m₂ n₂ : ℕ} : Quotient (diagramSetoid m₁ n₁) →
    Quotient (diagramSetoid m₂ n₂) → Quotient (diagramSetoid (m₁ + m₂) (n₁ + n₂)) :=
  Quotient.map₂ ZXDiagram.tensor fun _ _ h₁ _ _ h₂ =>
    show tensorMatrix _ _ = tensorMatrix _ _ from congrArg₂ tensorMatrix h₁ h₂

theorem toMat_qcomp {m n k : ℕ} (f : Quotient (diagramSetoid m n))
    (g : Quotient (diagramSetoid n k)) : toMat (qcomp f g) = toMat g * toMat f := by
  induction f using Quotient.ind
  induction g using Quotient.ind
  rfl

theorem toMat_qtensor {m₁ n₁ m₂ n₂ : ℕ} (f : Quotient (diagramSetoid m₁ n₁))
    (g : Quotient (diagramSetoid m₂ n₂)) :
    toMat (qtensor f g) = tensorMatrix (toMat f) (toMat g) := by
  induction f using Quotient.ind
  induction g using Quotient.ind
  rfl

theorem toMat_idDiagram (n : ℕ) : toMat ⟦idDiagram n⟧ = 1 :=
  denote_idDiagram n

/-! ## The category of ZX diagrams -/

/-- The category of ZX diagrams: objects are wire counts, a morphism `m ⟶ n` is a diagram
`ZXDiagram m n` up to denotational equivalence, composition is `compose`. -/
structure ZXCat where
  /-- The number of wires. -/
  n : ℕ

namespace ZXCat

instance : Category ZXCat where
  Hom a b := Quotient (diagramSetoid a.n b.n)
  id a := ⟦idDiagram a.n⟧
  comp f g := qcomp f g
  id_comp f := toMat_injective (by rw [toMat_qcomp, toMat_idDiagram, Matrix.mul_one])
  comp_id f := toMat_injective (by rw [toMat_qcomp, toMat_idDiagram, Matrix.one_mul])
  assoc f g h := toMat_injective (by simp only [toMat_qcomp, Matrix.mul_assoc])

instance : MonoidalCategoryStruct ZXCat where
  tensorObj a b := ⟨a.n + b.n⟩
  whiskerLeft a _ _ f := qtensor (⟦idDiagram a.n⟧ : Quotient (diagramSetoid a.n a.n)) f
  whiskerRight f b := qtensor f (⟦idDiagram b.n⟧ : Quotient (diagramSetoid b.n b.n))
  tensorHom f g := qtensor f g
  tensorUnit := ⟨0⟩
  associator a b c := eqToIso (congrArg ZXCat.mk (Nat.add_assoc a.n b.n c.n))
  leftUnitor a := eqToIso (congrArg ZXCat.mk (Nat.zero_add a.n))
  rightUnitor a := eqToIso (congrArg ZXCat.mk (Nat.add_zero a.n))

@[simp]
theorem tensorObj_n (a b : ZXCat) : (a ⊗ b).n = a.n + b.n :=
  rfl

@[simp]
theorem tensorUnit_n : (𝟙_ ZXCat).n = 0 :=
  rfl

/-- Unfolding lemma of the associator of `ZXCat`. -/
theorem associator_hom_def (a b c : ZXCat) :
    (α_ a b c).hom = eqToHom (congrArg ZXCat.mk (Nat.add_assoc a.n b.n c.n)) :=
  rfl

/-- Unfolding lemma of the left unitor of `ZXCat`. -/
theorem leftUnitor_hom_def (a : ZXCat) :
    (λ_ a).hom = eqToHom (congrArg ZXCat.mk (Nat.zero_add a.n)) :=
  rfl

/-- Unfolding lemma of the right unitor of `ZXCat`. -/
theorem rightUnitor_hom_def (a : ZXCat) :
    (ρ_ a).hom = eqToHom (congrArg ZXCat.mk (Nat.add_zero a.n)) :=
  rfl

end ZXCat

open ZXCat

/-- The denotation functor: the identity on wire counts and `denote` on diagrams. -/
def denoteFunctor : ZXCat ⥤ QubitMat where
  obj a := ⟨a.n⟩
  map f := toMat f
  map_id a := toMat_idDiagram a.n
  map_comp f g := toMat_qcomp f g

/-- Unfolding lemma of `denoteFunctor` on morphisms. -/
theorem denoteFunctor_map {a b : ZXCat} (f : a ⟶ b) : denoteFunctor.map f = toMat f :=
  rfl

instance : denoteFunctor.Faithful where
  map_injective h := toMat_injective h

theorem denoteFunctor_map_whiskerLeft (a : ZXCat) {b c : ZXCat} (f : b ⟶ c) :
    denoteFunctor.map (a ◁ f) = denoteFunctor.obj a ◁ denoteFunctor.map f := by
  change toMat (qtensor _ f) = tensorMatrix (1 : Matrix (Fin (2 ^ a.n)) _ ℂ) (toMat f)
  rw [toMat_qtensor, toMat_idDiagram]
  rfl

theorem denoteFunctor_map_whiskerRight {a b : ZXCat} (f : a ⟶ b) (c : ZXCat) :
    denoteFunctor.map (f ▷ c) = denoteFunctor.map f ▷ denoteFunctor.obj c := by
  change toMat (qtensor f _) = tensorMatrix (toMat f) (1 : Matrix (Fin (2 ^ c.n)) _ ℂ)
  rw [toMat_qtensor, toMat_idDiagram]
  rfl

theorem denoteFunctor_map_tensorHom' {a b c d : ZXCat} (f : a ⟶ b) (g : c ⟶ d) :
    denoteFunctor.map (f ⊗ₘ g) = denoteFunctor.map f ⊗ₘ denoteFunctor.map g :=
  toMat_qtensor f g

theorem denoteFunctor_map_associator (a b c : ZXCat) :
    denoteFunctor.map (α_ a b c).hom =
      (α_ (denoteFunctor.obj a) (denoteFunctor.obj b) (denoteFunctor.obj c)).hom := by
  rw [associator_hom_def, eqToHom_map]
  rfl

theorem denoteFunctor_map_leftUnitor (a : ZXCat) :
    denoteFunctor.map (λ_ a).hom = (λ_ (denoteFunctor.obj a)).hom := by
  rw [leftUnitor_hom_def, eqToHom_map]
  rfl

theorem denoteFunctor_map_rightUnitor (a : ZXCat) :
    denoteFunctor.map (ρ_ a).hom = (ρ_ (denoteFunctor.obj a)).hom := by
  rw [rightUnitor_hom_def, eqToHom_map]
  rfl

/-- `denoteFunctor` preserves the monoidal structure on the nose. -/
def inducingData : Monoidal.InducingFunctorData denoteFunctor where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq a _ _ f := by
    dsimp only [denoteFunctor, QubitMat.tensorObj_eq, ZXCat.tensorObj_n, Iso.refl_inv,
      Iso.refl_hom]
    simp only [Category.id_comp, Category.comp_id]
    exact denoteFunctor_map_whiskerLeft a f
  whiskerRight_eq f c := by
    dsimp only [denoteFunctor, QubitMat.tensorObj_eq, ZXCat.tensorObj_n, Iso.refl_inv,
      Iso.refl_hom]
    simp only [Category.id_comp, Category.comp_id]
    exact denoteFunctor_map_whiskerRight f c
  tensorHom_eq f g := by
    dsimp only [denoteFunctor, QubitMat.tensorObj_eq, ZXCat.tensorObj_n, Iso.refl_inv,
      Iso.refl_hom]
    simp only [Category.id_comp, Category.comp_id]
    exact denoteFunctor_map_tensorHom' f g
  εIso := Iso.refl _
  associator_eq a b c := by
    dsimp only [denoteFunctor, QubitMat.tensorObj_eq, QubitMat.tensorUnit_eq, ZXCat.tensorObj_n,
      ZXCat.tensorUnit_n, Iso.refl_inv, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom]
    simp only [Category.id_comp, Category.comp_id, id_tensorHom_id]
    exact (denoteFunctor_map_associator a b c).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  leftUnitor_eq a := by
    dsimp only [denoteFunctor, QubitMat.tensorObj_eq, QubitMat.tensorUnit_eq, ZXCat.tensorObj_n,
      ZXCat.tensorUnit_n, Iso.refl_inv, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom]
    simp only [Category.id_comp, id_tensorHom_id]
    exact (denoteFunctor_map_leftUnitor a).trans (Category.id_comp _).symm
  rightUnitor_eq a := by
    dsimp only [denoteFunctor, QubitMat.tensorObj_eq, QubitMat.tensorUnit_eq, ZXCat.tensorObj_n,
      ZXCat.tensorUnit_n, Iso.refl_inv, Iso.refl_hom, Iso.trans_hom, Iso.symm_hom, tensorIso_hom]
    simp only [Category.id_comp, id_tensorHom_id]
    exact (denoteFunctor_map_rightUnitor a).trans (Category.id_comp _).symm

instance : MonoidalCategory ZXCat :=
  Monoidal.induced denoteFunctor inducingData

instance : denoteFunctor.Monoidal :=
  Monoidal.fromInducedMonoidal denoteFunctor inducingData

/-- The tensorator of `denoteFunctor` is the identity. -/
theorem denoteFunctor_μ (a b : ZXCat) :
    Functor.LaxMonoidal.μ denoteFunctor a b = 𝟙 (denoteFunctor.obj a ⊗ denoteFunctor.obj b) :=
  rfl

/-- The unit morphism of `denoteFunctor` is the identity. -/
theorem denoteFunctor_ε : Functor.LaxMonoidal.ε denoteFunctor = 𝟙 (𝟙_ QubitMat) :=
  rfl

/-- `denote` sends the tensor of diagrams to `tensorMatrix`. -/
theorem denoteFunctor_map_tensorHom {a b c d : ZXCat} (f : a ⟶ b) (g : c ⟶ d) :
    denoteFunctor.map (f ⊗ₘ g) = denoteFunctor.map f ⊗ₘ denoteFunctor.map g :=
  toMat_qtensor f g

theorem denoteFunctor_map_associator_inv (a b c : ZXCat) :
    denoteFunctor.map (α_ a b c).inv =
      (α_ (denoteFunctor.obj a) (denoteFunctor.obj b) (denoteFunctor.obj c)).inv := by
  rw [show (α_ a b c).inv = eqToHom (congrArg ZXCat.mk (Nat.add_assoc a.n b.n c.n)).symm
    from rfl, eqToHom_map]
  rfl

theorem denoteFunctor_map_leftUnitor_inv (a : ZXCat) :
    denoteFunctor.map (λ_ a).inv = (λ_ (denoteFunctor.obj a)).inv := by
  rw [show (λ_ a).inv = eqToHom (congrArg ZXCat.mk (Nat.zero_add a.n)).symm from rfl,
    eqToHom_map]
  rfl

theorem denoteFunctor_map_rightUnitor_inv (a : ZXCat) :
    denoteFunctor.map (ρ_ a).inv = (ρ_ (denoteFunctor.obj a)).inv := by
  rw [show (ρ_ a).inv = eqToHom (congrArg ZXCat.mk (Nat.add_zero a.n)).symm from rfl,
    eqToHom_map]
  rfl

/-! ## The braiding of `ZXCat` -/

namespace ZXCat

/-- The `swap` generator as a morphism of `ZXCat`. -/
def swapGen : (⟨1⟩ ⊗ ⟨1⟩ : ZXCat) ⟶ ⟨1⟩ ⊗ ⟨1⟩ :=
  (⟦ZXDiagram.swap⟧ : Quotient (diagramSetoid 2 2))

/-- The crossing of one wire over `b` wires, built from `swap`. -/
def crossOne : (b : ℕ) → ((⟨1⟩ : ZXCat) ⊗ ⟨b⟩ ⟶ ⟨b⟩ ⊗ ⟨1⟩)
  | 0 => (ρ_ (⟨1⟩ : ZXCat)).hom ≫ (λ_ (⟨1⟩ : ZXCat)).inv
  | b + 1 => (α_ (⟨1⟩ : ZXCat) ⟨b⟩ ⟨1⟩).inv ≫ crossOne b ▷ (⟨1⟩ : ZXCat) ≫
      (α_ (⟨b⟩ : ZXCat) ⟨1⟩ ⟨1⟩).hom ≫ (⟨b⟩ : ZXCat) ◁ swapGen ≫
      (α_ (⟨b⟩ : ZXCat) ⟨1⟩ ⟨1⟩).inv

/-- The crossing of `a` wires over `b` wires, built from `crossOne`. -/
def cross : (a b : ℕ) → ((⟨a⟩ : ZXCat) ⊗ ⟨b⟩ ⟶ ⟨b⟩ ⊗ ⟨a⟩)
  | 0, b => (λ_ (⟨b⟩ : ZXCat)).hom ≫ (ρ_ (⟨b⟩ : ZXCat)).inv
  | a + 1, b => (α_ (⟨a⟩ : ZXCat) ⟨1⟩ ⟨b⟩).hom ≫ (⟨a⟩ : ZXCat) ◁ crossOne b ≫
      (α_ (⟨a⟩ : ZXCat) ⟨b⟩ ⟨1⟩).inv ≫ cross a b ▷ (⟨1⟩ : ZXCat) ≫
      (α_ (⟨b⟩ : ZXCat) ⟨a⟩ ⟨1⟩).hom

theorem map_swapGen :
    denoteFunctor.map swapGen =
      (β_ (denoteFunctor.obj ⟨1⟩) (denoteFunctor.obj ⟨1⟩)).hom := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

theorem map_crossOne (b : ℕ) :
    denoteFunctor.map (crossOne b) =
      (β_ (denoteFunctor.obj ⟨1⟩) (denoteFunctor.obj ⟨b⟩)).hom := by
  induction b with
  | zero =>
    rw [crossOne, Functor.map_comp, denoteFunctor_map_rightUnitor,
      denoteFunctor_map_leftUnitor_inv]
    exact (braiding_tensorUnit_right _).symm
  | succ b ih =>
    simp only [crossOne, Functor.map_comp, denoteFunctor_map_whiskerLeft,
      denoteFunctor_map_whiskerRight, denoteFunctor_map_associator,
      denoteFunctor_map_associator_inv, ih, map_swapGen]
    exact (BraidedCategory.braiding_tensor_right_hom _ _ _).symm

theorem map_cross (a b : ℕ) :
    denoteFunctor.map (cross a b) =
      (β_ (denoteFunctor.obj ⟨a⟩) (denoteFunctor.obj ⟨b⟩)).hom := by
  induction a with
  | zero =>
    rw [cross, Functor.map_comp, denoteFunctor_map_leftUnitor,
      denoteFunctor_map_rightUnitor_inv]
    exact (braiding_tensorUnit_left _).symm
  | succ a ih =>
    simp only [cross, Functor.map_comp, denoteFunctor_map_whiskerLeft,
      denoteFunctor_map_whiskerRight, denoteFunctor_map_associator,
      denoteFunctor_map_associator_inv, ih, map_crossOne]
    exact (BraidedCategory.braiding_tensor_left_hom _ _ _).symm

/-- The braiding of `ZXCat`: the crossing of the two blocks of wires. -/
def braidingIso (a b : ZXCat) : a ⊗ b ≅ b ⊗ a where
  hom := cross a.n b.n
  inv := cross b.n a.n
  hom_inv_id := denoteFunctor.map_injective (by
    rw [Functor.map_comp, map_cross, map_cross, CategoryTheory.Functor.map_id]
    exact SymmetricCategory.symmetry _ _)
  inv_hom_id := denoteFunctor.map_injective (by
    rw [Functor.map_comp, map_cross, map_cross, CategoryTheory.Functor.map_id]
    exact SymmetricCategory.symmetry _ _)

end ZXCat

instance : BraidedCategory ZXCat :=
  BraidedCategory.ofFaithful denoteFunctor ZXCat.braidingIso fun a b =>
    (Category.id_comp _).trans ((ZXCat.map_cross a.n b.n).trans (Category.comp_id _).symm)

instance : denoteFunctor.Braided :=
  { (inferInstance : denoteFunctor.Monoidal) with
    braided := fun a b =>
      (Category.id_comp _).trans ((ZXCat.map_cross a.n b.n).trans (Category.comp_id _).symm) }

/-- `denote` sends the braiding of `ZXCat` to the block exchange of `QubitMat`. -/
theorem denoteFunctor_map_braiding (a b : ZXCat) :
    denoteFunctor.map (β_ a b).hom = (β_ (denoteFunctor.obj a) (denoteFunctor.obj b)).hom :=
  ZXCat.map_cross a.n b.n

instance : SymmetricCategory ZXCat :=
  SymmetricCategory.ofFaithful denoteFunctor

/-! ## Duals -/

namespace ZXCat

/-- The first snake equation for the identity diagram. -/
theorem denote_capCup_left :
    (((idDiagram 1 ⊗ᵈ ZXDiagram.cap) ⊚ (ZXDiagram.cup ⊗ᵈ idDiagram 1) :
      ZXDiagram 1 1)).denote = (idDiagram 1).denote := by
  change tensorMatrix ZXDiagram.cup.denote (idDiagram 1).denote *
    tensorMatrix (idDiagram 1).denote ZXDiagram.cap.denote = (idDiagram 1).denote
  rw [denote_idDiagram]
  exact snake_equation_denote

/-- The second snake equation for the identity diagram. -/
theorem denote_capCup_right :
    (((ZXDiagram.cap ⊗ᵈ idDiagram 1) ⊚ (idDiagram 1 ⊗ᵈ ZXDiagram.cup) :
      ZXDiagram 1 1)).denote = (idDiagram 1).denote := by
  change tensorMatrix (idDiagram 1).denote ZXDiagram.cup.denote *
    tensorMatrix ZXDiagram.cap.denote (idDiagram 1).denote = (idDiagram 1).denote
  rw [denote_idDiagram]
  exact mirror_snake_equation_denote

/-- The wire is self-dual: `cap` is the unit and `cup` the counit of the pairing. -/
@[instance_reducible]
def capCupPairing : ExactPairing (⟨1⟩ : ZXCat) ⟨1⟩ where
  coevaluation' := (⟦ZXDiagram.cap⟧ : Quotient (diagramSetoid 0 2))
  evaluation' := (⟦ZXDiagram.cup⟧ : Quotient (diagramSetoid 2 0))
  coevaluation_evaluation' := by
    have h₁ : (α_ (⟨1⟩ : ZXCat) ⟨1⟩ ⟨1⟩).inv = 𝟙 _ := rfl
    have h₂ : (ρ_ (⟨1⟩ : ZXCat)).hom = 𝟙 _ := rfl
    have h₃ : (λ_ (⟨1⟩ : ZXCat)).inv = 𝟙 _ := rfl
    rw [h₁, h₂, h₃]
    erw [Category.id_comp, Category.id_comp]
    exact Quotient.sound denote_capCup_left
  evaluation_coevaluation' := by
    have h₁ : (α_ (⟨1⟩ : ZXCat) ⟨1⟩ ⟨1⟩).hom = 𝟙 _ := rfl
    have h₂ : (λ_ (⟨1⟩ : ZXCat)).hom = 𝟙 _ := rfl
    have h₃ : (ρ_ (⟨1⟩ : ZXCat)).inv = 𝟙 _ := rfl
    rw [h₁, h₂, h₃]
    erw [Category.id_comp, Category.id_comp]
    exact Quotient.sound denote_capCup_right

/-- Every object of `ZXCat` is self-dual: the pairing on `n` wires is the tensor of `n`
copies of `capCupPairing`. -/
@[instance_reducible]
def selfDual : (n : ℕ) → ExactPairing (⟨n⟩ : ZXCat) ⟨n⟩
  | 0 => exactPairingUnit
  | n + 1 =>
    letI := selfDual n
    letI := capCupPairing
    exactPairingCongrRight (X := (⟨n⟩ : ZXCat) ⊗ ⟨1⟩)
      (Y' := (⟨1⟩ : ZXCat) ⊗ ⟨n⟩) (eqToIso (congrArg ZXCat.mk (Nat.add_comm n 1)))

end ZXCat

instance : RigidCategory ZXCat where
  rightDual a := { rightDual := a, exact := ZXCat.selfDual a.n }
  leftDual a := { leftDual := a, exact := ZXCat.selfDual a.n }

/-- `ZXCat` is traced by the partial trace along its self-duals. -/
instance : TracedCategory ZXCat :=
  TracedCategory.ofRightRigidCategory ZXCat

end CatCrypt.Quantum.ZXCalculus
