/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXCategory
public import CatCrypt.Quantum.ZXOptimize

/-!
# The ZX optimiser as rewriting in `ZXCat`

The rewrite rules of the single-qubit ZX optimiser (`ZXOptimize.lean`) as equations between
morphisms of `ZXCat`, its passes as composites of those equations, and the correctness of the
optimiser at every wire count.

Scalars. A morphism of `ZXCat` is a diagram modulo equality of denotations, so a rule that
preserves `denote` exactly is an equality of morphisms. Hadamard cancellation holds only up to
the global phase `i` (`hadamard_sq`), and `ZXCat` has no scalar multiplication of morphisms by
arbitrary complex numbers. The relation `ZXCat.ProjEq f g` (equality of the denoted matrices up
to a nonzero complex factor) is an equivalence relation and a congruence for composition and the
tensor product; on classes of diagrams it is the relation `≃zx` of `ZXCalculus.lean`. Identity
removal, spider fusion, phase cancellation and the Pauli squares are stated as equalities, the
Hadamard square and every pass that contains it as `ProjEq`.

Every wire count. The rules of the optimiser fire on `ZXDiagram 1 1`. Spider fusion, phase
cancellation and the Pauli squares hold for spiders of every arity (`spider_fusion_cat`,
`zSpider_pi_sq_cat`, `xSpider_pi_sq_cat`), and every rule extends to a diagram on more wires by
whiskering (`ProjEq.whiskerLeft`, `ProjEq.whiskerRight`). `rewriteDeep f` applies a
transformation `f` of `ZXDiagram 1 1` at every one-input one-output subdiagram of a diagram of
any arity, bottom-up, and `optimizeCat` is `rewriteDeep optimize`.

## Main definitions

* `ZXCat.hom`: a diagram as a morphism of `ZXCat`.
* `ZXCat.ProjEq`: equality of morphisms up to a nonzero scalar.
* `ZXCat.atOneOne`, `ZXCat.rewriteDeep`: a transformation of `ZXDiagram 1 1` applied at the
  root, respectively at every one-input one-output subdiagram, of a diagram of any arity.
* `ZXCat.optimizeCat`: the optimiser at every wire count.

## Main results

* `ZXCat.z_identity_cat`, `ZXCat.x_identity_cat`, `ZXCat.spider_fusion_cat`,
  `ZXCat.x_spider_fusion_cat`, `ZXCat.phase_cancel_cat`, `ZXCat.zSpider_pi_sq_cat`,
  `ZXCat.xSpider_pi_sq_cat`, `ZXCat.hadamard_sq_cat`: the rules as equations in `ZXCat`.
* `ZXCat.removeId_cat`, `ZXCat.fuse_cat`, `ZXCat.cancelPhase_cat`, `ZXCat.simplifyPauli_cat`,
  `ZXCat.cancelH_cat`, `ZXCat.allPasses_cat`: each pass, and their composite, from the rules.
* `ZXCat.optimize_correct_cat`: `optimizeCat d` and `d` are equal in `ZXCat` up to a nonzero
  scalar, for every `d : ZXDiagram m n`.
* `ZXCat.optimize_correct_of_cat`: the statement `optimize d ≃zx d` at `ZXDiagram 1 1`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory

namespace CatCrypt.Quantum.ZXCalculus

open ZXDiagram

namespace ZXCat

/-! ## Diagrams as morphisms, and equality up to a scalar -/

/-- A diagram as a morphism of `ZXCat`: its class modulo equality of denotations. -/
def hom {m n : ℕ} (d : ZXDiagram m n) : (⟨m⟩ : ZXCat) ⟶ ⟨n⟩ :=
  (⟦d⟧ : Quotient (diagramSetoid m n))

/-- Two diagrams are equal as morphisms of `ZXCat` iff they denote the same matrix. -/
theorem hom_eq_iff {m n : ℕ} {d₁ d₂ : ZXDiagram m n} : hom d₁ = hom d₂ ↔ d₁ ≡zx d₂ :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Unfolding lemma of `hom` on `compose`: sequential composition of diagrams is
composition in `ZXCat`. -/
theorem hom_compose {m n k : ℕ} (d₁ : ZXDiagram m n) (d₂ : ZXDiagram n k) :
    hom (d₁ ⊚ d₂) = hom d₁ ≫ hom d₂ :=
  rfl

/-- The wire is the identity morphism on one wire. -/
theorem hom_wire : hom ZXDiagram.wire = 𝟙 (⟨1⟩ : ZXCat) :=
  Quotient.sound (denote_idDiagram 1).symm

/-- Equality of morphisms of `ZXCat` up to a nonzero scalar: the denoted matrices differ by a
nonzero complex factor. -/
def ProjEq {a b : ZXCat} (f g : a ⟶ b) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ toMat f = c • toMat g

/-- Unfolding lemma of `ProjEq` on classes of diagrams: it is the equivalence `≃zx`. -/
theorem projEq_hom_iff {m n : ℕ} {d₁ d₂ : ZXDiagram m n} :
    ProjEq (hom d₁) (hom d₂) ↔ d₁ ≃zx d₂ :=
  Iff.rfl

/-- Every morphism of `ZXCat` is the class of a diagram. -/
theorem exists_hom {a b : ZXCat} (f : a ⟶ b) : ∃ d : ZXDiagram a.n b.n, hom d = f :=
  Quotient.exists_rep f

/-- `ProjEq` is reflexive. -/
theorem ProjEq.refl {a b : ZXCat} (f : a ⟶ b) : ProjEq f f :=
  ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩

/-- Equal morphisms are equal up to a scalar. -/
theorem ProjEq.of_eq {a b : ZXCat} {f g : a ⟶ b} (h : f = g) : ProjEq f g :=
  h ▸ ProjEq.refl f

/-- `ProjEq` is symmetric. -/
theorem ProjEq.symm {a b : ZXCat} {f g : a ⟶ b} (h : ProjEq f g) : ProjEq g f := by
  obtain ⟨d₁, rfl⟩ := exists_hom f
  obtain ⟨d₂, rfl⟩ := exists_hom g
  exact equiv_symm h

/-- `ProjEq` is transitive. -/
theorem ProjEq.trans {a b : ZXCat} {f g h : a ⟶ b} (h₁ : ProjEq f g) (h₂ : ProjEq g h) :
    ProjEq f h := by
  obtain ⟨d₁, rfl⟩ := exists_hom f
  obtain ⟨d₂, rfl⟩ := exists_hom g
  obtain ⟨d₃, rfl⟩ := exists_hom h
  exact equiv_trans h₁ h₂

/-- `ProjEq` is a congruence for composition. -/
theorem ProjEq.comp {a b c : ZXCat} {f f' : a ⟶ b} {g g' : b ⟶ c} (hf : ProjEq f f')
    (hg : ProjEq g g') : ProjEq (f ≫ g) (f' ≫ g') := by
  obtain ⟨d₁, rfl⟩ := exists_hom f
  obtain ⟨d₁', rfl⟩ := exists_hom f'
  obtain ⟨d₂, rfl⟩ := exists_hom g
  obtain ⟨d₂', rfl⟩ := exists_hom g'
  exact compose_congr hf hg

/-- `ProjEq` is a congruence for the tensor product. -/
theorem ProjEq.tensorHom {a b c d : ZXCat} {f f' : a ⟶ b} {g g' : c ⟶ d} (hf : ProjEq f f')
    (hg : ProjEq g g') : ProjEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  obtain ⟨d₁, rfl⟩ := exists_hom f
  obtain ⟨d₁', rfl⟩ := exists_hom f'
  obtain ⟨d₂, rfl⟩ := exists_hom g
  obtain ⟨d₂', rfl⟩ := exists_hom g'
  exact tensor_congr hf hg

/-- `ProjEq` is preserved by whiskering on the left: a rule on some wires holds next to any
further wires. -/
theorem ProjEq.whiskerLeft (a : ZXCat) {b c : ZXCat} {f g : b ⟶ c} (h : ProjEq f g) :
    ProjEq (a ◁ f) (a ◁ g) := by
  simpa using (ProjEq.refl (𝟙 a)).tensorHom h

/-- `ProjEq` is preserved by whiskering on the right. -/
theorem ProjEq.whiskerRight {a b : ZXCat} {f g : a ⟶ b} (h : ProjEq f g) (c : ZXCat) :
    ProjEq (f ▷ c) (g ▷ c) := by
  simpa using h.tensorHom (ProjEq.refl (𝟙 c))

/-! ## The rewrite rules as equations in `ZXCat` -/

/-- Identity removal for the Z-spider: `Z(1,1,0)` is the identity on one wire. -/
theorem z_identity_cat : hom (.zSpider 1 1 0) = 𝟙 (⟨1⟩ : ZXCat) :=
  (hom_eq_iff.2 z_identity).trans hom_wire

/-- Identity removal for the X-spider: `X(1,1,0)` is the identity on one wire. -/
theorem x_identity_cat : hom (.xSpider 1 1 0) = 𝟙 (⟨1⟩ : ZXCat) :=
  (hom_eq_iff.2 x_identity).trans hom_wire

/-- Z-spider fusion at every arity: two Z-spiders joined by `n ≥ 1` wires fuse. -/
theorem spider_fusion_cat (α β : ℝ) (m n k : ℕ) (hn : 0 < n) :
    hom (.zSpider m n α) ≫ hom (.zSpider n k β) = hom (.zSpider m k (α + β)) :=
  hom_eq_iff.2 (spider_fusion α β m n k hn)

/-- X-spider fusion at every arity: two X-spiders joined by `n ≥ 1` wires fuse. -/
theorem x_spider_fusion_cat (α β : ℝ) (m n k : ℕ) (hn : 0 < n) :
    hom (.xSpider m n α) ≫ hom (.xSpider n k β) = hom (.xSpider m k (α + β)) :=
  hom_eq_iff.2 (x_spider_fusion α β m n k hn)

/-- Phase cancellation at every arity: Z-spiders with opposite phases fuse to phase `0`. -/
theorem phase_cancel_cat {α β : ℝ} (h : α + β = 0) (m n k : ℕ) (hn : 0 < n) :
    hom (.zSpider m n α) ≫ hom (.zSpider n k β) = hom (.zSpider m k 0) := by
  rw [spider_fusion_cat α β m n k hn, h]

/-- The phase `π + π` of a spider is the phase `0`. -/
theorem zSpiderMatrix_pi_add_pi (m n : ℕ) :
    zSpiderMatrix m n (Real.pi + Real.pi) = zSpiderMatrix m n 0 := by
  have h : Complex.exp (Complex.I * ↑(Real.pi + Real.pi)) =
      Complex.exp (Complex.I * ↑(0 : ℝ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, ← sq, exp_I_pi_sq]
    simp
  unfold zSpiderMatrix
  rw [h]

/-- The Pauli-Z square at every arity: Z-spiders of phase `π` fuse to phase `0`. -/
theorem zSpider_pi_sq_cat (m n k : ℕ) (hn : 0 < n) :
    hom (.zSpider m n Real.pi) ≫ hom (.zSpider n k Real.pi) = hom (.zSpider m k 0) := by
  rw [spider_fusion_cat _ _ m n k hn]
  exact hom_eq_iff.2 (zSpiderMatrix_pi_add_pi m k)

/-- The Pauli-X square at every arity: X-spiders of phase `π` fuse to phase `0`. -/
theorem xSpider_pi_sq_cat (m n k : ℕ) (hn : 0 < n) :
    hom (.xSpider m n Real.pi) ≫ hom (.xSpider n k Real.pi) = hom (.xSpider m k 0) := by
  rw [x_spider_fusion_cat _ _ m n k hn]
  refine hom_eq_iff.2 ?_
  change hadamardTensor k * zSpiderMatrix m k (Real.pi + Real.pi) * hadamardTensor m =
    hadamardTensor k * zSpiderMatrix m k 0 * hadamardTensor m
  rw [zSpiderMatrix_pi_add_pi]

/-- Pauli-Z squared is the identity on one wire. -/
theorem pauliZGate_sq_cat : hom pauliZGate ≫ hom pauliZGate = 𝟙 (⟨1⟩ : ZXCat) :=
  (zSpider_pi_sq_cat 1 1 1 one_pos).trans z_identity_cat

/-- Pauli-X squared is the identity on one wire. -/
theorem pauliXGate_sq_cat : hom pauliXGate ≫ hom pauliXGate = 𝟙 (⟨1⟩ : ZXCat) :=
  (xSpider_pi_sq_cat 1 1 1 one_pos).trans x_identity_cat

/-- Hadamard cancellation: two Hadamard boxes compose to the identity up to the scalar `i`. -/
theorem hadamard_sq_cat : ProjEq (hom hadamardBox ≫ hom hadamardBox) (𝟙 (⟨1⟩ : ZXCat)) :=
  (projEq_hom_iff.2 hadamard_sq).trans (ProjEq.of_eq hom_wire)

/-- Hadamard cancellation on one wire among `a + 1 + b` wires. -/
theorem hadamard_sq_whisker_cat (a b : ZXCat) :
    ProjEq ((a ◁ (hom hadamardBox ≫ hom hadamardBox)) ▷ b) (𝟙 ((a ⊗ ⟨1⟩) ⊗ b)) := by
  have h := (hadamard_sq_cat.whiskerLeft a).whiskerRight b
  rwa [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight] at h

/-! ## The passes as composites of rules -/

/-- Identity removal is an equality in `ZXCat`: each arm is `z_identity_cat` or
`x_identity_cat` followed by a unit law. -/
theorem removeId_cat (d : ZXDiagram 1 1) : hom (removeId_apply d) = hom d := by
  unfold removeId_apply
  split
  · split_ifs with h
    · subst h
      rw [hom_compose, z_identity_cat, Category.comp_id]
    · rfl
  · split_ifs with h
    · subst h
      rw [hom_compose, x_identity_cat, Category.comp_id]
    · rfl
  · split_ifs with h
    · subst h
      rw [hom_compose, z_identity_cat, Category.id_comp]
    · rfl
  · split_ifs with h
    · subst h
      rw [hom_compose, x_identity_cat, Category.id_comp]
    · rfl
  · rfl

/-- Spider fusion on one wire is an equality in `ZXCat`, by `spider_fusion_cat` and
`x_spider_fusion_cat`. -/
theorem fuse_cat (d : ZXDiagram 1 1) : hom (fuse_apply d) = hom d := by
  unfold fuse_apply
  split
  · exact (spider_fusion_cat _ _ 1 1 1 one_pos).symm
  · exact (x_spider_fusion_cat _ _ 1 1 1 one_pos).symm
  · rfl

/-- Phase cancellation on one wire is an equality in `ZXCat`, by `phase_cancel_cat`. -/
theorem cancelPhase_cat (d : ZXDiagram 1 1) : hom (cancelPhase_apply d) = hom d := by
  unfold cancelPhase_apply
  split
  · split_ifs with h
    · exact (phase_cancel_cat h 1 1 1 one_pos).symm
    · rfl
  · rfl

/-- Pauli simplification is an equality in `ZXCat`, by `pauliXGate_sq_cat` and
`pauliZGate_sq_cat`. -/
theorem simplifyPauli_cat (d : ZXDiagram 1 1) : hom (simplifyPauli_apply d) = hom d := by
  unfold simplifyPauli_apply
  split
  · split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hom_wire.trans pauliXGate_sq_cat.symm
    · rfl
  · split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hom_wire.trans pauliZGate_sq_cat.symm
    · rfl
  · rfl

/-- Hadamard cancellation is an equality in `ZXCat` up to a nonzero scalar, by
`hadamard_sq_cat`. -/
theorem cancelH_cat (d : ZXDiagram 1 1) : ProjEq (hom (cancelH_apply d)) (hom d) := by
  unfold cancelH_apply
  split
  · split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      exact (ProjEq.of_eq hom_wire).trans hadamard_sq_cat.symm
    · exact ProjEq.refl _
  · exact ProjEq.refl _

/-- The correctness of a verified pass, as an equation in `ZXCat` up to a scalar. -/
theorem Pass.correct_cat {m n : ℕ} (p : Pass m n) (d : ZXDiagram m n) :
    ProjEq (hom (p.apply d)) (hom d) :=
  projEq_hom_iff.2 (p.correct d)

/-- The combined single-qubit pass is the composite of the five rule passes: its correctness
is the chain of `removeId_cat`, `fuse_cat`, `simplifyPauli_cat`, `cancelPhase_cat` and
`cancelH_cat`. -/
theorem allPasses_cat (d : ZXDiagram 1 1) : ProjEq (hom (allPasses.apply d)) (hom d) := by
  change ProjEq (hom (cancelH_apply (cancelPhase_apply (simplifyPauli_apply
    (fuse_apply (removeId_apply d)))))) (hom d)
  refine (cancelH_cat _).trans (ProjEq.of_eq ?_)
  rw [cancelPhase_cat, simplifyPauli_cat, fuse_cat, removeId_cat]

/-! ## The optimiser at every wire count -/

/-- Applies a transformation of `ZXDiagram 1 1` to a diagram with one input and one output;
a diagram of another arity is returned unchanged. -/
def atOneOne (f : ZXDiagram 1 1 → ZXDiagram 1 1) : {m n : ℕ} → ZXDiagram m n → ZXDiagram m n
  | 1, 1, d => f d
  | _, _, d => d

/-- A transformation of `ZXDiagram 1 1` that is correct up to a scalar stays correct when
applied at the root of a diagram of any arity. -/
theorem atOneOne_projEq {f : ZXDiagram 1 1 → ZXDiagram 1 1}
    (hf : ∀ d, ProjEq (hom (f d)) (hom d)) {m n : ℕ} (d : ZXDiagram m n) :
    ProjEq (hom (atOneOne f d)) (hom d) := by
  unfold atOneOne
  split
  · exact hf _
  · exact ProjEq.refl _

/-- Applies a transformation of `ZXDiagram 1 1` at every one-input one-output subdiagram of a
diagram, bottom-up. -/
def rewriteDeep (f : ZXDiagram 1 1 → ZXDiagram 1 1) : {m n : ℕ} → ZXDiagram m n → ZXDiagram m n
  | _, _, .wire => atOneOne f .wire
  | _, _, .empty => atOneOne f .empty
  | _, _, .zSpider m n α => atOneOne f (.zSpider m n α)
  | _, _, .xSpider m n α => atOneOne f (.xSpider m n α)
  | _, _, .cap => atOneOne f .cap
  | _, _, .cup => atOneOne f .cup
  | _, _, .swap => atOneOne f .swap
  | _, _, .compose d₁ d₂ => atOneOne f (.compose (rewriteDeep f d₁) (rewriteDeep f d₂))
  | _, _, .tensor d₁ d₂ => atOneOne f (.tensor (rewriteDeep f d₁) (rewriteDeep f d₂))

/-- A transformation of `ZXDiagram 1 1` that is correct up to a scalar stays correct when
applied at every one-input one-output subdiagram of a diagram of any arity: `ProjEq` is a
congruence for `compose` and `tensor`. -/
theorem rewriteDeep_projEq {f : ZXDiagram 1 1 → ZXDiagram 1 1}
    (hf : ∀ d, ProjEq (hom (f d)) (hom d)) {m n : ℕ} (d : ZXDiagram m n) :
    ProjEq (hom (rewriteDeep f d)) (hom d) := by
  induction d with
  | compose d₁ d₂ ih₁ ih₂ =>
    exact (atOneOne_projEq hf _).trans (compose_congr ih₁ ih₂)
  | tensor d₁ d₂ ih₁ ih₂ =>
    exact (atOneOne_projEq hf _).trans (tensor_congr ih₁ ih₂)
  | _ => exact atOneOne_projEq hf _

/-- The ZX optimiser at every wire count: `optimize` applied at every one-input one-output
subdiagram, bottom-up. -/
def optimizeCat {m n : ℕ} (d : ZXDiagram m n) : ZXDiagram m n :=
  rewriteDeep optimize d

/-- Correctness of the ZX optimiser at every wire count: the optimised diagram equals the input
in `ZXCat` up to a nonzero scalar. -/
theorem optimize_correct_cat {m n : ℕ} (d : ZXDiagram m n) :
    ProjEq (hom (optimizeCat d)) (hom d) :=
  rewriteDeep_projEq allPasses_cat d

/-- Correctness of `optimize` applied at the root of a diagram of any arity. -/
theorem optimizeAt_correct_cat {m n : ℕ} (d : ZXDiagram m n) :
    ProjEq (hom (atOneOne optimize d)) (hom d) :=
  atOneOne_projEq allPasses_cat d

/-- The single-qubit statement `optimize d ≃zx d`, as the case `m = n = 1` of
`optimizeAt_correct_cat`. -/
theorem optimize_correct_of_cat (d : ZXDiagram 1 1) : optimize d ≃zx d :=
  projEq_hom_iff.1 (optimizeAt_correct_cat d)

end ZXCat

end CatCrypt.Quantum.ZXCalculus
