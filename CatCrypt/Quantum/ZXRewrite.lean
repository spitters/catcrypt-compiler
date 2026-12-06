/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXOptimizeCat
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# ZX calculus rewriting modulo monoidal coherence in `ZXCat`

A rewriting tactic for equations between morphisms of the category of ZX diagrams `ZXCat`
(`ZXCategory.lean`). The ZX rules are directed simp lemmas: spider fusion of Z- and X-spiders,
identity removal and the Pauli squares, each in a plain, a reassociated (`_assoc`) and, through
the collecting whisker lemmas, a whiskered form. The monoidal structure is handled in two parts.
A normal-form simp set moves whiskers of composites into composites of whiskers in collecting
direction (`W ◁ f ≫ W ◁ g` to `W ◁ (f ≫ g)`), expands whiskering by a tensor product and by the
unit into associators and unitors, and cancels inverse pairs, so that two rule instances that are
separated only by structural morphisms become adjacent. Mathlib's monoidal coherence tactic
`monoidal` then closes what remains up to associators and unitors.

The rules of the ZX calculus that hold in `ZXCat` only up to a nonzero scalar (colour change with
Hadamard boxes, π-copy, the Hadamard square, bialgebra) are relations `ZXCat.ProjEq`, not
equations; `zx_rw` rewrites inside the arguments of a `ProjEq` goal with the equational rules, and
the scalar rules close the result.

Search words: ZX calculus, rewriting, monoidal coherence, spider fusion, simp set.

## Main definitions

* `zx_simps`: `simp only` with the ZX rules and the normal-form set for whiskering, associators
  and unitors; `zx_simps [h₁, h₂]` adds lemmas.
* `zx_rw`: `zx_simps`, then `monoidal` on the remaining equation when it closes it.

## Main results

* `ZXCat.hom_tensor`: the tensor of diagrams is the tensor product in `ZXCat`.
* `ZXCat.spider_fusion_cat_assoc`, `ZXCat.x_spider_fusion_cat_assoc`,
  `ZXCat.z_identity_cat_assoc`, `ZXCat.x_identity_cat_assoc`, `ZXCat.pauliZGate_sq_cat_assoc`,
  `ZXCat.pauliXGate_sq_cat_assoc`: the reassociated rules.
* `ZXCat.hom_zSpider_pi_add_pi`, `ZXCat.hom_xSpider_pi_add_pi`: the phase `π + π` is `0`.
* `ZXCat.color_change_cat`, `ZXCat.pi_copy_cat`: colour change and π-copy as `ProjEq`.
* Test equations: `ZXCat.fuse_leftUnitor`, `ZXCat.fuse_assoc_whisker`,
  `ZXCat.fuse_tensor_rightUnitor`, `ZXCat.pauli_whisker_both`, `ZXCat.identity_tensor_assoc`,
  `ZXCat.fuse_pentagon`; the statements of `ZXCat.pauliZGate_sq_cat`,
  `ZXCat.pauliXGate_sq_cat` and `ZXCat.phase_cancel_cat` are closed by `zx_rw` as examples.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory

namespace CatCrypt.Quantum.ZXCalculus

open ZXDiagram

namespace ZXCat

/-! ## Unfolding of the tensor of diagrams -/

/-- Unfolding lemma of `hom` on `tensor`: the tensor of diagrams is the tensor product of
morphisms in `ZXCat`. -/
theorem hom_tensor {m₁ n₁ m₂ n₂ : ℕ} (d₁ : ZXDiagram m₁ n₁) (d₂ : ZXDiagram m₂ n₂) :
    hom (d₁ ⊗ᵈ d₂) = (hom d₁ ⊗ₘ hom d₂ : (⟨m₁⟩ ⊗ ⟨m₂⟩ : ZXCat) ⟶ ⟨n₁⟩ ⊗ ⟨n₂⟩) :=
  rfl

/-! ## The equational rules, reassociated -/

/-- Z-spider fusion followed by a further morphism. -/
theorem spider_fusion_cat_assoc (α β : ℝ) (m n k : ℕ) (hn : 0 < n) {c : ZXCat}
    (h : (⟨k⟩ : ZXCat) ⟶ c) :
    hom (.zSpider m n α) ≫ hom (.zSpider n k β) ≫ h = hom (.zSpider m k (α + β)) ≫ h := by
  rw [← Category.assoc, spider_fusion_cat α β m n k hn]

/-- X-spider fusion followed by a further morphism. -/
theorem x_spider_fusion_cat_assoc (α β : ℝ) (m n k : ℕ) (hn : 0 < n) {c : ZXCat}
    (h : (⟨k⟩ : ZXCat) ⟶ c) :
    hom (.xSpider m n α) ≫ hom (.xSpider n k β) ≫ h = hom (.xSpider m k (α + β)) ≫ h := by
  rw [← Category.assoc, x_spider_fusion_cat α β m n k hn]

/-- Z identity removal followed by a further morphism. -/
theorem z_identity_cat_assoc {c : ZXCat} (h : (⟨1⟩ : ZXCat) ⟶ c) :
    hom (.zSpider 1 1 0) ≫ h = h := by
  rw [z_identity_cat, Category.id_comp]

/-- X identity removal followed by a further morphism. -/
theorem x_identity_cat_assoc {c : ZXCat} (h : (⟨1⟩ : ZXCat) ⟶ c) :
    hom (.xSpider 1 1 0) ≫ h = h := by
  rw [x_identity_cat, Category.id_comp]

/-- The Pauli-Z square followed by a further morphism. -/
theorem pauliZGate_sq_cat_assoc {c : ZXCat} (h : (⟨1⟩ : ZXCat) ⟶ c) :
    hom pauliZGate ≫ hom pauliZGate ≫ h = h := by
  rw [← Category.assoc, pauliZGate_sq_cat, Category.id_comp]

/-- The Pauli-X square followed by a further morphism. -/
theorem pauliXGate_sq_cat_assoc {c : ZXCat} (h : (⟨1⟩ : ZXCat) ⟶ c) :
    hom pauliXGate ≫ hom pauliXGate ≫ h = h := by
  rw [← Category.assoc, pauliXGate_sq_cat, Category.id_comp]

/-- A Z-spider of phase `π + π` is the Z-spider of phase `0`. -/
theorem hom_zSpider_pi_add_pi (m n : ℕ) :
    hom (.zSpider m n (Real.pi + Real.pi)) = hom (.zSpider m n 0) :=
  hom_eq_iff.2 (zSpiderMatrix_pi_add_pi m n)

/-- An X-spider of phase `π + π` is the X-spider of phase `0`. -/
theorem hom_xSpider_pi_add_pi (m n : ℕ) :
    hom (.xSpider m n (Real.pi + Real.pi)) = hom (.xSpider m n 0) := by
  refine hom_eq_iff.2 ?_
  change hadamardTensor n * zSpiderMatrix m n (Real.pi + Real.pi) * hadamardTensor m =
    hadamardTensor n * zSpiderMatrix m n 0 * hadamardTensor m
  rw [zSpiderMatrix_pi_add_pi]

/-! ## The rules that hold up to a scalar -/

/-- π-copy in `ZXCat` up to a scalar: a π-phase X-spider before a Z-copy equals π-phase
X-spiders on both outputs after it. -/
theorem pi_copy_cat :
    ProjEq (hom (.zSpider 1 2 0) ≫
        (hom (.xSpider 1 1 Real.pi) ⊗ₘ hom (.xSpider 1 1 Real.pi) :
          (⟨1⟩ ⊗ ⟨1⟩ : ZXCat) ⟶ ⟨1⟩ ⊗ ⟨1⟩))
      (hom (.xSpider 1 1 Real.pi) ≫ hom (.zSpider 1 2 0)) :=
  projEq_hom_iff.2 pi_copy

/-- Colour change on one wire up to a scalar: an X-spider is a Z-spider between two Hadamard
boxes. -/
theorem color_change_cat (α : ℝ) :
    ProjEq (hom (.xSpider 1 1 α))
      (hom hadamardBox ≫ hom (.zSpider 1 1 α) ≫ hom hadamardBox) := by
  have hc : (1 + Complex.I) / ↑(Real.sqrt 2) ≠ 0 := by
    refine div_ne_zero (fun h => ?_) sqrt2_ne_zero
    simpa using congrArg Complex.re h
  refine ⟨(((1 + Complex.I) / ↑(Real.sqrt 2)) ^ 2)⁻¹, inv_ne_zero (pow_ne_zero 2 hc), ?_⟩
  change denote (.xSpider 1 1 α : ZXDiagram 1 1) = _ •
    (denote hadamardBox * denote (.zSpider 1 1 α : ZXDiagram 1 1) * denote hadamardBox)
  rw [color_change, hadamardBox_denote_eq, hadamardTensor_one_eq, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul]
  rw [mul_assoc (_⁻¹), ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul]

end ZXCat

/-- `simp only` with the ZX rules of `ZXCat` and the normal form for whiskering, associators and
unitors; extra lemmas go in brackets. -/
syntax (name := zxSimps) "zx_simps" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| zx_simps $[[$args,*]]?) => do
    let args := args.getD ⟨#[]⟩
    `(tactic| simp only [
      ZXCat.hom_compose, ZXCat.hom_tensor, ZXCat.hom_wire,
      ZXCat.spider_fusion_cat, ZXCat.spider_fusion_cat_assoc,
      ZXCat.x_spider_fusion_cat, ZXCat.x_spider_fusion_cat_assoc,
      ZXCat.z_identity_cat, ZXCat.z_identity_cat_assoc,
      ZXCat.x_identity_cat, ZXCat.x_identity_cat_assoc,
      ZXCat.hom_zSpider_pi_add_pi, ZXCat.hom_xSpider_pi_add_pi,
      ZXCat.pauliZGate_sq_cat, ZXCat.pauliZGate_sq_cat_assoc,
      ZXCat.pauliXGate_sq_cat, ZXCat.pauliXGate_sq_cat_assoc,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight,
      MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_whiskerLeft, MonoidalCategory.whiskerRight_id,
      MonoidalCategory.tensor_whiskerLeft, MonoidalCategory.whiskerRight_tensor,
      MonoidalCategory.whisker_assoc,
      Iso.hom_inv_id, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      Category.assoc, Category.id_comp, Category.comp_id,
      Nat.zero_lt_one, Nat.ofNat_pos, $args,*])

/-- Rewrites an equation of morphisms of `ZXCat` with `zx_simps`, then closes the remaining
equation by monoidal coherence when `monoidal` closes it. -/
syntax (name := zxRw) "zx_rw" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| zx_rw $[[$args,*]]?) => do
    let args := args.getD ⟨#[]⟩
    `(tactic| (zx_simps [$args,*]; try monoidal))

namespace ZXCat

/-! ## Test equations: a ZX rule together with a coherence step -/

/-- Spider fusion under the left unitor. -/
theorem fuse_leftUnitor (α β : ℝ) :
    (λ_ (⟨1⟩ : ZXCat)).inv ≫ 𝟙_ ZXCat ◁ (hom (.zSpider 1 1 α) ≫ hom (.zSpider 1 1 β)) ≫
      (λ_ (⟨1⟩ : ZXCat)).hom = hom (.zSpider 1 1 (α + β)) := by
  zx_rw

/-- Spider fusion across an associator: a spider on the last wire of `a ⊗ b ⊗ 1`, followed by
one whiskered by `a ⊗ b`. -/
theorem fuse_assoc_whisker (a b : ZXCat) (α β : ℝ) :
    (α_ a b ⟨1⟩).hom ≫ a ◁ b ◁ hom (.zSpider 1 1 α) ≫ (α_ a b ⟨1⟩).inv ≫
      (a ⊗ b) ◁ hom (.zSpider 1 1 β) = (a ⊗ b) ◁ hom (.zSpider 1 1 (α + β)) := by
  zx_rw

/-- Fusion of Z- and X-spiders on two parallel wires under the right unitor. -/
theorem fuse_tensor_rightUnitor (α β γ δ : ℝ) :
    (ρ_ _).inv ≫ ((hom (.zSpider 1 1 α) ⊗ₘ hom (.xSpider 1 1 γ)) ▷ 𝟙_ ZXCat) ≫
        ((hom (.zSpider 1 1 β) ⊗ₘ hom (.xSpider 1 1 δ)) ▷ 𝟙_ ZXCat) ≫ (ρ_ _).hom =
      (hom (.zSpider 1 1 (α + β)) ⊗ₘ hom (.xSpider 1 1 (γ + δ)) :
        (⟨1⟩ ⊗ ⟨1⟩ : ZXCat) ⟶ ⟨1⟩ ⊗ ⟨1⟩) := by
  zx_rw

/-- The Pauli-Z square on one wire between `a` and `b`, written with both whiskerings. -/
theorem pauli_whisker_both (a b : ZXCat) :
    (a ◁ hom pauliZGate) ▷ b ≫ (α_ a ⟨1⟩ b).hom ≫ a ◁ (hom pauliZGate ▷ b) =
      (α_ a ⟨1⟩ b).hom := by
  zx_rw

/-- Identity removal on one factor of a three-fold tensor, regrouped by the associator. -/
theorem identity_tensor_assoc (a c : ZXCat) (f : a ⟶ c) :
    (f ⊗ₘ hom (.zSpider 1 1 0)) ▷ (⟨1⟩ : ZXCat) ≫ (α_ c ⟨1⟩ ⟨1⟩).hom =
      (α_ a ⟨1⟩ ⟨1⟩).hom ≫ f ▷ ((⟨1⟩ : ZXCat) ⊗ ⟨1⟩) := by
  zx_rw

/-- Spider fusion on the last of four tensor factors, where the two bracketings of the
associators agree by the pentagon. -/
theorem fuse_pentagon (a b c : ZXCat) (α β : ℝ) :
    (α_ (a ⊗ b) c ⟨1⟩).hom ≫ (α_ a b (c ⊗ ⟨1⟩)).hom ≫
        a ◁ b ◁ c ◁ (hom (.zSpider 1 1 α) ≫ hom (.zSpider 1 1 β)) =
      ((α_ a b c).hom ▷ ⟨1⟩ ≫ (α_ a (b ⊗ c) ⟨1⟩).hom ≫ a ◁ (α_ b c ⟨1⟩).hom) ≫
        a ◁ b ◁ c ◁ hom (.zSpider 1 1 (α + β)) := by
  zx_rw

/-! ## Existing equations of `ZXCat` re-proved by the tactic -/

/-- The statement of `pauliZGate_sq_cat`, closed by `zx_rw`. -/
example : hom pauliZGate ≫ hom pauliZGate = 𝟙 (⟨1⟩ : ZXCat) := by
  zx_rw [pauliZGate]

/-- The statement of `pauliXGate_sq_cat`, closed by `zx_rw`. -/
example : hom pauliXGate ≫ hom pauliXGate = 𝟙 (⟨1⟩ : ZXCat) := by
  zx_rw [pauliXGate]

/-- The statement of `phase_cancel_cat`, closed by `zx_rw`. -/
example {α β : ℝ} (h : α + β = 0) (m n k : ℕ) (hn : 0 < n) :
    hom (.zSpider m n α) ≫ hom (.zSpider n k β) = hom (.zSpider m k 0) := by
  zx_rw [hn, h]

end ZXCat

end CatCrypt.Quantum.ZXCalculus
