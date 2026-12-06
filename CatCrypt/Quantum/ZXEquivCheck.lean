/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXResGraph
public import CatCrypt.Quantum.ZXGraphCircuitDenote

/-!
# A one-sided equivalence check for circuits

Two circuits are compared through their ZX graphs. `ResGraph.beq` decides
equality of the residue representation, `beq_sound` carries that to equality of
denotations, and `unitaryDenote_eq_of_graphEquiv` carries it to equality of
unitary channels.

The check is one-sided: `true` means the channels agree, and `false` means the
comparison did not identify them, not that they differ. Deciding the negative is
completeness, which is not claimed.

The residue representation of a circuit's graph is an argument rather than
something computed here. Producing it is the reduction's job; the check is
stated against whatever produces it, so a better reduction sharpens the check
without changing its statement.

## Main definitions

* `zxEquivCheck` — the decidable comparison two circuits are checked with.

## Main results

* `unitaryDenote_eq_of_zxEquivCheck` — circuits whose graphs pass the check have
  the same unitary channel.
* `zxEquivCheckReduced`, `unitaryDenote_eq_of_zxEquivCheckReduced` — reduce
  both graphs first, then compare; the scalar the reductions introduce cancels.
* `zxEquivCheck_self` — the check accepts a graph against itself, so it is not
  vacuously false.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph.Builder

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity

variable {n : ℕ}

/-- The comparison two circuits are checked with. -/
def zxEquivCheck (g h : ResGraph n n) : Bool := g.beq h

/-- **Circuits whose graphs pass the check have the same unitary channel.**
    `g₁` and `g₂` are residue representations of the two graphs; the hypotheses
    say each denotes what its circuit's graph denotes. -/
theorem unitaryDenote_eq_of_zxEquivCheck (c₁ c₂ : Circuit n) (g₁ g₂ : ResGraph n n)
    (h₁ : graphDenote g₁.toZXGraph = graphDenote (circuitToGraph c₁))
    (h₂ : graphDenote g₂.toZXGraph = graphDenote (circuitToGraph c₂))
    (hb : zxEquivCheck g₁ g₂ = true) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  refine unitaryDenote_eq_of_graphEquiv c₁ c₂ 1 ?_
  rw [one_smul, ← h₁, ← h₂]
  exact beq_sound g₁ g₂ hb

/-- The check accepts a graph against itself. -/
@[simp] theorem zxEquivCheck_self (g : ResGraph n n) : zxEquivCheck g g = true := by
  rw [zxEquivCheck, ResGraph.beq, dite_eq_left rfl]
  simp

/-! ## The check that reduces first

Comparing the graphs as given only identifies circuits whose translations
already agree. Reducing both first is what gives the check its reach, and the
reduction's soundness is what keeps the conclusion. -/

/-- Reduce both graphs, then compare. -/
def zxEquivCheckReduced (fuel : ℕ) (g h : ResGraph n n) : Bool :=
  zxEquivCheck (reduce fuel g) (reduce fuel h)

/-- **Circuits whose reduced graphs agree have the same unitary channel.** The
    scalar the two reductions introduce cancels, which is why no hypothesis
    about it is needed. -/
theorem unitaryDenote_eq_of_zxEquivCheckReduced (fuel : ℕ) (c₁ c₂ : Circuit n)
    (g₁ g₂ : ResGraph n n)
    (h₁ : graphDenote g₁.toZXGraph = graphDenote (circuitToGraph c₁))
    (h₂ : graphDenote g₂.toZXGraph = graphDenote (circuitToGraph c₂))
    (hb : zxEquivCheckReduced fuel g₁ g₂ = true) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  obtain ⟨d₁, hd₁, he₁⟩ := graphEquiv_reduce fuel g₁
  obtain ⟨d₂, hd₂, he₂⟩ := graphEquiv_reduce fuel g₂
  have hcmp : graphDenote (reduce fuel g₁).toZXGraph = graphDenote (reduce fuel g₂).toZXGraph :=
    beq_sound _ _ hb
  rw [he₁, he₂] at hcmp
  refine unitaryDenote_eq_of_graphEquiv c₁ c₂ (d₁⁻¹ * d₂) ?_
  rw [← h₁, ← h₂]
  refine smul_right_injective _ hd₁ ?_
  show d₁ • graphDenote g₁.toZXGraph = d₁ • ((d₁⁻¹ * d₂) • graphDenote g₂.toZXGraph)
  rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hd₁, one_mul]
  exact hcmp

end CatCrypt.Quantum.ZXGraph.Builder
