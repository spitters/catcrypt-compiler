/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXExtractStep
public import CatCrypt.Quantum.ZXRowAdd

/-!
# Soundness of the `CNOT` steps and of `extractStep`

`cnotAt` is sound by `graphDenote_rowAdd`; the residue rewrite `rowAddR` adds
residue `4` where `rowAdd` adds `π`, so the two agree under `graphDenote`
through `graphDenote_congr_exp`. A `CnotChain` — the shape the swap and the
elimination pass produce — is a sequence of `cnotAt` steps, and `extractStep`
answers what one of the residue steps or a `CnotChain` answers
(`ExtractGraph.extractStepT_cases`). Each is `StepSound`: the graph before
denotes the emitted circuit applied to the graph after, up to a nonzero
scalar.

## Main results

* `StepSound` — the soundness relation between a graph, a gate list and the
  graph after.
* `cnotAt_sound`, `cnotChain_stepSound`, `extractStep_sound`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Optimization.ZXBridge
open CatCrypt.Quantum.Programs.Qubit (cnot)

variable {n : ℕ}

/-! ## The soundness relation -/

/-- `g` denotes the circuit `gs` applied to `g'`, up to a nonzero scalar. -/
def StepSound (g : ResGraph n n) (gs : List (Gate n)) (g' : ResGraph n n) : Prop :=
  ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph
    = k • (circuitUnitaryN (Circuit.ofList gs) * graphDenote g'.toZXGraph)

lemma stepSound_nil (g : ResGraph n n) : StepSound g [] g :=
  ⟨1, one_ne_zero, by simp [Circuit.ofList, circuitUnitaryN]⟩

/-- Two sound steps in sequence are a sound step, the second's gates first. -/
lemma stepSound_trans {g g₁ g₂ : ResGraph n n} {gs₁ gs₂ : List (Gate n)}
    (h₁ : StepSound g gs₁ g₁) (h₂ : StepSound g₁ gs₂ g₂) : StepSound g (gs₂ ++ gs₁) g₂ := by
  obtain ⟨k₁, hk₁, e₁⟩ := h₁
  obtain ⟨k₂, hk₂, e₂⟩ := h₂
  refine ⟨k₁ * k₂, mul_ne_zero hk₁ hk₂, ?_⟩
  rw [circuitUnitaryN_ofList_append, e₁, e₂, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-! ## `CNOT` -/

lemma cnotGates_unitary (c t : Fin n) (hct : c ≠ t) :
    circuitUnitaryN (Circuit.ofList [Gate.CNOT c t]) = embedGate2 n c t cnot hct := by
  simp only [Circuit.ofList, circuitUnitaryN, gateEmbedding, dite_eq_right hct, Matrix.one_mul]

/-- The residue row operation and the real one have the same denotation: the
    residue `4` it adds is the `π` the real one adds. -/
lemma graphDenote_rowAddR (g : ResGraph n n) (c : Fin n) (fc ft : Fin (n + n + g.numInterior)) :
    graphDenote (rowAddR g c fc ft).toZXGraph = graphDenote (rowAdd g.toZXGraph c fc ft) := by
  have key : ∀ i : Fin g.numInterior,
      Complex.exp (Complex.I *
          ((phaseOfResidue
            (if n + n + i.val = ft.val ∧ g.adj fc ft = true then g.phase i + 4
              else g.phase i) : ℝ) : ℂ))
        = Complex.exp (Complex.I *
          ((if n + n + i.val = ft.val ∧ g.adj fc ft = true then
              phaseOfResidue (g.phase i) + Real.pi
            else phaseOfResidue (g.phase i) : ℝ) : ℂ)) := by
    intro i
    by_cases hc : n + n + i.val = ft.val ∧ g.adj fc ft = true
    · rw [ite_eq_left hc, ite_eq_left hc, expPhase_phaseOfResidue_add, Complex.ofReal_add, mul_add,
        Complex.exp_add]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc]
  exact graphDenote_congr_exp _ _ rfl (fun i j => rfl) (fun v hv => key _)

/-- **`cnotAt` is sound.** -/
theorem cnotAt_sound (g g' : ResGraph n n) (c t : Fin n) (gs : List (Gate n))
    (h : cnotAt g c t = some (gs, g')) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph
      = k • (circuitUnitaryN (Circuit.ofList gs) * graphDenote g'.toZXGraph) := by
  by_cases hct : c = t
  · simp [cnotAt, hct] at h
  · simp only [cnotAt, ite_eq_right hct, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨fc, hfc, ft, hft, h⟩ := h
    split at h
    · exact absurd h (by simp)
    · rename_i hne1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hfcs := frontOf_spec g c fc hfc
      have hfts := frontOf_spec g t ft hft
      have hne : fc ≠ ft := fun e => hne1 (Or.inl e)
      have hrc : residueAt g fc = 0 := not_not.mp fun e => hne1 (Or.inr e)
      obtain ⟨k, hk, hden⟩ := graphDenote_rowAdd g.toZXGraph c t hct fc ft hfcs.1 hfts.1 hne
        (toZXGraph_phase_eq_zero g hfcs.1 hrc) hfcs.2 hfts.2
      refine ⟨k, hk, ?_⟩
      rw [cnotGates_unitary c t hct, graphDenote_rowAddR]
      exact hden

lemma cnotAt_stepSound {g g' : ResGraph n n} {c t : Fin n} {gs : List (Gate n)}
    (h : cnotAt g c t = some (gs, g')) : StepSound g gs g' :=
  cnotAt_sound g g' c t gs h

/-! ## Sequences of `CNOT` steps -/

/-- **A `CNOT` sequence is sound.** -/
lemma cnotChain_stepSound {g g' : ResGraph n n} {gs : List (Gate n)} (h : CnotChain g gs g') :
    StepSound g gs g' := by
  induction h with
  | nil g => exact stepSound_nil g
  | cons hc _ ih => exact stepSound_trans (cnotAt_stepSound hc) ih

/-! ## One step -/

/-- **`extractStep` is sound.** The step on the arrays answers what a residue
    step or a `CNOT` sequence answers on the graph, and each of those is
    sound. -/
theorem extractStep_sound (g g' : ResGraph n n) (gs : List (Gate n))
    (h : extractStep g = some (gs, g')) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph
      = k • (circuitUnitaryN (Circuit.ofList gs) * graphDenote g'.toZXGraph) := by
  rw [extractStep, Option.map_eq_some_iff] at h
  obtain ⟨⟨gs₀, x'⟩, hx, he⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have hg := ExtractGraph.ofGraph_g g
  rcases ExtractGraph.extractStepT_cases hx with ⟨q, hq⟩ | ⟨q, hq⟩ | ⟨c, t, hq⟩ | ⟨c, t, hq⟩ | hq
  · rw [hg] at hq
    exact unfuseAt_sound g x'.g q _ hq
  · rw [hg] at hq
    exact wirePhaseAt_sound g x'.g q _ hq
  · rw [hg] at hq
    exact uncrossAt_sound g x'.g c t _ hq
  · rw [hg] at hq
    exact frontEdgeAt_sound g x'.g c t _ hq
  · rw [hg] at hq
    exact cnotChain_stepSound hq

end CatCrypt.Quantum.ZXGraph
