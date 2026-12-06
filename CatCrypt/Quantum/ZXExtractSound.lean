/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXExtractCnot
public import CatCrypt.Quantum.ZXExtractTerminal
public import CatCrypt.Quantum.ZXGraphCircuitDenote

/-!
# Soundness of the frontier extractor

`extractFrontier fuel g = some c` means the loop reached a terminal graph,
having peeled the gates of `c` off `g` one step at a time. Each step preserves
the denotation up to a nonzero scalar against the gates it emits
(`extractStep_sound`), the terminal graph denotes a nonzero multiple of the
identity (`graphDenote_of_zeroIsolated_isTerminal`), and the reset of the
isolated residues that precedes each step is a nonzero scalar as well
(`graphEquiv_zeroIsolated`). Composed along the loop, the denotation of `g`
is a nonzero multiple of the matrix of `c`.

## Main results

* `extractLoop_sound`: the loop's invariant, over its accumulator.
* `extractFrontier_sound`: `graphDenote g.toZXGraph = k • circuitUnitaryN c`.
* `extractFrontier_graphEquiv`: the same as `GraphEquiv` against the circuit's
  own graph, the shape `zxCompile` consumes.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.Optimization.ZXBridge
open CatCrypt.Quantum.ZXGraph.Builder

variable {n : ℕ}

lemma circuitUnitaryN_ofList_nil :
    circuitUnitaryN (Circuit.ofList ([] : List (Gate n))) = 1 := rfl

/-- **The loop's invariant.** A successful loop from `g` with accumulator `acc`
    answers `gs' ++ acc`, and `g` denotes a nonzero multiple of the matrix of
    `gs'`. -/
theorem extractLoop_sound : ∀ (fuel : ℕ) (g : ResGraph n n) (acc gs : List (Gate n)),
    extractLoop fuel g acc = some gs →
      ∃ gs' : List (Gate n), gs = gs' ++ acc ∧
        ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph = k • circuitUnitaryN (Circuit.ofList gs')
  | 0, _, _, _, h => by
    rw [extractLoop_zero] at h
    exact absurd h (by simp)
  | fuel + 1, g, acc, gs, h => by
    rw [extractLoop_succ] at h
    cases hz : zeroIsolated g with
    | none => rw [hz] at h; exact absurd h (by simp)
    | some g' =>
      rw [hz] at h
      dsimp only at h
      obtain ⟨c, hc, hcg⟩ := graphEquiv_zeroIsolated g g' hz
      by_cases ht : isTerminal g' = true
      · rw [ite_eq_left ht] at h
        obtain rfl := Option.some.inj h
        obtain ⟨k, hk, hk1⟩ := graphDenote_of_zeroIsolated_isTerminal g g' hz ht
        refine ⟨[], (List.nil_append acc).symm, c * k, mul_ne_zero hc hk, ?_⟩
        rw [circuitUnitaryN_ofList_nil, hcg, hk1, smul_smul]
      · rw [ite_eq_right ht] at h
        cases hs : extractStep g' with
        | none => rw [hs] at h; exact absurd h (by simp)
        | some p =>
          obtain ⟨gs₁, g''⟩ := p
          rw [hs] at h
          obtain ⟨gs', rfl, k, hk, hkU⟩ := extractLoop_sound fuel _ _ _ h
          obtain ⟨k₂, hk₂, hstep⟩ := extractStep_sound g' g'' gs₁ hs
          refine ⟨gs' ++ gs₁, (List.append_assoc _ _ _).symm, c * (k₂ * k),
            mul_ne_zero hc (mul_ne_zero hk₂ hk), ?_⟩
          rw [circuitUnitaryN_ofList_append, hcg, hstep, hkU, Matrix.mul_smul, smul_smul,
            smul_smul, mul_assoc]

/-- **The extractor is sound.** The graph denotes a nonzero multiple of the
    matrix of the circuit it extracts. -/
theorem extractFrontier_sound (fuel : ℕ) (g : ResGraph n n) (c : Circuit n)
    (h : extractFrontier fuel g = some c) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph = k • circuitUnitaryN c := by
  rw [extractFrontier, Option.map_eq_some_iff] at h
  obtain ⟨gs, hgs, rfl⟩ := h
  obtain ⟨gs', hgs', k, hk, hkU⟩ := extractLoop_sound fuel g [] gs hgs
  rw [List.append_nil] at hgs'
  subst hgs'
  exact ⟨k, hk, hkU⟩

/-- The extracted circuit's graph and the input graph agree up to a nonzero
    scalar. -/
theorem extractFrontier_graphEquiv (fuel : ℕ) (g : ResGraph n n) (c : Circuit n)
    (h : extractFrontier fuel g = some c) :
    GraphEquiv (graphDenote (circuitToGraph c)) (graphDenote g.toZXGraph) := by
  obtain ⟨k, hk, hkU⟩ := extractFrontier_sound fuel g c h
  refine ⟨circuitScalar c * k⁻¹, mul_ne_zero (circuitScalar_ne_zero c) (inv_ne_zero hk), ?_⟩
  rw [graphDenote_circuitToGraph, hkU, smul_smul, mul_assoc, inv_mul_cancel₀ hk, mul_one]

end CatCrypt.Quantum.ZXGraph
