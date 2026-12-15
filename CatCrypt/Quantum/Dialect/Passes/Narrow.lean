/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Dialect.Traits
public import CatCrypt.Quantum.Dialect.Cancel
public import CatCrypt.Quantum.Dialect.Passes.Basic

/-!
# Width narrowing from a supplied range invariant

An operation that is the identity when one of its controls is in the state zero is removed
when that control is a value known to be zero. The values known to be zero are the results of
the operations of a given set (allocations and resets); a range invariant of the input enters
as resets of the values it bounds, so the pass itself takes no hypothesis. The pass is written
over `Prog O` with the traits of the alphabet, so every front that reaches the value level
uses it.

## Main definitions

* `narrow`: the removal of the operations with a control known to be zero, the results of a
  removed operation replaced by its operands.

## Main results

* `resGo_narrow_le`: narrowing raises no cost component.
* `peakGo_narrow_le`: narrowing does not raise the peak number of live qubit values.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Dialect

/-- **Narrowing.** `zo` selects the operations whose results are zero values; `z` holds the
    values known to be zero. An operation that passes its qubits through, with a control position
    at a value of `z`, is removed and its results are replaced by its operands; the values it
    consumes otherwise leave `z`. The regions of a loop start from no knowledge; the arms of a
    conditional and the continuations keep `z`. -/
def narrow {O : Type} [OpSig O] [OpTraits O] (zo : O → Bool) : List ℕ → Prog O → Prog O
  | _, .done => .done
  | z, .op o ins outs k =>
      if zo o = true then .op o ins outs (narrow zo (outs ++ z) k)
      else if OpTraits.thru o = true ∧ OpSig.ins o = OpSig.outs o ∧ ins.length = outs.length ∧
          (OpTraits.ctrlPos o).any (fun i => decide (ins.getD i 0 ∈ z)) = true then
        substV (ren outs ins) (narrow zo (z ++ ((ins.zip outs).filter (·.1 ∈ z)).map (·.2)) k)
      else .op o ins outs (narrow zo (z.filter (· ∉ ins)) k)
  | z, .ifBit b t e js k => .ifBit b (narrow zo z t) (narrow zo z e) js (narrow zo z k)
  | z, .whileBit g b body cs k =>
      .whileBit (narrow zo [] g) b (narrow zo [] body) cs (narrow zo z k)

/-- **Narrowing raises no cost component.** -/
theorem resGo_narrow_le {O : Type} [OpSig O] [OpTraits O] (zo : O → Bool) (z : List ℕ)
    (p : Prog O) : Prog.resGo OpTraits.cost (narrow zo z p) ≤ Prog.resGo OpTraits.cost p := by
  induction p generalizing z with
  | done => exact le_rfl
  | op o ins outs k ih =>
      unfold narrow
      split_ifs
      · exact Res.add_le_add le_rfl (ih _)
      · rw [Prog.resGo_substV]; exact (ih _).trans (Res.right_le_add _ _)
      · exact Res.add_le_add le_rfl (ih _)
  | ifBit b t e js k iht ihe ihk =>
      exact Res.add_le_add (Res.sup_le_sup (iht z) (ihe z)) (ihk z)
  | whileBit g b body cs k ihg ihb ihk =>
      exact Res.add_le_add (Res.add_le_add (ihg []) (ihb [])) (ihk z)

/-- **Narrowing does not raise the peak** number of live qubit values. -/
theorem peakGo_narrow_le {O : Type} [OpSig O] [OpTraits O] (zo : O → Bool) (z : List ℕ)
    (p : Prog O) (c : ℕ) : peakGo c (narrow zo z p) ≤ peakGo c p := by
  induction p generalizing z c with
  | done => exact le_rfl
  | op o ins outs k ih =>
      unfold narrow
      split_ifs with h1 h2
      · have := ih (outs ++ z) (c - nQ (OpSig.ins o) + nQ (OpSig.outs o))
        simp only [peakGo]; omega
      · rw [Prog.peakGo_substV]
        have h3 := ih (z ++ ((ins.zip outs).filter (·.1 ∈ z)).map (·.2)) c
        have hq : nQ (OpSig.ins o) = nQ (OpSig.outs o) := by rw [h2.2.1]
        have h4 := Prog.peakGo_mono k (c := c) (d := c - nQ (OpSig.ins o) + nQ (OpSig.outs o))
          (by omega)
        simp only [peakGo]; omega
      · have := ih (z.filter (· ∉ ins)) (c - nQ (OpSig.ins o) + nQ (OpSig.outs o))
        simp only [peakGo]; omega
  | ifBit b t e js k iht ihe ihk =>
      have := iht z c; have := ihe z c; have := ihk z c
      simp only [narrow, peakGo]; omega
  | whileBit g b body cs k ihg ihb ihk =>
      have := ihg [] c; have := ihb [] c; have := ihk z c
      simp only [narrow, peakGo]; omega

end CatCrypt.Quantum.Dialect
