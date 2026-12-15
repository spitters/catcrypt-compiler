/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Dialect.Traits
public import CatCrypt.Quantum.Dialect.Cancel

/-!
# Facts shared by the passes over the value level

## Main results

* `Prog.resGo_substV`: a renaming of values leaves the cost components unchanged.
* `Prog.peakGo_substV`: a renaming of values leaves the peak of live qubit values unchanged.
* `Prog.peakGo_mono`: the peak of live qubit values is monotone in the starting count.
* `Res.right_le_add`: a sum of components is at least its right summand.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Dialect

/-- A renaming of values leaves the cost components unchanged. -/
theorem Prog.resGo_substV {O : Type} (cost : O → Res) (f : ℕ → ℕ) (p : Prog O) :
    Prog.resGo cost (substV f p) = Prog.resGo cost p := by
  induction p with
  | done => simp [substV, Prog.resGo]
  | op o ins outs k ih => simp [substV, Prog.resGo, ih]
  | ifBit b t e js k iht ihe ihk => simp [substV, Prog.resGo, iht, ihe, ihk]
  | whileBit g b body cs k ihg ihb ihk => simp [substV, Prog.resGo, ihg, ihb, ihk]

/-- A renaming of values leaves the peak number of live qubit values unchanged. -/
theorem Prog.peakGo_substV {O : Type} [OpSig O] (f : ℕ → ℕ) (p : Prog O) (c : ℕ) :
    peakGo c (substV f p) = peakGo c p := by
  induction p generalizing c with
  | done => simp [substV, peakGo]
  | op o ins outs k ih => simp [substV, peakGo, ih]
  | ifBit b t e js k iht ihe ihk => simp [substV, peakGo, iht, ihe, ihk]
  | whileBit g b body cs k ihg ihb ihk => simp [substV, peakGo, ihg, ihb, ihk]

/-- The peak number of live qubit values is monotone in the starting count. -/
theorem Prog.peakGo_mono {O : Type} [OpSig O] (p : Prog O) {c d : ℕ} (h : c ≤ d) :
    peakGo c p ≤ peakGo d p := by
  induction p generalizing c d with
  | done => simpa [peakGo] using h
  | op o ins outs k ih =>
      have := ih (c := c - nQ (OpSig.ins o) + nQ (OpSig.outs o))
        (d := d - nQ (OpSig.ins o) + nQ (OpSig.outs o)) (by omega)
      simp only [peakGo]; omega
  | ifBit b t e js k iht ihe ihk =>
      have := iht h; have := ihe h; have := ihk h
      simp only [peakGo]; omega
  | whileBit g b body cs k ihg ihb ihk =>
      have := ihg h; have := ihb h; have := ihk h
      simp only [peakGo]; omega

/-- The sum is at least its right summand. -/
theorem Res.right_le_add (a b : Res) : b ≤ a.add b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Res.add] <;> omega

end CatCrypt.Quantum.Dialect
