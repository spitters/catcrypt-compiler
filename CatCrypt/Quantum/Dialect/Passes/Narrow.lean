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

* `narrowGo`: the removal of the operations with a control known to be zero, the results of a
  removed operation replaced by its operands, with the set of values that leave the region
  kept.
* `narrow`: `narrowGo` at the top level of a program.
* `narrowReads`: the values a program mentions.
* `exJoin`, `zoAR`, `exTop`: the probes.

## Main results

* `resGo_narrow_le`: narrowing raises no cost component.
* `narrow` keeps `exJoin` linear and still removes a controlled-not at a fresh control.
* `peakGo_narrow_le`: narrowing does not raise the peak number of live qubit values.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Dialect

/-- The values a program mentions: operands, branch bits, join sources and carry fields. -/
def narrowReads {O : Type} : Prog O → List ℕ
  | .done => []
  | .op _ ins _ k => ins ++ narrowReads k
  | .ifBit b t e js k =>
      b :: (js.map (·.thn) ++ js.map (·.els) ++ narrowReads t ++ narrowReads e ++ narrowReads k)
  | .whileBit g b body cs k =>
      b :: (cs.map (·.init) ++ cs.map (·.yld) ++ cs.map (·.exit) ++ narrowReads g ++
        narrowReads body ++ narrowReads k)

/-- **Narrowing with an escape set.** `zo` selects the operations whose results are zero
    values; `z` holds the values known to be zero; `esc` holds the values that are read
    outside the current region. An operation that passes its qubits through, with a control
    position at a value of `z` and no result in `esc`, is removed and its results are replaced
    by its operands in the rest of the region; the values it consumes otherwise leave `z`.
    The arms of a conditional escape through the join sources; the guard of a loop escapes
    through everything the body and the continuation read, and the body through the values it
    yields. The regions of a loop start from no knowledge; the arms of a conditional and the
    continuations keep `z`. -/
def narrowGo {O : Type} [OpSig O] [OpTraits O] (zo : O → Bool) :
    List ℕ → List ℕ → Prog O → Prog O
  | _, _, .done => .done
  | esc, z, .op o ins outs k =>
      if zo o = true then .op o ins outs (narrowGo zo esc (outs ++ z) k)
      else if OpTraits.thru o = true ∧ OpSig.ins o = OpSig.outs o ∧ ins.length = outs.length ∧
          (OpTraits.ctrlPos o).any (fun i => decide (ins.getD i 0 ∈ z)) = true ∧
          (outs.all fun x => decide (x ∉ esc)) = true then
        substV (ren outs ins)
          (narrowGo zo esc (z ++ ((ins.zip outs).filter (·.1 ∈ z)).map (·.2)) k)
      else .op o ins outs (narrowGo zo esc (z.filter (· ∉ ins)) k)
  | esc, z, .ifBit b t e js k =>
      .ifBit b (narrowGo zo (js.map (·.thn)) z t) (narrowGo zo (js.map (·.els)) z e) js
        (narrowGo zo esc z k)
  | esc, z, .whileBit g b body cs k =>
      .whileBit
        (narrowGo zo (b :: (cs.map (·.exit) ++ narrowReads body ++ narrowReads k)) [] g) b
        (narrowGo zo (cs.map (·.yld)) [] body) cs (narrowGo zo esc z k)

/-- **Narrowing.** The pass at the top level of a program, where no value escapes. -/
def narrow {O : Type} [OpSig O] [OpTraits O] (zo : O → Bool) (z : List ℕ) (p : Prog O) :
    Prog O :=
  narrowGo zo [] z p

/-- Narrowing with an escape set raises no cost component. -/
theorem resGo_narrowGo_le {O : Type} [OpSig O] [OpTraits O] (zo : O → Bool) (esc z : List ℕ)
    (p : Prog O) : Prog.resGo OpTraits.cost (narrowGo zo esc z p) ≤ Prog.resGo OpTraits.cost p := by
  induction p generalizing esc z with
  | done => exact le_rfl
  | op o ins outs k ih =>
      unfold narrowGo
      split_ifs
      · exact Res.add_le_add le_rfl (ih _ _)
      · rw [Prog.resGo_substV]; exact (ih _ _).trans (Res.right_le_add _ _)
      · exact Res.add_le_add le_rfl (ih _ _)
  | ifBit b t e js k iht ihe ihk =>
      exact Res.add_le_add (Res.sup_le_sup (iht _ z) (ihe _ z)) (ihk esc z)
  | whileBit g b body cs k ihg ihb ihk =>
      exact Res.add_le_add (Res.add_le_add (ihg _ []) (ihb _ [])) (ihk esc z)

/-- **Narrowing raises no cost component.** -/
theorem resGo_narrow_le {O : Type} [OpSig O] [OpTraits O] (zo : O → Bool) (z : List ℕ)
    (p : Prog O) : Prog.resGo OpTraits.cost (narrow zo z p) ≤ Prog.resGo OpTraits.cost p :=
  resGo_narrowGo_le zo [] z p

/-- Narrowing with an escape set does not raise the peak number of live qubit values. -/
theorem peakGo_narrowGo_le {O : Type} [OpSig O] [OpTraits O] (zo : O → Bool) (esc z : List ℕ)
    (p : Prog O) (c : ℕ) : peakGo c (narrowGo zo esc z p) ≤ peakGo c p := by
  induction p generalizing esc z c with
  | done => exact le_rfl
  | op o ins outs k ih =>
      unfold narrowGo
      split_ifs with h1 h2
      · have := ih esc (outs ++ z) (c - nQ (OpSig.ins o) + nQ (OpSig.outs o))
        simp only [peakGo]; omega
      · rw [Prog.peakGo_substV]
        have h3 := ih esc (z ++ ((ins.zip outs).filter (·.1 ∈ z)).map (·.2)) c
        have hq : nQ (OpSig.ins o) = nQ (OpSig.outs o) := by rw [h2.2.1]
        have h4 := Prog.peakGo_mono k (c := c) (d := c - nQ (OpSig.ins o) + nQ (OpSig.outs o))
          (by omega)
        simp only [peakGo]; omega
      · have := ih esc (z.filter (· ∉ ins)) (c - nQ (OpSig.ins o) + nQ (OpSig.outs o))
        simp only [peakGo]; omega
  | ifBit b t e js k iht ihe ihk =>
      have := iht (js.map (·.thn)) z c; have := ihe (js.map (·.els)) z c; have := ihk esc z c
      simp only [narrowGo, peakGo]; omega
  | whileBit g b body cs k ihg ihb ihk =>
      have := ihg (b :: (cs.map (·.exit) ++ narrowReads body ++ narrowReads k)) [] c
      have := ihb (cs.map (·.yld)) [] c; have := ihk esc z c
      simp only [narrowGo, peakGo]; omega

/-- **Narrowing does not raise the peak** number of live qubit values. -/
theorem peakGo_narrow_le {O : Type} [OpSig O] [OpTraits O] (zo : O → Bool) (z : List ℕ)
    (p : Prog O) (c : ℕ) : peakGo c (narrow zo z p) ≤ peakGo c p :=
  peakGo_narrowGo_le zo [] z p c

/-! ### Probes -/

/-- A conditional whose arms consume two fresh qubits and join them. -/
def exJoin : VProg :=
  .op (Sum.inl .alloc) [] [0] <| .op (Sum.inl .alloc) [] [1] <|
  .op (Sum.inr (.const true)) [] [2] <|
  .ifBit 2 (.op (Sum.inl (.gate 2 (.cx 0 1))) [0, 1] [3, 4] .done)
    (.op (Sum.inl (.gate 2 (.swap 0 1))) [0, 1] [5, 6] .done)
    [⟨.qubit, 7, 3, 5⟩, ⟨.qubit, 8, 4, 6⟩] .done

/-- The operations whose results are zero values: allocations and resets. -/
def zoAR : VOp → Bool
  | .inl .alloc => true
  | .inl .reset => true
  | _ => false

example : Linear exJoin := by decide +kernel

example : Linear (narrow zoAR [] exJoin) := by decide +kernel

/-- The number of operations of a program. -/
def opCount {O : Type} : Prog O → ℕ
  | .done => 0
  | .op _ _ _ k => opCount k + 1
  | .ifBit _ t e _ k => opCount t + opCount e + opCount k + 1
  | .whileBit g _ body _ k => opCount g + opCount body + opCount k + 1

/-- A controlled-not at a fresh control, at the top level. -/
def exTop : VProg :=
  .op (Sum.inl .alloc) [] [0] <| .op (Sum.inl .alloc) [] [1] <|
  .op (Sum.inl (.gate 2 (.cx 0 1))) [0, 1] [2, 3] <|
  .op (Sum.inl .release) [2] [] <| .op (Sum.inl .release) [3] [] .done

example : Linear exTop ∧ Linear (narrow zoAR [] exTop) ∧
    opCount (narrow zoAR [] exTop) + 1 = opCount exTop := by decide +kernel

end CatCrypt.Quantum.Dialect
