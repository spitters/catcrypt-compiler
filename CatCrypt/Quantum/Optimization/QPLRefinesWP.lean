/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.PassRefinesWP
public import CatCrypt.Quantum.HQPL

/-!
# QPL programs and their circuits as refinement squares

A measurement-free QPL program `p` on `n` qubits returning `()` denotes a channel of dimension
`2 ^ n`, a horizontal arrow of the level of channels (`PassRefinesWP.circuitH` for circuits).
The circuit `QPL.toCircuit p h` of such a program has the same channel as the program
(`toCircuit_denote`), so the square of the channel level with top the program, bottom the
circuit and identity vertical arrows holds in both directions. Squares along identity arrows
paste vertically, so the optimizer and every list of named passes, applied to the circuit of
the program, refine the program.

The lowering of an HQPL program to QPL preserves the denotation (`lowerHQPL_denote`), so it
gives squares in both directions as well; with the circuit of the lowering this is the chain
HQPL, QPL, circuit.

## Main results

* `toUnitaryTree_compile`, `toCircuit_denote`: the circuit of a measurement-free QPL program
  denotes the channel of the program.
* `qplRefines_toCircuit`, `qplRefines_toCircuit_symm`: the squares between the program and its
  circuit.
* `optimize_qplRefines`: the optimized circuit of a program refines the program.
* `lowerHQPL_sq`, `hqplCircuit_sq`: the squares of the lowering of an HQPL program, and of
  the circuit of the lowering.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.HQPL
open CatCrypt.Quantum.QPLToCircuit CatCrypt.Quantum.QPL
open CatCrypt.Quantum.Optimization.PassRefinesWP
open CatCrypt.Refinement CatCrypt.Refinement.WRPLevelsQuantum

noncomputable section

namespace CatCrypt.Quantum.Optimization.QPLRefinesWP

variable {n : ℕ}

/-- The channel of a QPL program: its denotation as a horizontal arrow of the channel level. -/
abbrev qplH (p : QPL n Unit) :
    WRPLevels.HHom (channelFamily (2 ^ n)) (chanObj (2 ^ n)) (chanObj (2 ^ n)) :=
  .mk p.denote

/-- The compiled computation of the unitary tree of a measurement-free program is its
denotation. -/
theorem toUnitaryTree_compile (p : QPL n Unit) (h : p.isMeasFree) :
    (p.toUnitaryTree h).compile = p.denote := by
  induction p with
  | ret a => cases a; simp [QPL.toUnitaryTree, UnitaryTree.compile, UnitaryTree.toQTree]
  | gate g k ih =>
    have hk : k.isMeasFree := h
    have := ih hk
    simp only [QPL.toUnitaryTree, UnitaryTree.compile, UnitaryTree.toQTree, QTree.compile,
      XQPL.denote_gate]
    congr 1
    funext u
    cases u
    exact this
  | meas i kt kf => exact absurd h (by simp [XQPL.isMeasFree])
  | custom e _ => exact e.elim
  | fail => exact absurd h id

/-- The circuit of a measurement-free QPL program denotes the channel of the program. -/
theorem toCircuit_denote (p : QPL n Unit) (h : p.isMeasFree) :
    unitaryDenote (p.toCircuit h) = p.denote := by
  rw [QPL.toCircuit, UnitaryTree.toCircuit_correct, toUnitaryTree_compile]

/-- The square with top the program, bottom its circuit and identity vertical arrows. -/
theorem qplRefines_toCircuit (p : QPL n Unit) (h : p.isMeasFree) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (qplH p) (𝟙 (chanObj (2 ^ n)))
      (𝟙 (chanObj (2 ^ n))) (circuitH (p.toCircuit h)) :=
  (sq_id_iff _ _).2 (toCircuit_denote p h).symm

/-- The square with top the circuit of the program, bottom the program. -/
theorem qplRefines_toCircuit_symm (p : QPL n Unit) (h : p.isMeasFree) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (circuitH (p.toCircuit h)) (𝟙 (chanObj (2 ^ n)))
      (𝟙 (chanObj (2 ^ n))) (qplH p) :=
  (sq_id_iff _ _).2 (toCircuit_denote p h)

/-- Squares along identity arrows compose, from a program to a circuit and from that circuit to
another. -/
theorem sq_trans_id {a b c : WRPLevels.HHom (channelFamily (2 ^ n)) (chanObj (2 ^ n))
    (chanObj (2 ^ n))}
    (h₁ : WRPLevels.Sq (channelFamily (2 ^ n)) a (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n))) b)
    (h₂ : WRPLevels.Sq (channelFamily (2 ^ n)) b (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n))) c) :
    WRPLevels.Sq (channelFamily (2 ^ n)) a (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n))) c := by
  have h := WRPLevels.Sq.vcomp h₁ h₂
  rwa [show WRPTransformers.VHom.comp (𝟙 (chanObj (2 ^ n))) (𝟙 (chanObj (2 ^ n))) =
    𝟙 (chanObj (2 ^ n)) from CategoryTheory.Category.id_comp (obj := WRPTransformers.Obj) _] at h

/-- The optimized circuit of a measurement-free program refines the program, at every level of
the optimizer. -/
theorem optimize_qplRefines (level : Optimization.FullOptimizer.OptLevel) (p : QPL n Unit)
    (h : p.isMeasFree) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (qplH p) (𝟙 (chanObj (2 ^ n)))
      (𝟙 (chanObj (2 ^ n))) (circuitH (Optimization.FullOptimizer.fullOptimize level
        (p.toCircuit h))) :=
  sq_trans_id (qplRefines_toCircuit p h)
    (fullOptimize_passRefines level (p.toCircuit h)).1

/-- The optimized circuit of a program, after any list of named passes, refines the program. -/
theorem runNamed_qplRefines (ps : List (Optimization.PassPipeline.NamedPass n)) (p : QPL n Unit)
    (h : p.isMeasFree) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (qplH p) (𝟙 (chanObj (2 ^ n)))
      (𝟙 (chanObj (2 ^ n))) (circuitH (Optimization.PassPipeline.runNamed ps (p.toCircuit h))) :=
  sq_trans_id (qplRefines_toCircuit p h) (runNamed_passRefines ps (p.toCircuit h)).1

/-! ## HQPL -/

/-- The channel of an HQPL program. -/
abbrev hqplH (p : HQPLProg n Unit) :
    WRPLevels.HHom (channelFamily (2 ^ n)) (chanObj (2 ^ n)) (chanObj (2 ^ n)) :=
  .mk (XQPL.denote p)

/-- The lowering of an HQPL program to QPL gives a square, top the program, bottom the
lowering. -/
theorem lowerHQPL_sq (p : HQPLProg n Unit) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (hqplH p) (𝟙 (chanObj (2 ^ n)))
      (𝟙 (chanObj (2 ^ n))) (qplH (lowerHQPL p)) :=
  (sq_id_iff _ _).2 (lowerHQPL_denote p).symm

/-- The square in the other direction. -/
theorem lowerHQPL_sq_symm (p : HQPLProg n Unit) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (qplH (lowerHQPL p)) (𝟙 (chanObj (2 ^ n)))
      (𝟙 (chanObj (2 ^ n))) (hqplH p) :=
  (sq_id_iff _ _).2 (lowerHQPL_denote p)

/-- The chain HQPL, QPL, circuit: the circuit of the lowering of a program whose lowering is
measurement-free refines the program. -/
theorem hqplCircuit_sq (p : HQPLProg n Unit) (h : (lowerHQPL p).isMeasFree) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (hqplH p) (𝟙 (chanObj (2 ^ n)))
      (𝟙 (chanObj (2 ^ n))) (circuitH ((lowerHQPL p).toCircuit h)) :=
  sq_trans_id (lowerHQPL_sq p) (qplRefines_toCircuit _ h)

/-- The optimized circuit of the lowering of an HQPL program refines the program. -/
theorem hqplOptimize_sq (level : Optimization.FullOptimizer.OptLevel) (p : HQPLProg n Unit)
    (h : (lowerHQPL p).isMeasFree) :
    WRPLevels.Sq (channelFamily (2 ^ n)) (hqplH p) (𝟙 (chanObj (2 ^ n)))
      (𝟙 (chanObj (2 ^ n))) (circuitH (Optimization.FullOptimizer.fullOptimize level
        ((lowerHQPL p).toCircuit h))) :=
  sq_trans_id (lowerHQPL_sq p) (optimize_qplRefines level _ h)

end CatCrypt.Quantum.Optimization.QPLRefinesWP
