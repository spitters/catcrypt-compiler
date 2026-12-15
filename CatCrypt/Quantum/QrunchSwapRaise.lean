/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrunchRaise

/-!
# Swap raising: three alternating `cx` statements to one `swap`

Exported programs write a swap of two qubits as `cx a b; cx b a; cx a b`, which
`SwapElide.elideQ` does not read. `raiseSwapQ` replaces each contiguous such triple with
`a ≠ b` by the statement `swap a b`, which the elision then removes into the output
permutation, as in Qiskit's `ElidePermutations` and TKET's implicit permutations. The pass
keeps the qelib1 matrix exactly and does not raise the `cx` count of the elided list.

## Main definitions

* `raiseSwapQ` — the pass.
* `raiseSwapWhen` — the pass when swap elision is on, the identity otherwise.

## Main statements

* `qelibListMatrix_raiseSwapQ` — the pass keeps the qelib1 matrix.
* `qelibListMatrix_elideQ_raiseSwapQ` — the input is the elided output followed by the
  output permutation.
* `cxCount_elideQ_raiseSwapQ_le` — swap raising, then elision, does not raise the `cx` count.
* `norm_compileQGates_raiseSwapQ_sub_le` — the compile theorem for a run behind Toffoli
  raising, block cancellation and swap raising.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.OpenQASMImport
open CatCrypt.Quantum.Qelib
open CatCrypt.Quantum.QFT (listMatrix listMatrix_cons listMatrix_nil)
open CatCrypt.Quantum.SwapElide
open CatCrypt.Quantum.QrunchFuse (cxCount isCx)
open CatCrypt.Quantum.QrunchRound
open CatCrypt.Quantum.QrunchBlock
open CatCrypt.Quantum.QrunchRaise
open CatCrypt.Quantum.QrunchConnect (Routed)

namespace CatCrypt.Quantum.QrunchSwapRaise

variable {n : ℕ}

/-- Replace each contiguous `cx a b; cx b a; cx a b` with `a ≠ b` by `swap a b`. -/
def raiseSwapQ : List (QGate n) → List (QGate n)
  | [] => []
  | .cx a b :: .cx c d :: .cx e f :: l' =>
    if a ≠ b ∧ c = b ∧ d = a ∧ e = a ∧ f = b then .swap a b :: raiseSwapQ l'
    else .cx a b :: raiseSwapQ (.cx c d :: .cx e f :: l')
  | g :: l => g :: raiseSwapQ l
termination_by l => l.length

/-- The `swap` statement has the qelib1 matrix of its three `cx` statements. -/
theorem qelibMatrix_swap (a b : Fin n) :
    qelibMatrix (.swap a b) =
      qelibMatrix (.cx a b) * qelibMatrix (.cx b a) * qelibMatrix (.cx a b) := by
  have h0 := listMatrix_lowerQ (QGate.swap a b) trivial
  simpa [lowerQ, swapCnotGates, phase, listMatrix_cons, listMatrix_nil, qelibMatrix,
    mul_assoc] using h0.symm

/-- A `swap` at the head of a list has the matrix of its three `cx` statements. -/
theorem qelibListMatrix_swap_cons (a b : Fin n) (l : List (QGate n)) :
    qelibListMatrix (.swap a b :: l) = qelibListMatrix (.cx a b :: .cx b a :: .cx a b :: l) := by
  simp only [qelibListMatrix, qelibMatrix_swap, mul_assoc]

/-- **Swap raising keeps the matrix.** -/
theorem qelibListMatrix_raiseSwapQ (l : List (QGate n)) :
    qelibListMatrix (raiseSwapQ l) = qelibListMatrix l := by
  fun_induction raiseSwapQ l with
  | case1 => rfl
  | case2 a b c d e f l' h ih =>
    obtain ⟨-, rfl, rfl, rfl, rfl⟩ := h
    rw [qelibListMatrix_swap_cons]
    simp only [qelibListMatrix, ih]
  | case3 a b c d e f l' h ih =>
    simp only [qelibListMatrix, ih]
  | case4 g l h ih =>
    simp only [qelibListMatrix, ih]

/-- Swap raising, then swap elision: the input is the output followed by the permutation. -/
theorem qelibListMatrix_elideQ_raiseSwapQ (l : List (QGate n)) :
    qelibListMatrix l =
      wireMatrix (elideQ (raiseSwapQ l)).2 * qelibListMatrix (elideQ (raiseSwapQ l)).1 := by
  rw [← qelibListMatrix_elideQ, qelibListMatrix_raiseSwapQ]

/-- Swap raising does not raise the `cx` count; each raised swap removes three. -/
theorem cxCount_raiseSwapQ_le (l : List (QGate n)) : cxCount (raiseSwapQ l) ≤ cxCount l := by
  fun_induction raiseSwapQ l with
  | case1 => rfl
  | case2 a b c d e f l' h ih =>
    simp only [cxCount, List.countP_cons, isCx, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    omega
  | case3 a b c d e f l' h ih =>
    simp only [cxCount, List.countP_cons, isCx] at ih ⊢
    omega
  | case4 g l h ih =>
    simp only [cxCount, List.countP_cons] at ih ⊢
    omega

/-- Swap raising, then swap elision, does not raise the `cx` count: it removes three `cx`
statements per raised swap. -/
theorem cxCount_elideQ_raiseSwapQ_le (l : List (QGate n)) :
    cxCount (elideQ (raiseSwapQ l)).1 ≤ cxCount l := by
  rw [cxCount_elideQ]
  exact cxCount_raiseSwapQ_le l

/-- Swap raising when swap elision is on (`elide`), the identity otherwise: routed input
is compiled without elision, so its swaps stay on the coupling map. -/
def raiseSwapWhen (elide : Bool) (l : List (QGate n)) : List (QGate n) :=
  if elide then raiseSwapQ l else l

/-- Swap raising when elision is on keeps the matrix. -/
theorem qelibListMatrix_raiseSwapWhen (elide : Bool) (l : List (QGate n)) :
    qelibListMatrix (raiseSwapWhen elide l) = qelibListMatrix l := by
  cases elide <;> simp [raiseSwapWhen, qelibListMatrix_raiseSwapQ]

/-- Swap raising when elision is on does not raise the `cx` count. -/
theorem cxCount_raiseSwapWhen_le (elide : Bool) (l : List (QGate n)) :
    cxCount (raiseSwapWhen elide l) ≤ cxCount l := by
  cases elide <;> simp [raiseSwapWhen, cxCount_raiseSwapQ_le]

open scoped Matrix.Norms.L2Operator in
/-- **The compile theorem behind Toffoli raising, block cancellation and swap raising.** For
a run on `raiseSwapWhen elide (blockCancelQ (raiseQ qs))` whose first round does not refuse,
the qelib1 matrix of the input `qs` is within the snap bound plus the sum of the bounds of the
rounds of the output permutation after `e^{-iΦ}` times the qelib1 matrix of the output, `Φ`
the sum of the exact phases of the rounds. -/
theorem norm_compileQGates_raiseSwapQ_sub_le
    {stage : Circuit n → Optimization.ResynthLevel.Resynth n}
    (hS : StageBound stage) (k : ℕ) (elide snap : Bool) (qs : List (QGate n))
    (cost : Dialect.Objective)
    (h : (compileQGates stage k elide snap
      (raiseSwapWhen elide (blockCancelQ (raiseQ qs))) cost).rounds ≠ []) :
    ‖qelibListMatrix qs -
        wireMatrix (compileQGates stage k elide snap
          (raiseSwapWhen elide (blockCancelQ (raiseQ qs))) cost).perm *
        (Complex.exp (-(Complex.I *
            (sumPhase (compileQGates stage k elide snap
              (raiseSwapWhen elide (blockCancelQ (raiseQ qs))) cost).rounds).toReal)) •
          qelibListMatrix (compileQGates stage k elide snap
            (raiseSwapWhen elide (blockCancelQ (raiseQ qs))) cost).out)‖ ≤
      ((compileQGates stage k elide snap
          (raiseSwapWhen elide (blockCancelQ (raiseQ qs))) cost).snapEps +
        sumEps (compileQGates stage k elide snap
          (raiseSwapWhen elide (blockCancelQ (raiseQ qs))) cost).rounds : ℚ) := by
  have hc := norm_compileQGates_sub_le hS k elide snap
    (raiseSwapWhen elide (blockCancelQ (raiseQ qs))) cost h
  rwa [qelibListMatrix_raiseSwapWhen, qelibListMatrix_blockCancelQ, qelibListMatrix_raiseQ] at hc

/-- **Route, then compile without elision**: swap raising is off, so the run behind the passes
maps a statement list routed on a coupling map to one routed on the map. -/
theorem routed_compileQGates_raiseSwapQ {cg : Optimization.HardwareRouting.CouplingGraph n}
    {stage : Circuit n → Optimization.ResynthLevel.Resynth n}
    (hS : QrunchConnect.StagePairs stage) (k : ℕ) (snap : Bool) {qs : List (QGate n)}
    (hq : Routed cg qs) :
    Routed cg (compileQGates stage k false snap
      (raiseSwapWhen false (blockCancelQ (raiseQ qs)))).out :=
  routed_compileQGates_raiseQ hS k snap hq

end CatCrypt.Quantum.QrunchSwapRaise

/-! ## The pass fires -/

open CatCrypt.Quantum.QrunchSwapRaise in
example : raiseSwapQ [QGate.h (0 : Fin 2), .cx 0 1, .cx 1 0, .cx 0 1, .x 1] =
    [.h 0, .swap 0 1, .x 1] := by decide +kernel
