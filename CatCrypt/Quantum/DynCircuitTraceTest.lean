/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

import CatCrypt.Quantum.DynCircuitTrace

/-!
# Tests of gate traces and counted loops

The counted loop that applies a Hadamard gate to each of three qubits, with a two-bit counter
and a guard bit in a three-bit register: its gate trace by kernel evaluation, the weakest
precondition through `DCircuit.wp_of_trace`, and the unrolling through `DCircuit.wp_forVar`,
whose hypothesis on the body holds by unfolding for a gate.
-/

set_option autoImplicit false

noncomputable section

namespace CatCrypt.Quantum.DynCircuitTraceTest

open CatCrypt.Quantum CatCrypt.Quantum.DCircuit CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix)
open CatCrypt.Quantum.QHL (Effect)
open scoped Matrix

/-- A two-bit counter in the register bits 0 and 1 of a three-bit register. -/
def ctr : IVar 3 2 := ⟨fun i => ⟨i.val, by omega⟩, fun i j h => by ext; simpa using h⟩

/-- The counted loop `i := 0; while i < 3 { H q[i]; i := i + 1 }` on three qubits, with the
guard in bit 2. -/
def ph3 : DCircuit 3 3 := forVar 2 ctr 3 fun k => .gate (.H (Fin.ofNat 3 k))

/-- From the all-true register the loop performs `H 0, H 1, H 2` and ends with the counter at
3 and the guard bit clear. -/
example : (trace 10 ph3 fun _ => true).map (fun p => (List.ofFn p.1, p.2)) =
    some ([true, true, false], [.H 0, .H 1, .H 2]) := by
  rfl

/-- Three guard tests are one short of the four the loop needs. -/
example : trace 3 ph3 (fun _ => false) = none := by
  rfl

/-- The weakest precondition of the loop at a register-independent postcondition is the
conjugation by the matrix of `H 0, H 1, H 2`. -/
example (E : Effect (2 ^ 3)) :
    (wp ph3 (fun _ => E) fun _ => true).val =
      (listMatrix [.H 0, .H 1, .H 2])ᴴ * E.val * listMatrix [(.H 0 : Gate 3), .H 1, .H 2] :=
  wp_of_trace 10 ph3 _ _ _ rfl _

/-- The counted loop of `ph3` has the weakest precondition of its unrolling; the gate body
commutes with the writes of the counter and the guard bit by unfolding. -/
example (Q : CReg 3 → Effect (2 ^ 3)) (hQ : ∀ s v r, Q (Function.update (ctr.set v s) 2 r) = Q s)
    (s : CReg 3) :
    wp ph3 Q s = wp (unrollFrom (fun k => .gate (.H (Fin.ofNat 3 k))) 0 3) Q s :=
  wp_forVar 2 ctr 3 (by decide) (fun i => by fin_cases i <;> decide) _
    (fun _ _ _ _ _ => rfl) Q hQ s

end CatCrypt.Quantum.DynCircuitTraceTest
