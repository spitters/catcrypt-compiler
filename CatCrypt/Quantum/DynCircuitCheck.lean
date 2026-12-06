/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.DynCircuitWP

/-!
# Gate lists, register case splits and check gadgets of dynamic circuits

Derived constructs of `DCircuit` used by syndrome extraction and decoding, with their weakest
preconditions. A gate list is the unitary rule at the matrix of the list. A case split over a
list of classical bits branches on each bit in turn and runs the circuit selected by the bits
read; its weakest precondition is that of the selected circuit. A parity check of a set of
data qubits with one ancilla resets the ancilla, accumulates the parity into it by `CNOT`s
(after Hadamards on the data for an `X`-type check), measures it into a classical bit and
resets it again.

## Main definitions

* `DCircuit.gates l` — the gate list `l` as a dynamic circuit.
* `DCircuit.caseAux bs acc f`, `DCircuit.caseReg bs f` — the case split on the bits `bs`.
* `DCircuit.zCheck`, `DCircuit.xCheck` — the `Z`- and `X`-type check gadgets.

## Main results

* `DCircuit.wp_gates_val` — `wp(gates l, Q) s = Lᴴ (Q s) L`.
* `DCircuit.wp_caseAux`, `DCircuit.wp_caseReg` — the case split selects the circuit of the
  bits of the register.
* `DCircuit.wp_zCheck` — the weakest precondition of the `Z`-check gadget as the sequence of
  the instrument rules of its parts.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix
open CatCrypt.Quantum CatCrypt.Quantum.EffectWP CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons)
open CatCrypt.Quantum.QHL (Effect)

noncomputable section

namespace CatCrypt.Quantum.DCircuit

variable {n m : ℕ}

/-! ## Gate lists -/

/-- A gate list as a dynamic circuit, the head gate first. -/
def gates : List (Gate n) → DCircuit n m
  | [] => .skip
  | g :: l => .seq (.gate g) (gates l)

/-- **Gate lists.** The weakest precondition of a gate list is the conjugate of the
    postcondition by the matrix of the list. -/
theorem wp_gates_val (l : List (Gate n)) (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    (wp (gates l) Q s).val = (listMatrix l)ᴴ * (Q s).val * listMatrix l := by
  induction l generalizing Q with
  | nil => simp [gates, wp, listMatrix_nil]
  | cons g l ih =>
    simp only [gates, wp]
    have hg : (wpQComp (GateUnitarity.denoteGateU g) fun _ => wp (gates l) Q s).val
        = (gateEmbedding g)ᴴ * (wp (gates l) Q s).val * gateEmbedding g :=
      wpQComp_unitaryChannel (GateUnitarity.gateEmbedding_unitaryGroup g) _
    rw [hg, ih, listMatrix_cons, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-! ## Case split on classical bits -/

/-- The case split on the bits `bs`, with the values read so far recorded in `acc`: branch on
    the head bit, record its value, and continue; at the end run the circuit selected by the
    recorded values. -/
def caseAux (f : CReg m → DCircuit n m) : List (Fin m) → CReg m → DCircuit n m
  | [], acc => f acc
  | b :: bs, acc =>
    .ifBit b (caseAux f bs (Function.update acc b true))
      (caseAux f bs (Function.update acc b false))

/-- The case split on the bits `bs`: run `f t` where `t` holds the bits of the register at
    `bs` and `false` elsewhere. -/
def caseReg (bs : List (Fin m)) (f : CReg m → DCircuit n m) : DCircuit n m :=
  caseAux f bs fun _ => false

/-- The weakest precondition of a partial case split. -/
theorem wp_caseAux (f : CReg m → DCircuit n m) (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    ∀ (bs : List (Fin m)) (acc : CReg m),
      wp (caseAux f bs acc) Q s = wp (f fun i => if i ∈ bs then s i else acc i) Q s
  | [], acc => by simp [caseAux]
  | b :: bs, acc => by
    simp only [caseAux, wp]
    split_ifs with h <;> rw [wp_caseAux f Q s bs] <;> congr 2 <;> funext i <;>
      by_cases hi : i ∈ bs <;> by_cases hib : i = b <;> simp_all

/-- **Case split.** The weakest precondition of the case split on `bs` is that of the circuit
    selected by the bits of the register at `bs`. -/
theorem wp_caseReg (bs : List (Fin m)) (f : CReg m → DCircuit n m)
    (Q : CReg m → Effect (2 ^ n)) (s : CReg m) :
    wp (caseReg bs f) Q s = wp (f fun i => if i ∈ bs then s i else false) Q s :=
  wp_caseAux f Q s bs _

/-! ## Check gadgets -/

/-- The `Z`-type check of the data qubits `qs` with ancilla `a`, outcome into bit `b`: reset
    the ancilla, `CNOT` from each data qubit into it, measure it into `b`, reset it. -/
def zCheck (qs : List (Fin n)) (a : Fin n) (b : Fin m) : DCircuit n m :=
  .seq (.reset a) (.seq (gates (qs.map fun q => Gate.CNOT q a))
    (.seq (.measure a b) (.reset a)))

/-- The `X`-type check of the data qubits `qs` with ancilla `a`, outcome into bit `b`: the
    `Z`-type check conjugated by Hadamards on the data qubits. -/
def xCheck (qs : List (Fin n)) (a : Fin n) (b : Fin m) : DCircuit n m :=
  .seq (gates (qs.map Gate.H)) (.seq (zCheck qs a b) (gates (qs.map Gate.H)))

/-- The weakest precondition of the `Z`-check gadget: the reset, the `CNOT` fan-in, the
    measurement into `b` and the final reset, read backward. -/
theorem wp_zCheck (qs : List (Fin n)) (a : Fin n) (b : Fin m) (Q : CReg m → Effect (2 ^ n))
    (s : CReg m) :
    wp (zCheck qs a b) Q s
      = wpQComp (cpReset a).toQComp fun _ =>
          wp (gates (qs.map fun q => Gate.CNOT q a))
            (fun t => wpQComp (QPL.QPL.measQubit a) fun r =>
              wpQComp (cpReset a).toQComp fun _ => Q (Function.update t b r)) s := by
  rfl

end CatCrypt.Quantum.DCircuit
