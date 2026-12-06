/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.LoweringSound
public import CatCrypt.Quantum.QSSAToCircuit
public import CatCrypt.Quantum.QuantumSSALinearity

/-!
# Soundness of the QPL → QuantumSSA lowering

For a measurement-free QPL program `p` on `n` qubits, the QuantumSSA program
`lowerQPL hn p` denotes, under `QSProg.unitaryDenote` with the identity register
allocation, the channel `p.unitaryDenote h` of the source. Composed with
`QSSAToCircuit.lowerToCircuit_unitaryDenote`, the circuit obtained through
QuantumSSA denotes the same channel.

## Main results

* `lowerAux_unitaryDenote` — the lowering in a context `Γ` with wire
  assignment `env` preserves the unitary-channel semantics, for every register
  allocation that sends the variable of wire `i` to physical qubit `i`.
* `lowerQPL_unitaryDenote` — the top-level lowering preserves it.
* `lowerQPL_lowerToCircuit_unitaryDenote` — QPL → QuantumSSA → Circuit
  preserves it.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.QuantumSSA
open CatCrypt.Quantum.QPL (QPL XQPL)

noncomputable section

namespace CatCrypt.Quantum.QPLToQSSA

variable {n : ℕ}

/-- The lowering preserves the unitary-channel semantics when the register
    allocation sends the variable of each wire `i` to physical qubit `i`. -/
theorem lowerAux_unitaryDenote (hn : 0 < n) (p : QPL n Unit) (hp : p.isMeasFree) :
    ∀ (Γ : QCtx) (env : Fin n → QVar Γ .qubit) (ra : RegAlloc n),
      (∀ i, ra.lookup (qvarIndex (env i)) = i) →
      (lowerAux hn Γ env p).unitaryDenote n hn ra (lowerAux_isMeasFree hn p hp Γ env) =
        p.unitaryDenote hp := by
  induction p with
  | custom e => exact e.elim
  | ret a => intro Γ env ra _; rfl
  | gate g k ih =>
    intro Γ env ra hra
    rw [QPL.QPL.unitaryDenote_gate]
    generalize lowerAux_isMeasFree hn (XQPL.gate g k) hp Γ env = H
    revert H
    rcases hg : gateQOp g with ⟨op, i⟩ | ⟨op, c, t⟩
    · obtain ⟨g', hg', hden⟩ := gateQOp_inl g op i hg
      have hra' : ∀ j, (ra.extend i).lookup
          (qvarIndex (Function.update (fun j => QVar.there (env j)) i .here j)) = j := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [RegAlloc.extend, qvarIndex]
        · simp [Function.update_of_ne hj, RegAlloc.extend, qvarIndex, hra j]
      rw [lowerAux_gate_inl hn env g k hg]
      intro H
      simp only [QSProg.unitaryDenote, hra i, hg']
      rw [hden, ih hp _ _ _ hra']
    · have hg2 := gateQOp_inr g op c t hg
      have hra' : ∀ j, ((ra.extend c).extend t).lookup (qvarIndex (envGate2 env c t j)) = j := by
        intro j
        by_cases hjt : j = t
        · subst hjt; simp [envGate2, RegAlloc.extend, qvarIndex]
        · by_cases hjc : j = c
          · subst hjc
            simp [envGate2, Function.update_of_ne hjt, RegAlloc.extend, qvarIndex]
          · simp [envGate2, Function.update_of_ne hjt, Function.update_of_ne hjc,
              RegAlloc.extend, qvarIndex, hra j]
      rw [lowerAux_gate_inr hn env g k hg]
      intro H
      simp only [QSProg.unitaryDenote, hra c, hra t, hg2]
      rw [ih hp _ _ _ hra']
  | meas i kt kf => exact absurd hp id
  | fail => exact absurd hp id

/-- The QPL → QuantumSSA lowering preserves the unitary-channel semantics: under
    the identity register allocation, `lowerQPL hn p` denotes the channel of the
    measurement-free source program `p`. -/
theorem lowerQPL_unitaryDenote (hn : 0 < n) (p : QPL n Unit) (hp : p.isMeasFree) :
    (lowerQPL hn p).unitaryDenote n hn (RegAlloc.identity n hn)
        (lowerQPL_isMeasFree hn p hp) = p.unitaryDenote hp :=
  lowerAux_unitaryDenote hn p hp _ _ _ fun i =>
    (congrArg _ (qvarIndex_mkQubitVar i.val n i.isLt)).trans
      (RegAlloc.identity_lookup hn i.isLt)

/-- Lowering a measurement-free QPL program to QuantumSSA and then to a circuit
    yields a circuit whose unitary-channel semantics is that of the source. -/
theorem lowerQPL_lowerToCircuit_unitaryDenote (hn : 0 < n) (p : QPL n Unit)
    (hp : p.isMeasFree) :
    GateUnitarity.unitaryDenote
        (QSSAToCircuit.lowerToCircuit n hn (lowerQPL hn p) (lowerQPL_isMeasFree hn p hp)) =
      p.unitaryDenote hp := by
  rw [QSSAToCircuit.lowerToCircuit_unitaryDenote, lowerQPL_unitaryDenote]

end CatCrypt.Quantum.QPLToQSSA
