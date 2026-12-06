/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.CommuteMergeSound
public import CatCrypt.Quantum.Optimization.MixedCommute
public import CatCrypt.Quantum.Optimization.Embed2Commute

/-!
# Floating a gate past one on disjoint wires

The phase-polynomial pass cuts a segment at every gate it cannot read, so two
rotations separated by an `H` never meet — even when the `H` is on a wire
neither touches. A Toffoli decomposition is mostly `H`s, which is why the pass
finds no merges on the arithmetic circuits.

Gates on disjoint wires commute, and each of the three cases is proved already:
`DisjointCommute.embedGate1_disjoint_comm`,
`MixedCommute.embedGate1_embedGate2_disjoint_comm` and
`Embed2Commute.embedGate2_embedGate2_disjoint_comm`. `GateShape` sorts a gate
into the shape its embedding takes, `gateEmbedding_disjoint_comm` collects the
three, and `floatPoly` uses the result to pull a readable gate earlier past an
unreadable one it does not touch.

## Main results

* `gateCommutesU_of_disjointQubits` — gates on disjoint wires commute.
* `unitaryDenote_floatPoly` — the reordering preserves the channel.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Optimization.GateFloat

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.Optimization.CommutationRules
open CatCrypt.Quantum.Optimization.CommuteSound
open CatCrypt.Quantum.Optimization.DisjointCommute (embedGate1_disjoint_comm)
open CatCrypt.Quantum.Optimization.CommuteMergeSound
open CatCrypt.Quantum.Optimization.MixedCommute
open CatCrypt.Quantum.Optimization.Embed2Commute

variable {n : ℕ}

/-! ## The shape a gate's embedding takes -/

/-- Every gate's embedding is a one-wire embedding, a two-wire embedding, or
    the identity, and its wire list matches. -/
inductive GateShape (n : ℕ) : Gate n → Type where
  | one (g : Gate n) (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ)
      (hemb : gateEmbedding g = embedGate1 n i M)
      (hw : targetQubits g = [i]) : GateShape n g
  | two (g : Gate n) (i j : Fin n) (M : Matrix (Fin 4) (Fin 4) ℂ) (hij : i ≠ j)
      (hemb : gateEmbedding g = embedGate2 n i j M hij)
      (hw : targetQubits g = [i, j]) : GateShape n g
  | triv (g : Gate n) (hemb : gateEmbedding g = 1) : GateShape n g

/-- Sort a gate into its shape. -/
noncomputable def shapeOf (g : Gate n) : GateShape n g :=
  match g with
  | .H i => .one _ i hadamard rfl rfl
  | .X i => .one _ i pauliX rfl rfl
  | .Y i => .one _ i pauliY rfl rfl
  | .Z i => .one _ i pauliZ rfl rfl
  | .T i => .one _ i tGate rfl rfl
  | .Tdg i => .one _ i tDaggerGate rfl rfl
  | .S i => .one _ i phaseS rfl rfl
  | .Rz i θ => .one _ i (rzGate θ) rfl rfl
  | .RzQ i a => .one _ i (rzGate (PiLin.toReal a)) rfl rfl
  | .CNOT c t =>
    if h : c = t then .triv _ (by rw [gateEmbedding]; exact dite_eq_left h)
    else .two _ c t cnot h (by rw [gateEmbedding]; exact dite_eq_right h) rfl
  | .CZ c t =>
    if h : c = t then .triv _ (by rw [gateEmbedding]; exact dite_eq_left h)
    else .two _ c t czGate h (by rw [gateEmbedding]; exact dite_eq_right h) rfl

/-! ## Disjoint wires commute -/

/-- The wires a gate's shape names are the wires `targetQubits` names, so a
    `disjointQubits` test yields the disequalities the matrix lemmas want. -/
theorem ne_of_disjointQubits {g₁ g₂ : Gate n} (h : disjointQubits g₁ g₂ = true)
    {a b : Fin n} (ha : a ∈ targetQubits g₁) (hb : b ∈ targetQubits g₂) : a ≠ b := by
  rw [disjointQubits, List.all_eq_true] at h
  have := h a ha
  rw [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
  intro hab
  exact this (hab ▸ hb)

/-- **Gates on disjoint wires have commuting embeddings.** -/
theorem gateEmbedding_disjoint_comm {g₁ g₂ : Gate n}
    (h : disjointQubits g₁ g₂ = true) :
    gateEmbedding g₁ * gateEmbedding g₂ = gateEmbedding g₂ * gateEmbedding g₁ := by
  match shapeOf g₁, shapeOf g₂ with
  | .triv _ h₁, _ => rw [h₁, Matrix.one_mul, Matrix.mul_one]
  | _, .triv _ h₂ => rw [h₂, Matrix.one_mul, Matrix.mul_one]
  | .one _ i M h₁ hw₁, .one _ j N h₂ hw₂ =>
    have hij : i ≠ j :=
      ne_of_disjointQubits h (by rw [hw₁]; exact List.mem_cons_self ..)
        (by rw [hw₂]; exact List.mem_cons_self ..)
    rw [h₁, h₂, embedGate1_disjoint_comm hij M N]
  | .one _ k M h₁ hw₁, .two _ i j N hij h₂ hw₂ =>
    have hki : k ≠ i :=
      ne_of_disjointQubits h (by rw [hw₁]; exact List.mem_cons_self ..)
        (by rw [hw₂]; exact List.mem_cons_self ..)
    have hkj : k ≠ j :=
      ne_of_disjointQubits h (by rw [hw₁]; exact List.mem_cons_self ..)
        (by rw [hw₂]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [h₁, h₂, embedGate1_embedGate2_disjoint_comm hki hkj hij M N]
  | .two _ i j M hij h₁ hw₁, .one _ k N h₂ hw₂ =>
    have hki : k ≠ i :=
      (ne_of_disjointQubits h (by rw [hw₁]; exact List.mem_cons_self ..)
        (by rw [hw₂]; exact List.mem_cons_self ..)).symm
    have hkj : k ≠ j :=
      (ne_of_disjointQubits h
        (by rw [hw₁]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (by rw [hw₂]; exact List.mem_cons_self ..)).symm
    rw [h₁, h₂, ← embedGate1_embedGate2_disjoint_comm hki hkj hij N M]
  | .two _ i j M hij h₁ hw₁, .two _ k l N hkl h₂ hw₂ =>
    have hik : i ≠ k :=
      ne_of_disjointQubits h (by rw [hw₁]; exact List.mem_cons_self ..)
        (by rw [hw₂]; exact List.mem_cons_self ..)
    have hil : i ≠ l :=
      ne_of_disjointQubits h (by rw [hw₁]; exact List.mem_cons_self ..)
        (by rw [hw₂]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hjk : j ≠ k :=
      ne_of_disjointQubits h
        (by rw [hw₁]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (by rw [hw₂]; exact List.mem_cons_self ..)
    have hjl : j ≠ l :=
      ne_of_disjointQubits h
        (by rw [hw₁]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        (by rw [hw₂]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [h₁, h₂, embedGate2_embedGate2_disjoint_comm hij hkl hik hil hjk hjl M N]

/-- **Gates on disjoint wires commute under the unitary semantics.** -/
theorem gateCommutesU_of_disjointQubits {g₁ g₂ : Gate n}
    (h : disjointQubits g₁ g₂ = true) : GateCommutesU g₁ g₂ := by
  unfold GateCommutesU
  have e₁ : (fun (_ : Unit) => denoteGateU (n := n) g₂)
          = (fun () => denoteGateU g₂) := funext (fun () => rfl)
  have e₂ : (fun (_ : Unit) => denoteGateU (n := n) g₁)
          = (fun () => denoteGateU g₁) := funext (fun () => rfl)
  rw [e₁, denoteGateU_compose, e₂, denoteGateU_compose]
  congr 1
  apply Subtype.ext
  show gateEmbedding g₂ * gateEmbedding g₁ = gateEmbedding g₁ * gateEmbedding g₂
  exact (gateEmbedding_disjoint_comm h).symm

/-! ## The pass

A gate the phase-polynomial reader accepts is pulled earlier past one it does
not, whenever the two act on disjoint wires. Iterating gathers the readable
gates into fewer, longer runs, which is what gives the merge two rotations to
combine. -/

/-- One left-to-right sweep, pulling accepted gates earlier past rejected ones
    on disjoint wires. `accept` is the reader's test. -/
def floatSweep (accept : Gate n → Bool) : ℕ → List (Gate n) → List (Gate n)
  | 0, gs => gs
  | _ + 1, [] => []
  | _ + 1, [g] => [g]
  | fuel + 1, g :: h :: rest =>
    if !accept g && accept h && disjointQubits g h then
      h :: floatSweep accept fuel (g :: rest)
    else g :: floatSweep accept fuel (h :: rest)

theorem unitaryDenote_floatSweep (accept : Gate n → Bool) :
    ∀ (fuel : ℕ) (gs : List (Gate n)),
      unitaryDenote (Circuit.ofList (floatSweep accept fuel gs))
        = unitaryDenote (Circuit.ofList gs) := by
  intro fuel
  induction fuel with
  | zero => intro gs; rfl
  | succ fuel ih =>
    intro gs
    match gs with
    | [] => rfl
    | [g] => rfl
    | g :: h :: rest =>
      show unitaryDenote (Circuit.ofList
          (if !accept g && accept h && disjointQubits g h then
            h :: floatSweep accept fuel (g :: rest)
          else g :: floatSweep accept fuel (h :: rest))) = _
      by_cases hc : (!accept g && accept h && disjointQubits g h) = true
      · rw [ite_eq_left hc]
        have hd : disjointQubits g h = true := by
          rw [Bool.and_eq_true] at hc; exact hc.2
        show QComp.qbind (denoteGateU h)
            (fun _ => unitaryDenote (Circuit.ofList (floatSweep accept fuel (g :: rest)))) = _
        rw [ih (g :: rest)]
        show unitaryDenote (Circuit.ofList (h :: g :: rest)) = _
        exact (unitaryDenote_cons_swap (gateCommutesU_of_disjointQubits hd) rest).symm
      · rw [ite_eq_right hc]
        show QComp.qbind (denoteGateU g)
            (fun _ => unitaryDenote (Circuit.ofList (floatSweep accept fuel (h :: rest)))) = _
        rw [ih (h :: rest)]
        rfl

/-- Sweep repeatedly. -/
def floatPoly (accept : Gate n → Bool) : ℕ → List (Gate n) → List (Gate n)
  | 0, gs => gs
  | rounds + 1, gs => floatPoly accept rounds (floatSweep accept (gs.length + 1) gs)

/-- **The reordering preserves the channel.** -/
theorem unitaryDenote_floatPoly (accept : Gate n → Bool) :
    ∀ (rounds : ℕ) (gs : List (Gate n)),
      unitaryDenote (Circuit.ofList (floatPoly accept rounds gs))
        = unitaryDenote (Circuit.ofList gs) := by
  intro rounds
  induction rounds with
  | zero => intro gs; rfl
  | succ rounds ih =>
    intro gs
    show unitaryDenote (Circuit.ofList
      (floatPoly accept rounds (floatSweep accept (gs.length + 1) gs))) = _
    rw [ih, unitaryDenote_floatSweep]

end CatCrypt.Quantum.Optimization.GateFloat
