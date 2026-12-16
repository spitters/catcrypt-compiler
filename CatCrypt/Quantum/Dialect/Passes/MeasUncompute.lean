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
# Measurement-based uncomputation

A Toffoli that uncomputes a known conjunction `t = a ∧ b` is replaced by an X-basis measurement
of `t`, a classically controlled phase fix-up on the controls and a reset, which leaves `t` in
`|0⟩` as the Toffoli does; no release of `t` is required. The pass runs
along the top-level sequence of a program over any alphabet `O` with operation signatures and
traits; the operations it emits are supplied by a record `MuOps`, whose fields state the cost
and signature facts the cost theorems use.

## Main definitions

* `MuOps`: the Toffoli and the operations of the replacement, with their cost and signature
  facts.
* `muSite`: the replacement of an uncomputing Toffoli.
* `stepFacts`: the facts "t is the conjunction of a and b" kept across an operation.
* `muGo`: the pass.
* `vmu`: the operations at the value level `VOp`.

## Main results

* `muGo_tof_le`: the Toffoli cost does not increase.
* `muGo_peak`: the peak number of live values does not increase.
* `muGo_toffoliPeak_le`: the objective Toffolis times peak qubits does not increase.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.OpenQASMImport (QGate)
open CatCrypt.Quantum.Optimization.CommuteCancel (Kind)

namespace CatCrypt.Quantum.Dialect

/-- The operations of measurement-based uncomputation over an alphabet: the Toffoli, and the
    Hadamard, measurement, classically controlled phase and reset of the replacement. The
    replacement has no Toffoli cost, and each of its operations keeps the number of qubit values
    and has at most as many qubit operands as the Toffoli. -/
structure MuOps (O : Type) [OpSig O] [OpTraits O] where
  /-- The Toffoli. -/
  ccx : O
  /-- A Hadamard on one qubit. -/
  had : O
  /-- The measurement; its results are the qubit and the bit. -/
  meas : O
  /-- The classically controlled phase on two qubits, the bit given first. -/
  cz : O
  /-- The reset of one qubit. -/
  rst : O
  /-- The Hadamard has no Toffoli cost. -/
  tof_had : (OpTraits.cost had).tof = 0
  /-- The measurement has no Toffoli cost. -/
  tof_meas : (OpTraits.cost meas).tof = 0
  /-- The controlled phase has no Toffoli cost. -/
  tof_cz : (OpTraits.cost cz).tof = 0
  /-- The reset has no Toffoli cost. -/
  tof_rst : (OpTraits.cost rst).tof = 0
  /-- The Toffoli keeps the number of qubit values. -/
  bal_ccx : nQ (OpSig.outs ccx) = nQ (OpSig.ins ccx)
  /-- The Hadamard keeps the number of qubit values. -/
  bal_had : nQ (OpSig.outs had) = nQ (OpSig.ins had)
  /-- The measurement keeps the number of qubit values. -/
  bal_meas : nQ (OpSig.outs meas) = nQ (OpSig.ins meas)
  /-- The controlled phase keeps the number of qubit values. -/
  bal_cz : nQ (OpSig.outs cz) = nQ (OpSig.ins cz)
  /-- The reset keeps the number of qubit values. -/
  bal_rst : nQ (OpSig.outs rst) = nQ (OpSig.ins rst)
  /-- The Hadamard has at most as many qubit operands as the Toffoli. -/
  le_had : nQ (OpSig.ins had) ≤ nQ (OpSig.ins ccx)
  /-- The measurement has at most as many qubit operands as the Toffoli. -/
  le_meas : nQ (OpSig.ins meas) ≤ nQ (OpSig.ins ccx)
  /-- The controlled phase has at most as many qubit operands as the Toffoli. -/
  le_cz : nQ (OpSig.ins cz) ≤ nQ (OpSig.ins ccx)
  /-- The reset has at most as many qubit operands as the Toffoli. -/
  le_rst : nQ (OpSig.ins rst) ≤ nQ (OpSig.ins ccx)

variable {O : Type} [OpSig O] [OpTraits O]

/-- The replacement of an uncomputing Toffoli on `t`: a Hadamard, a measurement, a controlled
    phase on the measured bit and the controls, and a reset, with the results named as those of
    the Toffoli. -/
def muSite (M : MuOps O) (a b t a' b' t' nx : ℕ) (k : Prog O) : Prog O :=
  .op M.had [t] [nx] <| .op M.meas [nx] [nx + 1, nx + 2] <|
  .op M.cz [nx + 2, a, b] [a', b'] <| .op M.rst [nx + 1] [t'] k

/-- The facts "t is the conjunction of a and b" after an operation: kept under the names of the
    results when the operation passes its qubits through and reads the three values at diagonal
    positions only, and kept unchanged when the operation does not read them. -/
def stepFacts (o : O) (ins outs : List ℕ) (fs : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  let qi := ofTy .qubit (OpSig.ins o) ins
  let qo := ofTy .qubit (OpSig.outs o) outs
  let ok := OpTraits.thru o && (OpTraits.kinds o).length == qi.length && qi.length == qo.length
  fs.filterMap fun x =>
    if ok && (qi.zip (OpTraits.kinds o)).all
        (fun y => y.1 ∉ [x.1, x.2.1, x.2.2] || decide (y.2 = Kind.diag))
    then some (ren qi qo x.1, ren qi qo x.2.1, ren qi qo x.2.2)
    else if [x.1, x.2.1, x.2.2].all (· ∉ ins) then some x else none

/-- **Measurement-based uncomputation** along a straight-line program: a Toffoli into a clean
    value records a fact, and a Toffoli on the values of a fact is replaced by `muSite`, whose
    reset leaves the target clean; the facts are carried across the Hadamard and the controlled
    phase of the replacement by `stepFacts`. `nx` is the next unused name and `cl` the clean
    values. -/
def muGo [DecidableEq O] (M : MuOps O) :
    ℕ → List ℕ → List (ℕ × ℕ × ℕ) → Prog O → Prog O
  | nx, cl, fs, .op o ins outs k =>
      if OpTraits.allocs o then .op o ins outs (muGo M nx (outs ++ cl) fs k)
      else if o = M.ccx then
        match ins, outs with
        | [a, b, t], [a', b', t'] =>
            if (a, b, t) ∈ fs then
              muSite M a b t a' b' t' nx
                (muGo M (nx + 3) (t' :: cl.filter (· ∉ ins))
                  (stepFacts M.cz [nx + 2, a, b] [a', b'] (stepFacts M.had [t] [nx] fs)) k)
            else if t ∈ cl then
              .op o ins outs
                (muGo M nx (cl.filter (· ∉ ins)) ((a', b', t') :: stepFacts o ins outs fs) k)
            else .op o ins outs (muGo M nx (cl.filter (· ∉ ins)) (stepFacts o ins outs fs) k)
        | _, _ => .op o ins outs (muGo M nx cl [] k)
      else .op o ins outs (muGo M nx (cl.filter (· ∉ ins)) (stepFacts o ins outs fs) k)
  | _, _, _, p => p

/-- The replacement has no Toffoli cost beyond that of its continuation. -/
theorem muSite_tof (M : MuOps O) (a b t a' b' t' nx : ℕ) (k : Prog O) :
    (Prog.resGo OpTraits.cost (muSite M a b t a' b' t' nx k)).tof =
      (Prog.resGo OpTraits.cost k).tof := by
  simp only [muSite, Prog.resGo, Res.add, M.tof_had, M.tof_meas, M.tof_cz, M.tof_rst]
  omega

/-- The peak of the replacement from `c` live values, in terms of its continuation. -/
theorem muSite_peak (M : MuOps O) (a b t a' b' t' nx : ℕ) (k : Prog O) (c : ℕ) :
    peakGo c (muSite M a b t a' b' t' nx k) ≤
      max c (peakGo (max c (nQ (OpSig.ins M.ccx))) k) := by
  have h1 := M.bal_had
  have h2 := M.bal_meas
  have h3 := M.bal_cz
  have h4 := M.bal_rst
  have l1 := M.le_had
  have l2 := M.le_meas
  have l3 := M.le_cz
  have l4 := M.le_rst
  have hm := Prog.peakGo_mono k
    (c := c - nQ (OpSig.ins M.had) + nQ (OpSig.outs M.had) - nQ (OpSig.ins M.meas) +
      nQ (OpSig.outs M.meas) - nQ (OpSig.ins M.cz) + nQ (OpSig.outs M.cz) -
      nQ (OpSig.ins M.rst) + nQ (OpSig.outs M.rst))
    (d := max c (nQ (OpSig.ins M.ccx))) (by omega)
  simp only [h1, h2, h3, h4] at hm
  have hk := le_peakGo k (max c (nQ (OpSig.ins M.ccx)))
  simp only [muSite, peakGo, h1, h2, h3, h4]
  omega

/-- **The pass does not increase the Toffoli cost.** -/
theorem muGo_tof_le [DecidableEq O] (M : MuOps O) (nx : ℕ) (cl : List ℕ)
    (fs : List (ℕ × ℕ × ℕ)) (p : Prog O) :
    (Prog.resGo OpTraits.cost (muGo M nx cl fs p)).tof ≤ (Prog.resGo OpTraits.cost p).tof := by
  induction p generalizing nx cl fs with
  | done => simp [muGo]
  | op o ins outs k ih =>
    unfold muGo
    split_ifs
    · grind [Prog.resGo, Res.add]
    · split
      · split_ifs
        · grind [Prog.resGo, Res.add, muSite_tof]
        · grind [Prog.resGo, Res.add]
        · grind [Prog.resGo, Res.add]
      · grind [Prog.resGo, Res.add]
    · grind [Prog.resGo, Res.add]
  | ifBit b t e js k iht ihe ihk => simp [muGo]
  | whileBit g b body cs k ihg ihb ihk => simp [muGo]

/-- **The pass does not increase the peak of live values.** -/
theorem muGo_peak [DecidableEq O] (M : MuOps O) (nx : ℕ) (cl : List ℕ)
    (fs : List (ℕ × ℕ × ℕ)) (p : Prog O) (c : ℕ) :
    peakGo c (muGo M nx cl fs p) ≤ peakGo c p := by
  induction p generalizing nx cl fs c with
  | done => simp [muGo]
  | op o ins outs k ih =>
    unfold muGo
    split_ifs
    · grind [peakGo]
    · split
      · split_ifs with h1 h2
        · subst_vars
          have hb := M.bal_ccx
          grind [peakGo, muSite_peak]
        · grind [peakGo]
        · grind [peakGo]
      · grind [peakGo]
    · grind [peakGo]
  | ifBit b t e js k iht ihe ihk => simp [muGo]
  | whileBit g b body cs k ihg ihb ihk => simp [muGo]

/-- The objective Toffolis times peak qubits does not increase. -/
theorem muGo_toffoliPeak_le [DecidableEq O] (M : MuOps O) (nx : ℕ) (p : Prog O) :
    Objective.toffoliPeak.eval (Prog.res (muGo M nx [] [] p)) ≤
      Objective.toffoliPeak.eval (Prog.res p) := by
  have h₁ := muGo_tof_le M nx [] [] p
  have h₂ := muGo_peak M nx [] [] p 0
  simp only [Objective.eval, Prog.res, peakLive]
  exact Nat.mul_le_mul h₁ h₂

/-- The operations of measurement-based uncomputation at the value level. -/
def vmu : MuOps VOp where
  ccx := .inl (.gate 3 (.ccx 0 1 2))
  had := .inl (.gate 1 (.h 0))
  meas := .inl .measure
  cz := .inl (.cgate 2 (.cz 0 1))
  rst := .inl .reset
  tof_had := by decide
  tof_meas := by decide
  tof_cz := by decide
  tof_rst := by decide
  bal_ccx := by decide
  bal_had := by decide
  bal_meas := by decide
  bal_cz := by decide
  bal_rst := by decide
  le_had := by decide
  le_meas := by decide
  le_cz := by decide
  le_rst := by decide

/-- Four Toffolis on the same three wires: compute, uncompute, compute, uncompute. -/
def exAnd4 : VProg :=
  .op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <| .op (.inl .alloc) [] [2] <|
  .op (.inl (.gate 3 (.ccx 0 1 2))) [0, 1, 2] [3, 4, 5] <|
  .op (.inl (.gate 3 (.ccx 0 1 2))) [3, 4, 5] [6, 7, 8] <|
  .op (.inl (.gate 3 (.ccx 0 1 2))) [6, 7, 8] [9, 10, 11] <|
  .op (.inl (.gate 3 (.ccx 0 1 2))) [9, 10, 11] [12, 13, 14] .done

/-- A conjunction computed into an ancilla, used as a control, and uncomputed. -/
def exAnd : VProg :=
  .op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <| .op (.inl .alloc) [] [2] <|
  .op (.inl .alloc) [] [3] <|
  .op (.inl (.gate 3 (.ccx 0 1 2))) [0, 1, 2] [4, 5, 6] <|
  .op (.inl (.gate 2 (.cx 0 1))) [6, 3] [7, 8] <|
  .op (.inl (.gate 3 (.ccx 0 1 2))) [4, 5, 7] [9, 10, 11] <|
  .op (.inl .release) [11] [] .done

/-- The uncomputing Toffoli of a conjunction becomes a measurement: two Toffolis become one, at
    equal width, and the program stays linear. -/
example : (Prog.res exAnd).tof = 2 ∧ (Prog.res (muGo vmu 12 [] [] exAnd)).tof = 1 ∧
    (Prog.res (muGo vmu 12 [] [] exAnd)).meas = 1 ∧ Linear (muGo vmu 12 [] [] exAnd) ∧
    (Prog.res (muGo vmu 12 [] [] exAnd)).width = (Prog.res exAnd).width := by
  decide +kernel

/-- Each uncomputing Toffoli of `exAnd4` becomes a measurement with no release after it: four
    Toffolis and no measurement become two Toffolis and two measurements. -/
example : (Prog.res exAnd4).tof = 4 ∧ (Prog.res exAnd4).meas = 0 ∧
    (Prog.res (muGo vmu 15 [] [] exAnd4)).tof = 2 ∧
    (Prog.res (muGo vmu 15 [] [] exAnd4)).meas = 2 := by
  decide +kernel

end CatCrypt.Quantum.Dialect
