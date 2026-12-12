/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrunchBlock
public import CatCrypt.Quantum.QrunchExport

/-!
# Raising expanded Toffoli and controlled-phase statements

A statement list that a front end has lowered to one- and two-qubit statements holds each
Toffoli as fifteen statements over `h`, `t`, `tdg`, `cx` and each controlled phase as five
statements over `p`, `cx`, so `QrunchBlock.blockCancelQ`, which acts on `ccx` and `cp`
statements, finds nothing. `raiseQ` reads the list from left to right and replaces each
contiguous expansion by its statement. It recognises three orders of the seven-`T` Toffoli
(`ccxQelib`, the definition of `qelib1.inc`; `ccxImport`, the list `OpenQASMImport.ccxGates`;
`ccxJasp`, the list Qrisp's Jasp emits) and three orders of the controlled phase (`cpQelib`,
`cpImport`, `cpJasp`), and the export of `OpenQASMImport.ccxGates` and `cczGates` over `p`, `ry`,
`cx` (`ccxExport`, `cczExport`). A candidate is raised only when its operands are distinct and the
candidate list is a prefix of the remaining statements.

## Main definitions

* `ccxQelib`, `ccxImport`, `ccxJasp`, `ccxExport`, `cczExport`, `cpQelib`, `cpImport`,
  `cpJasp` — the expansions.
* `raiseAt` — the statement that an expansion at the head of a list is raised to.
* `raiseQ` — the pass.

## Main results

* `qelibListMatrix_ccxExport`, `qelibListMatrix_cczExport` — the exports have the matrix of
  `ccx` and `ccz`.
* `qelibListMatrix_ccxJasp`, `qelibListMatrix_ccxQelib`, `qelibListMatrix_cpJasp`,
  `qelibListMatrix_cpQelib` — the expansions have the matrix of their statement.
* `qelibListMatrix_raiseQ` — the pass keeps the qelib1 matrix.
* `length_raiseQ_le`, `cxCount_raiseQ_le`, `tCost_raiseQ_le`, `distinct_raiseQ` — it raises
  neither the statement count, the `cx` count nor the T-cost and keeps the operands of every
  statement distinct.
* `cxPairs_raiseQ_subset`, `routed_compileQGates_raiseQ` — it adds no qubit pair.
* `norm_compileQGates_raiseQ_sub_le` — the compile theorem for a run behind the pass and the
  block cancellation.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.OpenQASMImport
open CatCrypt.Quantum.OpenQASMImportGates
open CatCrypt.Quantum.Qelib
open CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.Optimization
open CatCrypt.Quantum.Optimization.PhasePolySemantics
open CatCrypt.Quantum.Optimization.PhasePolynomial (Parity)
open CatCrypt.Quantum.Optimization.DisjointCommute (gbit)
open CatCrypt.Quantum.Optimization.CommuteCancel (atomCommB)
open CatCrypt.Quantum.QFT (listMatrix listMatrix_cons listMatrix_nil listMatrix_append)
open CatCrypt.Quantum.QrunchFuse (cxCount isCx)
open CatCrypt.Quantum.QrunchRound
open CatCrypt.Quantum.QrunchConnect (stmtPairs cxPairs cxPairs_cons cxPairs_append StagePairs Routed
  cxPairs_subset_of_routed)
open CatCrypt.Quantum.QrunchBlock

namespace CatCrypt.Quantum.QrunchRaise

variable {n : ℕ}

/-! ## The expansions -/

/-- The Toffoli of `qelib1.inc` with controls `a`, `b` and target `t`, as statements. -/
def ccxQelib (a b t : Fin n) : List (QGate n) :=
  [.h t, .cx b t, .tdg t, .cx a t, .t t, .cx b t, .tdg t, .cx a t, .t b, .t t, .h t, .cx a b,
    .t a, .tdg b, .cx a b]

/-- The list `OpenQASMImport.ccxGates a b t`, as statements. -/
def ccxImport (a b t : Fin n) : List (QGate n) :=
  [.h t, .cx b t, .tdg t, .cx a t, .t t, .cx b t, .tdg t, .cx a t, .t b, .t t, .cx a b, .h t,
    .t a, .tdg b, .cx a b]

/-- The Toffoli with controls `a`, `b` and target `t` in the order of Qrisp's Jasp. -/
def ccxJasp (a b t : Fin n) : List (QGate n) :=
  [.h t, .tdg a, .tdg b, .cx t a, .cx b t, .t a, .cx b a, .t t, .cx b t, .tdg a, .cx t a, .t a,
    .tdg t, .cx b a, .h t]

/-- The controlled phase by `x + x` of `qelib1.inc`, as statements. -/
def cpQelib (c t : Fin n) (x : PiLin) : List (QGate n) :=
  [.p c x, .cx c t, .p t (-x), .cx c t, .p t x]

/-- The list `OpenQASMImport.cphaseGates c t (x + x)`, as statements. -/
def cpImport (c t : Fin n) (x : PiLin) : List (QGate n) :=
  [.cx c t, .p t (-x), .cx c t, .p c x, .p t x]

/-- The controlled phase by `x + x` in the order of Qrisp's Jasp. -/
def cpJasp (c t : Fin n) (x : PiLin) : List (QGate n) :=
  [.p t x, .p c x, .cx c t, .p t (-x), .cx c t]

/-- The statements of `QrunchExport.exportQ (ccxGates a b t)`: the Toffoli over `p`, `ry`,
`cx`, each Hadamard as `p π` then `ry (π / 2)`. -/
def ccxExport (a b t : Fin n) : List (QGate n) :=
  [.p t 1, .ry t (1 / 2), .cx b t, .p t (-(1 / 4)), .cx a t, .p t (1 / 4), .cx b t,
    .p t (-(1 / 4)), .cx a t, .p b (1 / 4), .p t (1 / 4), .cx a b, .p t 1, .ry t (1 / 2),
    .p a (1 / 4), .p b (-(1 / 4)), .cx a b]

/-- The statements of `QrunchExport.exportQ (cczGates a b t)`: the Toffoli export between two
Hadamard exports. -/
def cczExport (a b t : Fin n) : List (QGate n) :=
  [.p t 1, .ry t (1 / 2)] ++ ccxExport a b t ++ [.p t 1, .ry t (1 / 2)]

/-! ## The pass -/

/-- The Toffoli and `ccz` statements that the head of a list may expand, each with its
expansion. -/
def ccxCands : List (QGate n) → List (QGate n × List (QGate n))
  | .h t :: .cx b _ :: _ :: .cx a _ :: _ =>
    [(.ccx a b t, ccxQelib a b t), (.ccx a b t, ccxImport a b t)]
  | .h t :: .tdg a :: .tdg b :: _ => [(.ccx a b t, ccxJasp a b t)]
  | .p t _ :: .ry _ _ :: .cx b _ :: _ :: .cx a _ :: _ => [(.ccx a b t, ccxExport a b t)]
  | .p t _ :: .ry _ _ :: .p _ _ :: .ry _ _ :: .cx b _ :: _ :: .cx a _ :: _ =>
    [(.ccz a b t, cczExport a b t)]
  | _ => []

/-- The controlled-phase statements that the head of a list may expand, each with its
expansion. -/
def cpCands : List (QGate n) → List (QGate n × List (QGate n))
  | .p t x :: .p c _ :: _ => [(.cp c t (x + x), cpJasp c t x)]
  | .p c x :: .cx _ t :: _ => [(.cp c t (x + x), cpQelib c t x)]
  | .cx c t :: .p _ y :: _ => [(.cp c t (-y + -y), cpImport c t (-y))]
  | _ => []

/-- The statement that an expansion at the head of `l` is raised to, with the expansion: the
first candidate with distinct operands whose expansion is a prefix of `l`. -/
def raiseAt (l : List (QGate n)) : Option (QGate n × List (QGate n)) :=
  (ccxCands l ++ cpCands l).find? fun p => decide (Distinct p.1) && p.2.isPrefixOf l

/-- The pass with a bound on the number of statements read. -/
def raiseGo : ℕ → List (QGate n) → List (QGate n)
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, x :: xs =>
    match raiseAt (x :: xs) with
    | some p => p.1 :: raiseGo k ((x :: xs).drop p.2.length)
    | none => x :: raiseGo k xs

/-- **The pass**: each expansion of a Toffoli or a controlled phase is replaced by its
statement, from left to right. -/
def raiseQ (l : List (QGate n)) : List (QGate n) := raiseGo l.length l

/-- What a candidate with distinct operands satisfies: the expansion has the matrix of the
statement and its qubit pairs, the statement is no `cx`, and the expansion is not empty. -/
def Sound (p : QGate n × List (QGate n)) : Prop :=
  Distinct p.1 → qelibListMatrix p.2 = qelibMatrix p.1 ∧ stmtPairs p.1 ⊆ cxPairs p.2 ∧
    isCx p.1 = false ∧ p.2 ≠ []

noncomputable section

/-! ## The matrices of the expansions -/

/-- A list of statements with distinct operands and phase `0` has the matrix of its lowered
gate list. -/
theorem qelibListMatrix_eq_listMatrix {l : List (QGate n)} (hd : ∀ g ∈ l, Distinct g)
    (hp : listPhase l = 0) : qelibListMatrix l = listMatrix (l.flatMap lowerQ) := by
  rw [listMatrix_flatMap_lowerQ l hd, hp]
  simp [PiLin.toReal_zero]

/-- `ccxImport a b t` has the matrix of `ccx a b t`. -/
theorem qelibListMatrix_ccxImport {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    qelibListMatrix (ccxImport a b t) = ccxMatrix a b t := by
  have h := qelibListMatrix_eq_listMatrix (l := ccxImport a b t) (by simp [ccxImport, Distinct])
    (by simp [ccxImport, listPhase, phase, PiLin.ext_iff])
  have hl : (ccxImport a b t).flatMap lowerQ = ccxGates a b t := rfl
  rw [h, hl, listMatrix_ccxGates hab hat hbt, ccxMatrix, dite_eq_left hbt]

/-- `ccxQelib a b t` has the matrix of `ccx a b t`. -/
theorem qelibListMatrix_ccxQelib {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    qelibListMatrix (ccxQelib a b t) = ccxMatrix a b t := by
  have hc : Commute (qelibMatrix (.h t)) (qelibMatrix (.cx a b)) :=
    stmtComm_sound (by simp [stmtComm, stmtAtoms, atomCommB, hat.symm, hbt.symm])
  have hm : qelibListMatrix [QGate.h t, .cx a b] = qelibListMatrix [QGate.cx a b, .h t] := by
    simp only [qelibListMatrix, one_mul]
    exact hc.eq.symm
  have hs : ccxQelib a b t = [QGate.h t, .cx b t, .tdg t, .cx a t, .t t, .cx b t, .tdg t,
      .cx a t, .t b, .t t] ++ [QGate.h t, .cx a b] ++ [QGate.t a, .tdg b, .cx a b] := rfl
  have hi : ccxImport a b t = [QGate.h t, .cx b t, .tdg t, .cx a t, .t t, .cx b t, .tdg t,
      .cx a t, .t b, .t t] ++ [QGate.cx a b, .h t] ++ [QGate.t a, .tdg b, .cx a b] := rfl
  rw [← qelibListMatrix_ccxImport hab hat hbt, hs, hi]
  simp only [QrunchBasis.qelibListMatrix_append, hm]

/-- The six `CNOT`s of `ccxJasp` multiply to the identity. -/
theorem cnot_net_ccxJasp {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    embedGate2 n b a cnot hab.symm * (embedGate2 n t a cnot hat.symm *
      (embedGate2 n b t cnot hbt * (embedGate2 n b a cnot hab.symm *
        (embedGate2 n b t cnot hbt * embedGate2 n t a cnot hat.symm)))) = 1 := by
  have h1 : embedGate2 n b a cnot hab.symm * embedGate2 n t a cnot hat.symm =
      embedGate2 n t a cnot hat.symm * embedGate2 n b a cnot hab.symm :=
    embedGate2_cnot_comm_target hab.symm hat.symm
  have h2 : Commute (qelibMatrix (.cx b a)) (qelibMatrix (.cx b t)) :=
    stmtComm_sound (by simp [stmtComm, stmtAtoms, atomCommB, hat, hab, hbt])
  have h2' : embedGate2 n b a cnot hab.symm * embedGate2 n b t cnot hbt =
      embedGate2 n b t cnot hbt * embedGate2 n b a cnot hab.symm := by
    simpa [qelibMatrix, gateEmbedding, hab.symm, hbt] using h2.eq
  rw [← mul_assoc (embedGate2 n b a cnot hab.symm), h1, mul_assoc,
    ← mul_assoc (embedGate2 n b a cnot hab.symm), h2', mul_assoc, cnot_mul_cnot_mul,
    cnot_mul_cnot_mul, embedGate2_mul, cnot_sq, embedGate2_one]

/-- The `CNOT`-and-`T` part of `ccxJasp`: the doubly controlled `Z`. -/
theorem listMatrix_ccxJaspPhase {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    listMatrix [Gate.Tdg a, .Tdg b, .CNOT t a, .CNOT b t, .T a, .CNOT b a, .T t, .CNOT b t,
      .Tdg a, .CNOT t a, .T a, .Tdg t, .CNOT b a]
      = ctrlMatrix a (embedGate2 n b t czGate hbt) := by
  have hC : ∀ {x y : Fin n} (h : x ≠ y), gateEmbedding (Gate.CNOT x y) = embedGate2 n x y cnot h :=
    fun h => by simp only [gateEmbedding, dite_eq_right h]
  have hT : ∀ q : Fin n, gateEmbedding (Gate.T q) = phaseDiag (singletonParity q) (Real.pi / 4) :=
    fun q => by rw [gateEmbedding, tGate_eq_rzGate, rz_embed_eq_phaseDiag]
  have hTd : ∀ q : Fin n,
      gateEmbedding (Gate.Tdg q) = phaseDiag (singletonParity q) (-(Real.pi / 4)) :=
    fun q => by rw [gateEmbedding, tDaggerGate_eq_rzGate, rz_embed_eq_phaseDiag]
  simp only [listMatrix_cons, listMatrix_nil, one_mul, hC hat.symm, hC hbt, hC hab.symm, hT, hTd,
    mul_assoc, cnot_mul_phaseDiag_mul, cnot_mul_phaseDiag, cnot_net_ccxJasp hab hat hbt, mul_one]
  have hpi : Complex.exp (-(Complex.I * Real.pi)) = Complex.exp (Complex.I * Real.pi) := by
    rw [Complex.exp_neg, mul_comm, Complex.exp_pi_mul_I]
    norm_num
  have hz : rzGate Real.pi = rzGate (-Real.pi) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rzGate, hpi]
  rw [embedGate2_czGate, pauliZ_eq_rzGate, hz, ctrlMatrix_ctrlMatrix_rzGate]
  simp only [phaseDiag, Matrix.diagonal_mul_diagonal, ← Complex.exp_add]
  congr 1
  funext x
  congr 1
  simp only [parityForm_cnotParity, parityForm_singletonParity, singletonParity, cnotParity,
    decide_true, ite_true, Bool.xor_true, bitZ]
  generalize gbit n a x.val = u
  generalize gbit n b x.val = v
  generalize gbit n t x.val = w
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    simp [Ne.symm hat, Ne.symm hbt, hab, hat, ZMod.val_one,
      show ((1 : ZMod 2) + 1) = 0 from by decide]
  ring

/-- `ccxJasp a b t` has the matrix of `ccx a b t`. -/
theorem qelibListMatrix_ccxJasp {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    qelibListMatrix (ccxJasp a b t) = ccxMatrix a b t := by
  have h := qelibListMatrix_eq_listMatrix (l := ccxJasp a b t) (by simp [ccxJasp, Distinct])
    (by simp [ccxJasp, listPhase, phase, PiLin.ext_iff])
  have hl : (ccxJasp a b t).flatMap lowerQ = Gate.H t :: ([Gate.Tdg a, .Tdg b, .CNOT t a,
      .CNOT b t, .T a, .CNOT b a, .T t, .CNOT b t, .Tdg a, .CNOT t a, .T a, .Tdg t,
      .CNOT b a] ++ [Gate.H t]) := rfl
  rw [h, hl, listMatrix_cons, listMatrix_append, listMatrix_cons, listMatrix_nil, one_mul,
    listMatrix_ccxJaspPhase hab hat hbt, ccxMatrix, dite_eq_left hbt]
  simp only [gateEmbedding]
  rw [mul_ctrlMatrix_mul (commOn_embedGate1 (Ne.symm hat) _) (embedGate1_hadamard_mul_self t),
    hadamard_czGate_hadamard]

/-- A phase and its inverse on one qubit cancel. -/
theorem pMatrix_neg_mul (q : Fin n) (x : PiLin) :
    qelibMatrix (.p q (-x)) * qelibMatrix (.p q x) = 1 := by
  simp only [qelibMatrix]
  rw [embedGate1_mul, CommuteMergeSound.rzGate_mul_rzGate]
  have h0 : x.toReal + (-x).toReal = 0 := by
    simp [PiLin.toReal]
    ring
  rw [h0, FusionSound.rzGate_zero, embedGate1_one]

/-- `cpImport c t x` has the matrix of `cp c t (x + x)`. -/
theorem qelibListMatrix_cpImport {c t : Fin n} (hct : c ≠ t) (x : PiLin) :
    qelibListMatrix (cpImport c t x) = qelibMatrix (.cp c t (x + x)) := by
  have h := qelibListMatrix_eq_listMatrix (l := cpImport c t x) (by simp [cpImport, Distinct])
    (by simp [cpImport, listPhase, phase, PiLin.ext_iff])
  have hl : (cpImport c t x).flatMap lowerQ = cphaseGates c t (x + x) := by
    simp [cpImport, lowerQ, cphaseGates, PiLin.ext_iff]
  rw [h, hl, listMatrix_cphaseGates hct]
  rfl

/-- The product of the three middle statements of a controlled phase commutes with a phase on
the control. -/
theorem commute_p_core {c t : Fin n} (hct : c ≠ t) (x y : PiLin) :
    Commute (qelibMatrix (.p c x))
      (qelibMatrix (.cx c t) * qelibMatrix (.p t y) * qelibMatrix (.cx c t)) := by
  have hX : Commute (qelibMatrix (.p c x)) (qelibMatrix (.cx c t)) :=
    stmtComm_sound (by simp [stmtComm, stmtAtoms, atomCommB, hct])
  have hN : Commute (qelibMatrix (.p c x)) (qelibMatrix (.p t y)) :=
    stmtComm_sound (by simp [stmtComm, stmtAtoms, atomCommB, hct])
  exact (hX.mul_right hN).mul_right hX

/-- `cpQelib c t x` has the matrix of `cp c t (x + x)`. -/
theorem qelibListMatrix_cpQelib {c t : Fin n} (hct : c ≠ t) (x : PiLin) :
    qelibListMatrix (cpQelib c t x) = qelibMatrix (.cp c t (x + x)) := by
  have hB := commute_p_core hct x (-x)
  rw [← qelibListMatrix_cpImport hct x]
  simp only [cpQelib, cpImport, qelibListMatrix, one_mul]
  calc _ = qelibMatrix (.p t x) * ((qelibMatrix (.cx c t) * qelibMatrix (.p t (-x)) *
        qelibMatrix (.cx c t)) * qelibMatrix (.p c x)) := by simp only [mul_assoc]
    _ = qelibMatrix (.p t x) * (qelibMatrix (.p c x) * (qelibMatrix (.cx c t) *
        qelibMatrix (.p t (-x)) * qelibMatrix (.cx c t))) := by rw [hB.eq]
    _ = _ := by simp only [mul_assoc]

/-- `cpJasp c t x` has the matrix of `cp c t (x + x)`. -/
theorem qelibListMatrix_cpJasp {c t : Fin n} (hct : c ≠ t) (x : PiLin) :
    qelibListMatrix (cpJasp c t x) = qelibMatrix (.cp c t (x + x)) := by
  have hI := qelibListMatrix_cpImport hct x
  have hBD := commute_p_core hct x (-x)
  have hAB : Commute (qelibMatrix (.p t x)) (qelibMatrix (.p c (-x))) :=
    stmtComm_sound (by simp [stmtComm, stmtAtoms, atomCommB, hct.symm])
  have hAN : Commute (qelibMatrix (.p t x)) (qelibMatrix (.p t (-x))) :=
    stmtComm_sound (by simp [stmtComm, stmtAtoms, atomCommB])
  have hAC : Commute (qelibMatrix (.p t x)) (qelibMatrix (.cp c t (x + x))) :=
    stmtComm_sound (by simp [stmtComm, stmtAtoms, atomCommB, hct.symm])
  have hAB' : Commute (qelibMatrix (.p t x)) (qelibMatrix (.p c x)) :=
    stmtComm_sound (by simp [stmtComm, stmtAtoms, atomCommB, hct.symm])
  simp only [cpImport, qelibListMatrix, one_mul] at hI
  have hD : qelibMatrix (.cx c t) * qelibMatrix (.p t (-x)) * qelibMatrix (.cx c t) =
      qelibMatrix (.p c (-x)) * (qelibMatrix (.p t (-x)) * qelibMatrix (.cp c t (x + x))) := by
    rw [← hI]
    simp only [← mul_assoc]
    rw [mul_assoc (qelibMatrix (.p c (-x))), pMatrix_neg_mul, mul_one, pMatrix_neg_mul, one_mul]
  have hAD : Commute (qelibMatrix (.p t x))
      (qelibMatrix (.cx c t) * qelibMatrix (.p t (-x)) * qelibMatrix (.cx c t)) := by
    rw [hD]
    exact hAB.mul_right (hAN.mul_right hAC)
  rw [← hI]
  simp only [cpJasp, qelibListMatrix, one_mul]
  calc _ = (qelibMatrix (.cx c t) * qelibMatrix (.p t (-x)) * qelibMatrix (.cx c t)) *
        (qelibMatrix (.p c x) * qelibMatrix (.p t x)) := by simp only [mul_assoc]
    _ = (qelibMatrix (.p c x) * qelibMatrix (.p t x)) * (qelibMatrix (.cx c t) *
        qelibMatrix (.p t (-x)) * qelibMatrix (.cx c t)) :=
      ((hBD.mul_left hAD).eq).symm
    _ = _ := by rw [hAB'.eq.symm]; simp only [mul_assoc]

/-- The export of the seven-`T` Toffoli list is `ccxExport`. -/
theorem exportQ_ccxGates (a b t : Fin n) :
    QrunchExport.exportQ (ccxGates a b t) = ccxExport a b t := by
  simp [QrunchExport.exportQ, ccxGates, QrunchBasis.toQelib, QrunchBasis.gateQ, ccxExport]

/-- The export of the seven-`T` Toffoli list has the phase `0`. -/
theorem exportPhase_ccxGates (a b t : Fin n) :
    QrunchExport.exportPhase (ccxGates a b t) = 0 := by
  simp [QrunchExport.exportPhase, ccxGates, QrunchBasis.toQelib, QrunchBasis.gateQ,
    PiLin.ext_iff]

/-- The export of the `ccz` list is `cczExport`. -/
theorem exportQ_cczGates (a b t : Fin n) :
    QrunchExport.exportQ (cczGates a b t) = cczExport a b t := by
  simp [QrunchExport.exportQ, cczGates, ccxGates, QrunchBasis.toQelib, QrunchBasis.gateQ,
    cczExport, ccxExport]

/-- The export of the `ccz` list has the phase `0`. -/
theorem exportPhase_cczGates (a b t : Fin n) :
    QrunchExport.exportPhase (cczGates a b t) = 0 := by
  simp [QrunchExport.exportPhase, cczGates, ccxGates, QrunchBasis.toQelib, QrunchBasis.gateQ,
    PiLin.ext_iff]

/-- `ccxExport a b t` has the matrix of `ccx a b t`. -/
theorem qelibListMatrix_ccxExport {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    qelibListMatrix (ccxExport a b t) = ccxMatrix a b t := by
  have h := QrunchExport.qelibListMatrix_exportQ (ccxGates a b t)
    (by simp [ccxGates, QrunchBasis.NoRz])
  rw [exportQ_ccxGates, exportPhase_ccxGates, listMatrix_ccxGates hab hat hbt] at h
  simpa [PiLin.toReal_zero, ccxMatrix, hbt] using h

/-- `cczExport a b t` has the matrix of `ccz a b t`. -/
theorem qelibListMatrix_cczExport {a b t : Fin n} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    qelibListMatrix (cczExport a b t) = cczMatrix a b t := by
  have h := QrunchExport.qelibListMatrix_exportQ (cczGates a b t)
    (by simp [cczGates, ccxGates, QrunchBasis.NoRz])
  rw [exportQ_cczGates, exportPhase_cczGates, listMatrix_cczGates hab hat hbt] at h
  simpa [PiLin.toReal_zero, cczMatrix, hbt] using h

/-! ## The candidates are sound -/

/-- A Toffoli expansion with all three `cx` pairs is a sound candidate for `ccx a b t`. -/
theorem sound_ccx {a b t : Fin n} {e : List (QGate n)}
    (hm : a ≠ b → a ≠ t → b ≠ t → qelibListMatrix e = ccxMatrix a b t)
    (hp : stmtPairs (.ccx a b t) ⊆ cxPairs e) (he : e ≠ []) : Sound (.ccx a b t, e) :=
  fun hd => ⟨hm hd.1 hd.2.1 hd.2.2, hp, rfl, he⟩

/-- Every Toffoli candidate is sound. -/
theorem sound_ccxCands (l : List (QGate n)) : ∀ p ∈ ccxCands l, Sound p := by
  intro p hp
  unfold ccxCands at hp
  split at hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact sound_ccx qelibListMatrix_ccxQelib (by simp [stmtPairs, cxPairs, ccxQelib])
        (by simp [ccxQelib])
    · exact sound_ccx qelibListMatrix_ccxImport (by simp [stmtPairs, cxPairs, ccxImport])
        (by simp [ccxImport])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact sound_ccx qelibListMatrix_ccxJasp (by simp [stmtPairs, cxPairs, ccxJasp])
      (by simp [ccxJasp])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact sound_ccx qelibListMatrix_ccxExport (by simp [stmtPairs, cxPairs, ccxExport])
      (by simp [ccxExport])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact fun hd => ⟨qelibListMatrix_cczExport hd.1 hd.2.1 hd.2.2,
      by simp [stmtPairs, cxPairs, cczExport, ccxExport], rfl, by simp [cczExport]⟩
  · simp at hp

/-- A controlled-phase expansion with the `cx` pair is a sound candidate for `cp c t θ`. -/
theorem sound_cp {c t : Fin n} {θ : PiLin} {e : List (QGate n)}
    (hm : c ≠ t → qelibListMatrix e = qelibMatrix (.cp c t θ))
    (hp : stmtPairs (.cp c t θ) ⊆ cxPairs e) (he : e ≠ []) : Sound (.cp c t θ, e) :=
  fun hd => ⟨hm hd, hp, rfl, he⟩

/-- Every controlled-phase candidate is sound. -/
theorem sound_cpCands (l : List (QGate n)) : ∀ p ∈ cpCands l, Sound p := by
  intro p hp
  unfold cpCands at hp
  split at hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact sound_cp (fun h => qelibListMatrix_cpJasp h _) (by simp [stmtPairs, cxPairs, cpJasp])
      (by simp [cpJasp])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact sound_cp (fun h => qelibListMatrix_cpQelib h _) (by simp [stmtPairs, cxPairs, cpQelib])
      (by simp [cpQelib])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact sound_cp (fun h => qelibListMatrix_cpImport h _) (by simp [stmtPairs, cxPairs, cpImport])
      (by simp [cpImport])
  · simp at hp

/-- What `raiseAt` returns: a statement with distinct operands and an expansion that is a
prefix of the list and satisfies the conclusions of `Sound`. -/
theorem raiseAt_spec {l : List (QGate n)} {p : QGate n × List (QGate n)}
    (h : raiseAt l = some p) :
    Distinct p.1 ∧ l = p.2 ++ l.drop p.2.length ∧ qelibListMatrix p.2 = qelibMatrix p.1 ∧
      stmtPairs p.1 ⊆ cxPairs p.2 ∧ isCx p.1 = false ∧ p.2 ≠ [] := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at hp
  obtain ⟨hd, r, rfl⟩ := hp
  have hs : Sound p := by
    rcases List.mem_append.mp hm with hm | hm
    · exact sound_ccxCands _ p hm
    · exact sound_cpCands _ p hm
  obtain ⟨h1, h2, h3, h4⟩ := hs hd
  exact ⟨hd, by simp, h1, h2, h3, h4⟩

/-! ## The pass keeps the matrix, the counts and the pairs -/

/-- The bounded pass keeps the matrix. -/
theorem qelibListMatrix_raiseGo :
    ∀ (k : ℕ) (l : List (QGate n)), qelibListMatrix (raiseGo k l) = qelibListMatrix l
  | 0, l => by simp [raiseGo]
  | _ + 1, [] => by simp [raiseGo]
  | k + 1, x :: xs => by
    have hcons : ∀ (g : QGate n) (l : List (QGate n)),
        qelibListMatrix (g :: l) = qelibListMatrix l * qelibMatrix g := fun _ _ => rfl
    simp only [raiseGo]
    split
    · next p hp =>
      obtain ⟨-, hl, hm, -⟩ := raiseAt_spec hp
      have ih := qelibListMatrix_raiseGo k ((x :: xs).drop p.2.length)
      have e := congrArg qelibListMatrix hl
      rw [e, QrunchBasis.qelibListMatrix_append, hm, hcons, ih]
    · rw [hcons, hcons, qelibListMatrix_raiseGo k xs]

/-- The bounded pass does not raise an additive measure that no raised statement exceeds on
its expansion. -/
theorem raiseGo_sum_le {f : QGate n → ℕ}
    (hf : ∀ (l : List (QGate n)) (p : QGate n × List (QGate n)), raiseAt l = some p →
      f p.1 ≤ (p.2.map f).sum) :
    ∀ (k : ℕ) (l : List (QGate n)), ((raiseGo k l).map f).sum ≤ (l.map f).sum
  | 0, l => by simp [raiseGo]
  | _ + 1, [] => by simp [raiseGo]
  | k + 1, x :: xs => by
    simp only [raiseGo]
    split
    · next p hp =>
      have h1 := hf _ p hp
      have h2 := raiseGo_sum_le hf k ((x :: xs).drop p.2.length)
      have e := congrArg (fun l => (l.map f).sum) (raiseAt_spec hp).2.1
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at e ⊢
      omega
    · have h2 := raiseGo_sum_le hf k xs
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The bounded pass keeps the operands of every statement distinct. -/
theorem distinct_raiseGo :
    ∀ (k : ℕ) (l : List (QGate n)), (∀ g ∈ l, Distinct g) → ∀ g ∈ raiseGo k l, Distinct g
  | 0, l => by simp [raiseGo]
  | _ + 1, [] => by simp [raiseGo]
  | k + 1, x :: xs => by
    intro hl
    simp only [raiseGo]
    split
    · next p hp =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact (raiseAt_spec hp).1
      · exact distinct_raiseGo k _ (fun g' hg' => hl g' (List.mem_of_mem_drop hg')) g hg
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · grind
      · exact distinct_raiseGo k xs (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')) g hg

/-- The bounded pass adds no qubit pair. -/
theorem cxPairs_raiseGo_subset :
    ∀ (k : ℕ) (l : List (QGate n)), cxPairs (raiseGo k l) ⊆ cxPairs l
  | 0, l => by simp [raiseGo]
  | _ + 1, [] => by simp [raiseGo]
  | k + 1, x :: xs => by
    simp only [raiseGo]
    split
    · next p hp =>
      have h1 := (raiseAt_spec hp).2.2.2.1
      have h2 := cxPairs_raiseGo_subset k ((x :: xs).drop p.2.length)
      have e := congrArg cxPairs (raiseAt_spec hp).2.1
      rw [e]
      grind [cxPairs_cons, cxPairs_append]
    · have h2 := cxPairs_raiseGo_subset k xs
      grind [cxPairs_cons]

/-- **The pass is exact**: its output has the qelib1 matrix of its input. -/
theorem qelibListMatrix_raiseQ (l : List (QGate n)) :
    qelibListMatrix (raiseQ l) = qelibListMatrix l :=
  qelibListMatrix_raiseGo l.length l

/-- **The pass does not lengthen the list.** -/
theorem length_raiseQ_le (l : List (QGate n)) : (raiseQ l).length ≤ l.length := by
  have hf : ∀ (l : List (QGate n)) (p : QGate n × List (QGate n)), raiseAt l = some p →
      1 ≤ (p.2.map fun _ => 1).sum := by
    intro l p hp
    have hne := (raiseAt_spec hp).2.2.2.2.2
    cases hq : p.2 with
    | nil => grind
    | cons g r => simp
  simpa [raiseQ] using raiseGo_sum_le (f := fun _ => 1) hf l.length l

/-- The `cx` count of a list is the sum of the indicators of its `cx` statements. -/
theorem cxCount_eq_sum (l : List (QGate n)) :
    cxCount l = (l.map fun g => if isCx g then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons g l ih => by_cases hg : isCx g = true <;> simp [cxCount, hg] at ih ⊢ <;> omega

/-- **The pass does not raise the `cx` count.** -/
theorem cxCount_raiseQ_le (l : List (QGate n)) : cxCount (raiseQ l) ≤ cxCount l := by
  rw [cxCount_eq_sum, cxCount_eq_sum]
  exact raiseGo_sum_le (fun _ p hp => by simp [(raiseAt_spec hp).2.2.2.2.1]) l.length l

/-- The T-cost of a rotation by `-θ` is that of the rotation by `θ`. -/
theorem angleTCost_neg (θ : PiLin) : angleTCost (-θ) = angleTCost θ := by
  simp [angleTCost, Int.neg_emod_two]

/-- A rotation by `π` is Clifford. -/
theorem angleTCost_one : angleTCost 1 = 0 := by
  simp [angleTCost]

/-- A rotation by `π / 2` is Clifford. -/
theorem angleTCost_half : angleTCost (1 / 2) = 0 := by
  decide +kernel

/-- A rotation by `π / 4` costs one T gate. -/
theorem angleTCost_quarter : angleTCost (1 / 4) = 1 := by
  simp [angleTCost]

/-- The T-cost of a controlled phase by `x + x`: three rotations by `x`. -/
theorem stmtTCost_cp_add_self (c t : Fin n) (x : PiLin) :
    stmtTCost (.cp c t (x + x)) = 3 * angleTCost x := by
  have h : (⟨(x + x).a / 2, (x + x).b / 2⟩ : PiLin) = x := by
    ext <;> simp
  simp only [stmtTCost, h]

/-- A raised statement has at most the T-cost of its expansion. -/
theorem stmtTCost_raiseAt {l : List (QGate n)} {p : QGate n × List (QGate n)}
    (h : raiseAt l = some p) : stmtTCost p.1 ≤ (p.2.map stmtTCost).sum := by
  have hm := List.mem_of_find?_eq_some h
  rcases List.mem_append.mp hm with hm | hm
  · unfold ccxCands at hm
    split at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    · rcases hm with rfl | rfl <;> simp [stmtTCost, ccxQelib, ccxImport]
    · subst hm
      simp [stmtTCost, ccxJasp]
    · subst hm
      simp only [stmtTCost, ccxExport, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        angleTCost_neg, angleTCost_one, angleTCost_half, angleTCost_quarter]
      grind
    · subst hm
      simp only [stmtTCost, cczExport, ccxExport, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.map_append, List.sum_append, angleTCost_neg, angleTCost_one,
        angleTCost_half, angleTCost_quarter]
      grind
  · unfold cpCands at hm
    split at hm <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;> subst hm <;>
      simp only [stmtTCost_cp_add_self] <;>
      simp [stmtTCost, cpJasp, cpQelib, cpImport, angleTCost_neg] <;> omega

/-- **The pass does not raise the T-cost.** -/
theorem tCost_raiseQ_le (l : List (QGate n)) : tCost (raiseQ l) ≤ tCost l :=
  raiseGo_sum_le (fun _ _ h => stmtTCost_raiseAt h) l.length l

/-- **The pass keeps the operands of every statement distinct.** -/
theorem distinct_raiseQ (l : List (QGate n)) (hl : ∀ g ∈ l, Distinct g) :
    ∀ g ∈ raiseQ l, Distinct g :=
  distinct_raiseGo l.length l hl

/-- **The pass adds no qubit pair**: the pairs of its output are among those of its input. -/
theorem cxPairs_raiseQ_subset (l : List (QGate n)) : cxPairs (raiseQ l) ⊆ cxPairs l :=
  cxPairs_raiseGo_subset l.length l

open scoped Matrix.Norms.L2Operator in
/-- **The compile theorem behind the pass and the block cancellation.** For a run on the output
of `blockCancelQ (raiseQ qs)` whose first round does not refuse, the qelib1 matrix of the input
`qs` is within the snap bound plus the sum of the bounds of the rounds of the output
permutation after `e^{-iΦ}` times the qelib1 matrix of the output, `Φ` the sum of the exact
phases of the rounds. -/
theorem norm_compileQGates_raiseQ_sub_le {stage : Circuit n → ResynthLevel.Resynth n}
    (hS : StageBound stage) (k : ℕ) (elide snap : Bool) (qs : List (QGate n)) (cost : Cost)
    (h : (compileQGates stage k elide snap (blockCancelQ (raiseQ qs)) cost).rounds ≠ []) :
    ‖qelibListMatrix qs -
        SwapElide.wireMatrix
          (compileQGates stage k elide snap (blockCancelQ (raiseQ qs)) cost).perm *
        (Complex.exp (-(Complex.I *
            (sumPhase
              (compileQGates stage k elide snap (blockCancelQ (raiseQ qs)) cost).rounds).toReal)) •
          qelibListMatrix (compileQGates stage k elide snap (blockCancelQ (raiseQ qs)) cost).out)‖ ≤
      ((compileQGates stage k elide snap (blockCancelQ (raiseQ qs)) cost).snapEps +
        sumEps (compileQGates stage k elide snap (blockCancelQ (raiseQ qs)) cost).rounds : ℚ) := by
  have hc := norm_compileQGates_blockCancelQ_sub_le hS k elide snap (raiseQ qs) cost h
  rwa [qelibListMatrix_raiseQ] at hc

/-- **The whole run behind the pass keeps connectivity**, without swap elision and for a stage
that keeps it. -/
theorem cxPairs_compileQGates_raiseQ_subset
    {stage : Circuit n → ResynthLevel.Resynth n} (hS : StagePairs stage) (k : ℕ) (snap : Bool)
    (qs : List (QGate n)) :
    cxPairs (compileQGates stage k false snap (blockCancelQ (raiseQ qs))).out ⊆ cxPairs qs :=
  List.Subset.trans (cxPairs_compileQGates_blockCancelQ_subset hS k snap _)
    (cxPairs_raiseQ_subset qs)

/-- **Route, then raise, cancel blocks and compile**: the run behind the pass, without swap
elision and at a stage that keeps connectivity, maps a statement list routed on a coupling map
to one routed on the map. -/
theorem routed_compileQGates_raiseQ {cg : HardwareRouting.CouplingGraph n}
    {stage : Circuit n → ResynthLevel.Resynth n} (hS : StagePairs stage) (k : ℕ) (snap : Bool)
    {qs : List (QGate n)} (hq : Routed cg qs) :
    Routed cg (compileQGates stage k false snap (blockCancelQ (raiseQ qs))).out :=
  cxPairs_subset_of_routed (cxPairs_compileQGates_raiseQ_subset hS k snap qs) hq

end

/-! ## The pass fires

The Toffoli that Qrisp's Jasp emits is raised to one `ccx`, each expansion to its statement,
and two Jasp Toffolis around a Jasp controlled phase on their controls reduce to the controlled
phase under the block cancellation. -/

example : raiseQ [QGate.h (1 : Fin 3), .tdg 0, .tdg 2, .cx 1 0, .cx 2 1, .t 0, .cx 2 0, .t 1,
    .cx 2 1, .tdg 0, .cx 1 0, .t 0, .tdg 1, .cx 2 0, .h 1] = [.ccx 0 2 1] := by decide +kernel

example : raiseQ (ccxQelib (0 : Fin 3) 1 2) = [.ccx 0 1 2] := by decide +kernel

example : raiseQ (QrunchExport.exportQ (ccxGates (0 : Fin 3) 1 2)) = [.ccx 0 1 2] := by
  decide +kernel

example : raiseQ (QrunchExport.exportQ (cczGates (0 : Fin 3) 1 2)) = [.ccz 0 1 2] := by
  decide +kernel

example : blockCancelQ (raiseQ (QrunchExport.exportQ (ccxGates (0 : Fin 3) 1 2 ++
    ccxGates 0 1 2))) = [] := by decide +kernel

example : raiseQ (cpJasp (1 : Fin 2) 0 (1 / 7)) = [.cp 1 0 (1 / 7 + 1 / 7)] := by decide +kernel

example : blockCancelQ (raiseQ (ccxJasp (0 : Fin 3) 2 1 ++ cpJasp 0 2 (1 / 5) ++ ccxJasp 0 2 1)) =
    [.cp 0 2 (1 / 5 + 1 / 5)] := by decide +kernel

end CatCrypt.Quantum.QrunchRaise
