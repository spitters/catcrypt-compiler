/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrispLang
public import CatCrypt.Quantum.Programs.QrispPrograms

/-!
# The example programs of `QrispPrograms` in the syntax `QProg`

The four programs of `QrispPrograms`, written as values of `QrispLang.QProg`.

| Program | Constructs | Pool |
|---|---|---|
| `draper` | `control` | `[6]` |
| `oracle` | `withEq` | `[4]` |
| `oracleLadder` | `conjugate`, three nested `compute` | `[4, 5, 6]` |
| `qpe` | `control` | `[3]` |

Each is well typed against its pool, satisfies the soundness statement `Sound` of the
elaboration, and elaborates to the gate list of the corresponding program of
`QrispPrograms`.

The syntax has no constructor for the quantum Fourier transform and none for an AND
ladder. The Fourier stages are written as their lowered gate lists, and the ladder oracle as
`conjugate` of the `X` pattern around three nested `compute` blocks.

## Main results

* `wellTyped_draper`, `wellTyped_oracle`, `wellTyped_oracleLadder`, `wellTyped_qpe`;
* `sound_draper`, `sound_oracle`, `sound_oracleLadder`, `sound_qpe`;
* `elabGates_draper`, `elabGates_oracle`, `elabGates_oracleLadder`, `elabGates_qpe`.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.ControlledGates CatCrypt.Quantum.AndAncilla CatCrypt.Quantum.AndLadder
open CatCrypt.Quantum.Uncomputation CatCrypt.Quantum.QRegister CatCrypt.Quantum.HQPL
open CatCrypt.Quantum.QrunchExport CatCrypt.Quantum.QrispLang CatCrypt.Quantum.QPL
open CatCrypt.Quantum.Programs.QrispPrograms
open CatCrypt.Quantum.QFT (invGates)

namespace CatCrypt.Quantum.Programs.QrispLangPrograms

variable {n : ℕ}

/-- A gate list as a program of the syntax. -/
def ofGates (l : List (Gate n)) : QProg n := l.foldr (fun g p => .seq (.gate g) p) .skip

/-- The elaboration of `ofGates l` is `l`. -/
theorem elabGates_ofGates (l : List (Gate n)) (anc : List (Fin n)) :
    elabGates (ofGates l) anc = l := by
  induction l with
  | nil => rfl
  | cons g l ih => exact congrArg (g :: ·) ih

/-! ## The controlled Draper phase stage -/

/-- The register `[4, 6)` of the two controls. -/
def draperControls : Reg 7 2 := Reg.window (start := 4) (by norm_num)

/-- The Draper phase stage of `QrispPrograms.draperBlock`, under `control` of the qubits
    `4` and `5`. -/
def draper : QProg 7 :=
  .control draperControls
    (.seq (ofGates (lowerRegisterOp (.qft 2 2)))
      (.seq (ofGates draperPhases) (ofGates (lowerRegisterOp (.iqft 2 2)))))

/-- `draper` is well typed against the pool `[6]`. -/
theorem wellTyped_draper : WellTyped [6] draper := by decide

/-- Soundness of the elaboration of `draper`. -/
theorem sound_draper : Sound [6] draper := elab_sound _ _ wellTyped_draper

/-- `draper` elaborates to the gate list of `controlledDraper`. -/
theorem elabGates_draper :
    elabGates draper [6] = controlledDraper.toGates (XQPL.isMeasFree_ofGates _) := by
  unfold controlledDraper XQPL.mcontrolled
  rw [XQPL.toGates_ofGates]
  rfl

/-- The OpenQASM 2 export of `draper`. -/
def draperQASM : String := exportQASM (elabGates draper [6])

/-! ## The Grover oracle by `with r == v` -/

/-- `X` on qubit `5` under `with oracleReg == 5`. -/
def oracle : QProg 6 := .withEq oracleReg 5 (.gate (.X 5))

/-- `oracle` is well typed against the pool `[4]`. -/
theorem wellTyped_oracle : WellTyped [4] oracle := by decide

/-- Soundness of the elaboration of `oracle`. -/
theorem sound_oracle : Sound [4] oracle := elab_sound _ _ wellTyped_oracle

attribute [local irreducible] Reg.withEq in
/-- `oracle` elaborates to the gate list of `groverOracle`. -/
theorem elabGates_oracle :
    elabGates oracle [4] = groverOracle.toGates groverOracle_measFree := by
  unfold groverOracle XQPL.withEq
  rw [XQPL.toGates_ofGates, XQPL.toGates_ofGates]
  simp only [oracle, elabGates]

/-- The OpenQASM 2 export of `oracle`. -/
def oracleQASM : String := exportQASM (elabGates oracle [4])

/-! ## The Grover oracle with an AND ladder -/

/-- The inputs `0`, `1` of the first Toffoli of the ladder. -/
def ladderIns₁ : Reg 8 2 := ⟨![0, 1], by decide⟩

/-- The inputs `4`, `2` of the second Toffoli of the ladder. -/
def ladderIns₂ : Reg 8 2 := ⟨![4, 2], by decide⟩

/-- The inputs `5`, `3` of the third Toffoli of the ladder. -/
def ladderIns₃ : Reg 8 2 := ⟨![5, 3], by decide⟩

/-- The ladder oracle: the `X` pattern of the value `5` by `conjugate`, one `compute` per
    relative-phase Toffoli of the AND ladder, and `CNOT 6 7`, which is `X 7` controlled on
    the ladder target `6`. -/
def oracleLadder : QProg 8 :=
  .conjugate (ofGates (ladderReg.xPattern 5))
    (.compute 4 ladderIns₁ [.rtof 0 1 4]
      (.compute 5 ladderIns₂ [.rtof 4 2 5]
        (.compute 6 ladderIns₃ [.rtof 5 3 6]
          (.gate (.CNOT 6 7)))))

/-- `oracleLadder` is well typed against the pool `[4, 5, 6]`. -/
theorem wellTyped_oracleLadder : WellTyped ladderAncillae oracleLadder := by decide

/-- Soundness of the elaboration of `oracleLadder`. -/
theorem sound_oracleLadder : Sound ladderAncillae oracleLadder :=
  elab_sound _ _ wellTyped_oracleLadder

/-- `oracleLadder` elaborates to the gate list of `groverOracleLadder`. -/
theorem elabGates_oracleLadder :
    elabGates oracleLadder ladderAncillae
      = groverOracleLadder.toGates groverOracleLadder_measFree := by
  unfold groverOracleLadder XQPL.withEqLadder
  rw [XQPL.toGates_ofGates, XQPL.toGates_ofGates]
  rfl

/-- The OpenQASM 2 export of `oracleLadder`. -/
def oracleLadderQASM : String := exportQASM (elabGates oracleLadder ladderAncillae)

/-! ## Phase estimation of `T` -/

/-- `T^k` on qubit `2` under `control` of the counting qubit `c`. -/
def qpeStepProg (c : Fin 4) (k : ℕ) : QProg 4 :=
  .control (qreg1 c) (ofGates (powGates [Gate.T 2] k))

/-- 2-bit phase estimation of `T`. -/
def qpe : QProg 4 :=
  .seq (ofGates [Gate.H 0, Gate.H 1])
    (.seq (qpeStepProg 1 1)
      (.seq (qpeStepProg 0 2) (ofGates (lowerRegisterOp (.iqft 0 2)))))

/-- `qpe` is well typed against the pool `[3]`. -/
theorem wellTyped_qpe : WellTyped [3] qpe := by decide

/-- Soundness of the elaboration of `qpe`. -/
theorem sound_qpe : Sound [3] qpe := elab_sound _ _ wellTyped_qpe

/-- `qpe` elaborates to the gate list of `qpeT`. -/
theorem elabGates_qpe : elabGates qpe [3] = qpeT.toGates qpeT_measFree := by
  rfl

/-- The OpenQASM 2 export of `qpe`. -/
def qpeQASM : String := exportQASM (elabGates qpe [3])

end CatCrypt.Quantum.Programs.QrispLangPrograms
