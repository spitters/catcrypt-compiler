/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.XQPLEnv

/-!
# Programs written in the Qrisp-like environments of XQPL

Four example programs over the operations `RegisterOps n ⊕ RevOp n`, each written with an
environment of `XQPLEnv` that has a counterpart in Qrisp:

| Program | Environment | Qrisp counterpart | Qubits |
|---|---|---|---|
| `controlledDraper` | `XQPL.mcontrolled` | `with control([a, b]):` around a Fourier addition stage | 7 |
| `groverOracle` | `XQPL.withEq` | `with x == 5:` | 6 |
| `groverOracleLadder` | `XQPL.withEqLadder` | `with x == 5:`, with an AND ladder | 8 |
| `qpeT` | `XQPL.mcontrolled` | phase estimation with `with control(c):` | 4 |

The correspondence names the construct; no statement here relates these programs to the
circuits that Qrisp itself generates.

For each program there is a statement of its unitary on clean ancillae and a statement that
its OpenQASM 2 export reads back as its matrix times an exact phase
(`XQPL.qelibListMatrix_export_xqpl`). The programs are computable, since their gate lists use
only the `OpGateList` instances, and `lake exe qrisp-export <dir>` writes the four files
(`Benchmark.QrispProgramsExport`).

## Main results

* `unitary_controlledDraper`: on a clean ancilla the program is the doubly controlled adder stage.
* `unitary_groverOracle`: on a clean ancilla the program flips the target where the register
  holds `5`.
* `unitary_groverOracleLadder`: on clean ancillae `4`, `5`, `6` the ladder program flips the
  target `7` where the register holds `5`.
* `unitary_qpeT`: the matrix of the phase estimation of `T` on a clean ancilla.
* `export_controlledDraper`, `export_groverOracle`, `export_groverOracleLadder`, `export_qpeT`:
  the export of each program.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.ControlledGates CatCrypt.Quantum.AndAncilla
open CatCrypt.Quantum.Uncomputation CatCrypt.Quantum.QRegister CatCrypt.Quantum.HQPL
open CatCrypt.Quantum.QrunchBasis CatCrypt.Quantum.QPL CatCrypt.Quantum.QrunchExport
open CatCrypt.Quantum.OpenQASMImport CatCrypt.Quantum.Qelib
open CatCrypt.Quantum.QFT (listMatrix invGates)

namespace CatCrypt.Quantum.Programs.QrispPrograms

/-- Programs of the language on `n` qubits. -/
abbrev Prog (n : ℕ) : Type 1 := XQPL (RegisterOps n ⊕ RevOp n) n Unit

/-! ## A controlled Draper phase stage -/

/-- The controlled phases of Draper's adder of `a = (0, 1)` into the Fourier image of
    `b = (2, 3)`, qubit `0` of each register most significant: phase `π` from `a₀` on `b₁`
    and from `a₁` on `b₀`, phase `π / 2` from `a₁` on `b₁`. -/
def draperPhases : List (Gate 7) :=
  OpenQASMImport.cphaseGates 0 3 (PiLin.ofPi 1) ++ OpenQASMImport.cphaseGates 1 2 (PiLin.ofPi 1)
    ++ OpenQASMImport.cphaseGates 1 3 (PiLin.ofPi (1 / 2))

/-- The phase stage of Draper's adder: the QFT on `b`, the phases, the inverse QFT on `b`. -/
def draperBlock : Prog 7 :=
  .custom (.inl (.qft 2 2)) <| XQPL.applyGates draperPhases <| .custom (.inl (.iqft 2 2)) (.ret ())

theorem draperBlock_measFree : draperBlock.isMeasFree := by decide

/-- The Draper phase stage controlled on the qubits `4` and `5` through the ancilla `6`. -/
def controlledDraper : Prog 7 := XQPL.mcontrolled [4, 5] 6 draperBlock draperBlock_measFree

/-- On ancilla `|0⟩`, `controlledDraper` is the Draper stage controlled on `4` and `5`. -/
theorem unitary_controlledDraper :
    controlledDraper.unitary (XQPL.isMeasFree_ofGates _) * embedGate1 7 6 proj0
      = mctrlMatrix [4, 5] (draperBlock.unitary draperBlock_measFree) * embedGate1 7 6 proj0 := by
  exact XQPL.unitary_mcontrolled (by decide) (by decide) (by decide)

theorem noRz_controlledDraper :
    ∀ g ∈ controlledDraper.toGates (XQPL.isMeasFree_ofGates _), NoRz g :=
  XQPL.noRz_mcontrolled (by decide)

/-! ## A Grover oracle by `with r == v` -/

section GroverOracle

/- The gate list of `Reg.withEq` is not unfolded by unification: its multi-controlled `X` on
four controls has thousands of gates. -/
attribute [local irreducible] Reg.withEq


/-- The register `[0, 4)` of six qubits. -/
def oracleReg : Reg 6 4 := Reg.window (start := 0) (by norm_num)

/-- The oracle of the value `5` of `oracleReg`: `X` on qubit `5` (a `|−⟩` target) under
    `with oracleReg == 5`, with the ancilla `4`. -/
def groverOracle : Prog 6 :=
  XQPL.withEq oracleReg 5 4 (XQPL.ofGates [Gate.X 5]) (XQPL.isMeasFree_ofGates _)

theorem groverOracle_measFree : groverOracle.isMeasFree := XQPL.isMeasFree_ofGates _

theorem four_not_mem_oracleReg : (4 : Fin 6) ∉ Set.range oracleReg.q := by
  rintro ⟨i, hi⟩
  have h := congrArg Fin.val hi
  simp only [oracleReg, Reg.window] at h
  omega

/-- The gate `X 5` avoids the ancilla `4` and the qubits of `oracleReg`. -/
theorem avoids_oracleBody :
    ∀ g ∈ (XQPL.ofGates [Gate.X 5] : Prog 6).toGates (XQPL.isMeasFree_ofGates _),
      Avoids 4 g ∧ ∀ i, Avoids (oracleReg.q i) g := by
  intro g hg
  rw [XQPL.toGates_ofGates, List.mem_singleton] at hg
  subst hg
  refine ⟨by decide, fun i => ?_⟩
  simp only [Avoids, oracleReg, Reg.window, ne_eq, Fin.ext_iff]
  omega

/-- On ancilla `|0⟩`, `groverOracle` applies `X` on qubit `5` exactly where the register reads
    `5`. -/
theorem unitary_groverOracle :
    groverOracle.unitary groverOracle_measFree * embedGate1 6 4 proj0
      = (1 + oracleReg.proj 5 * (listMatrix [(Gate.X 5 : Gate 6)] - 1)) * embedGate1 6 4 proj0 := by
  have h := XQPL.unitary_withEq (r := oracleReg) (v := 5)
    (p := (XQPL.ofGates [Gate.X 5] : Prog 6)) (h := XQPL.isMeasFree_ofGates _)
    four_not_mem_oracleReg avoids_oracleBody
  rw [XQPL.unitary_ofGates] at h
  exact h

theorem noRz_groverOracle : ∀ g ∈ groverOracle.toGates groverOracle_measFree, NoRz g :=
  XQPL.noRz_withEq fun g hg => by
    rw [XQPL.toGates_ofGates, List.mem_singleton] at hg
    subst hg
    trivial

end GroverOracle

/-! ## A Grover oracle by `with r == v` with an AND ladder -/

section GroverOracleLadder

open CatCrypt.Quantum.AndLadder (cleanProj)

/-- The register `[0, 4)` of eight qubits. -/
def ladderReg : Reg 8 4 := Reg.window (start := 0) (by norm_num)

/-- The clean ancillae `4`, `5`, `6` of the AND ladder over `ladderReg`. -/
def ladderAncillae : List (Fin 8) := [4, 5, 6]

/-- The oracle of the value `5` of `ladderReg` on eight qubits: the register `[0, 4)`, the
    ladder ancillae `4`, `5`, `6` (the last holds the AND), and `X` on the target `7` (a `|−⟩`
    target) under `with ladderReg == 5`, written with `XQPL.withEqLadder`. -/
def groverOracleLadder : Prog 8 :=
  XQPL.withEqLadder ladderReg 5 ladderAncillae (XQPL.ofGates [Gate.X 7])
    (XQPL.isMeasFree_ofGates _)

theorem groverOracleLadder_measFree : groverOracleLadder.isMeasFree :=
  XQPL.isMeasFree_ofGates _

/- The gate list of `XQPL.withEqLadder` is not unfolded by unification. -/
attribute [local irreducible] XQPL.withEqLadder

/-- On clean ancillae `4`, `5`, `6`, `groverOracleLadder` applies `X` on qubit `7` exactly
    where the register reads `5`. -/
theorem unitary_groverOracleLadder :
    groverOracleLadder.unitary groverOracleLadder_measFree * cleanProj ladderAncillae
      = (1 + ladderReg.proj 5 * (listMatrix [(Gate.X 7 : Gate 8)] - 1))
        * cleanProj ladderAncillae := by
  have h := XQPL.unitary_withEqLadder (r := ladderReg) (v := 5) (as := ladderAncillae)
    (p := (XQPL.ofGates [Gate.X 7] : Prog 8)) (h := XQPL.isMeasFree_ofGates _) rfl
    (by decide) (by rw [XQPL.toGates_ofGates]; decide)
  rw [XQPL.unitary_ofGates] at h
  exact h

theorem noRz_groverOracleLadder :
    ∀ g ∈ groverOracleLadder.toGates groverOracleLadder_measFree, NoRz g :=
  XQPL.noRz_withEqLadder fun g hg => by
    rw [XQPL.toGates_ofGates, List.mem_singleton] at hg
    subst hg
    trivial

end GroverOracleLadder

/-! ## Phase estimation of `T` with `mcontrolled` -/

/-- `T^k` on qubit `2`, controlled on the counting qubit `c` through the ancilla `3`. -/
def qpeStep (c : Fin 4) (k : ℕ) : Prog 4 :=
  XQPL.mcontrolled [c] 3 (XQPL.ofGates (powGates [Gate.T 2] k)) (XQPL.isMeasFree_ofGates _)

/-- The inverse QFT on the counting register `[0, 2)`. -/
def qpeIqft : Prog 4 := .custom (.inl (.iqft 0 2)) (.ret ())

theorem qpeIqft_measFree : qpeIqft.isMeasFree := trivial

/-- 2-bit phase estimation of `T`: `H` on the counting qubits, `T` controlled on qubit `1`,
    `T²` controlled on qubit `0`, the inverse QFT. -/
def qpeT : Prog 4 :=
  XQPL.seq (XQPL.ofGates [Gate.H 0, Gate.H 1])
    (XQPL.seq (qpeStep 1 1) (XQPL.seq (qpeStep 0 2) qpeIqft))

theorem qpeStep_measFree (c : Fin 4) (k : ℕ) : (qpeStep c k).isMeasFree :=
  XQPL.isMeasFree_ofGates _

theorem qpeTail2_measFree : (XQPL.seq (qpeStep 0 2) qpeIqft).isMeasFree :=
  XQPL.isMeasFree_seq (qpeStep_measFree 0 2) qpeIqft_measFree

theorem qpeTail1_measFree :
    (XQPL.seq (qpeStep 1 1) (XQPL.seq (qpeStep 0 2) qpeIqft)).isMeasFree :=
  XQPL.isMeasFree_seq (qpeStep_measFree 1 1) qpeTail2_measFree

theorem qpeT_measFree : qpeT.isMeasFree :=
  XQPL.isMeasFree_seq (XQPL.isMeasFree_ofGates _) qpeTail1_measFree

/-- The only gate of `powGates [T 2] k` is `T` on qubit `2`. -/
theorem eq_of_mem_powGates_T {k : ℕ} {g : Gate 4} (hg : g ∈ powGates [Gate.T 2] k) :
    g = Gate.T 2 := by
  simp only [powGates, List.mem_flatten, List.mem_replicate] at hg
  obtain ⟨l, ⟨-, rfl⟩, hg⟩ := hg
  exact List.mem_singleton.mp hg

/-- On ancilla `|0⟩`, a step is `T^k` controlled on `c`. -/
theorem unitary_qpeStep {c : Fin 4} (hc : c ≠ 3) (hc2 : c ≠ 2) (k : ℕ) :
    (qpeStep c k).unitary (qpeStep_measFree c k) * embedGate1 4 3 proj0
      = ctrlMatrix c (listMatrix (powGates [(Gate.T 2 : Gate 4)] k)) * embedGate1 4 3 proj0 := by
  have hav : ∀ g ∈ powGates [Gate.T (2 : Fin 4)] k, Avoids 3 g ∧ ∀ c' ∈ [c], Avoids c' g := by
    intro g hg
    obtain rfl := eq_of_mem_powGates_T hg
    exact ⟨by decide, by simpa [Avoids] using hc2.symm⟩
  have h := XQPL.unitary_mcontrolled (cs := [c]) (a := 3)
    (p := (XQPL.ofGates (powGates [Gate.T 2] k) : Prog 4)) (h := XQPL.isMeasFree_ofGates _)
    (List.nodup_singleton c) (by simpa using hc.symm) (by rw [XQPL.toGates_ofGates]; exact hav)
  rw [XQPL.unitary_ofGates] at h
  exact h

/-- A controlled power of `T` commutes with the ancilla projector. -/
theorem commute_ctrl_pow {c : Fin 4} (hc : c ≠ 3) (hc2 : c ≠ 2) (k : ℕ) :
    Commute (ctrlMatrix c (listMatrix (powGates [(Gate.T 2 : Gate 4)] k)))
      (embedGate1 4 3 proj0) := by
  have hav : ∀ g ∈ powGates [Gate.T (2 : Fin 4)] k, Avoids c g := by
    intro g hg
    obtain rfl := eq_of_mem_powGates_T hg
    simpa [Avoids] using hc2.symm
  rw [← listMatrix_ctrlList hav]
  refine CommOn.commute (commOn_listMatrix fun g hg => ?_) proj0
  exact avoids_ctrlList hc (fun g hg => by
    obtain rfl := eq_of_mem_powGates_T hg
    decide) g hg

/-- Two steps that act on ancilla `|0⟩` as `B'` and `C'`, with `B'` and the first factor `A`
    commuting with the projector, compose to `C' B' A` on ancilla `|0⟩`. -/
theorem mul_clean {R : Type*} [Ring R] {P A B B' C C' D : R} (hA : Commute A P)
    (hB : B * P = B' * P) (hB' : Commute B' P) (hC : C * P = C' * P) :
    D * C * B * A * P = D * C' * B' * A * P := by
  calc D * C * B * A * P = D * C * (B * (A * P)) := by simp only [mul_assoc]
    _ = D * C * (B * P * A) := by rw [hA.eq]; simp only [mul_assoc]
    _ = D * C * (P * B' * A) := by rw [hB, hB'.eq]
    _ = D * (C * P) * (B' * A) := by simp only [mul_assoc]
    _ = D * C' * (P * B' * A) := by rw [hC]; simp only [mul_assoc]
    _ = D * C' * (B' * (A * P)) := by rw [← hB'.eq, mul_assoc B', ← hA.eq]
    _ = D * C' * B' * A * P := by simp only [mul_assoc]

/-- **Phase estimation of `T` on ancilla `|0⟩`**: the inverse QFT after `T²` controlled on
    qubit `0`, `T` controlled on qubit `1` and the Hadamards. -/
theorem unitary_qpeT :
    qpeT.unitary qpeT_measFree * embedGate1 4 3 proj0
      = qpeIqft.unitary qpeIqft_measFree
        * ctrlMatrix 0 (listMatrix (powGates [(Gate.T 2 : Gate 4)] 2))
        * ctrlMatrix 1 (listMatrix (powGates [(Gate.T 2 : Gate 4)] 1))
        * listMatrix [(Gate.H 0 : Gate 4), Gate.H 1]
        * embedGate1 4 3 proj0 := by
  rw [show qpeT.unitary qpeT_measFree = _ from
      XQPL.unitary_seq (XQPL.isMeasFree_ofGates _) qpeTail1_measFree,
    XQPL.unitary_seq (qpeStep_measFree 1 1) qpeTail2_measFree,
    XQPL.unitary_seq (qpeStep_measFree 0 2) qpeIqft_measFree, XQPL.unitary_ofGates]
  exact mul_clean (CommOn.commute (commOn_listMatrix (by decide)) proj0)
    (unitary_qpeStep (by decide) (by decide) 1) (commute_ctrl_pow (by decide) (by decide) 1)
    (unitary_qpeStep (by decide) (by decide) 2)

theorem noRz_qpeT : ∀ g ∈ qpeT.toGates qpeT_measFree, NoRz g :=
  XQPL.noRz_seq (hp := XQPL.isMeasFree_ofGates _) (hq := qpeTail1_measFree) (by decide)
    (XQPL.noRz_seq (hp := qpeStep_measFree 1 1) (hq := qpeTail2_measFree)
      (XQPL.noRz_mcontrolled (by decide))
      (XQPL.noRz_seq (hp := qpeStep_measFree 0 2) (hq := qpeIqft_measFree)
        (XQPL.noRz_mcontrolled (by decide)) (by decide)))

/-! ## Export -/

/-- The export of `controlledDraper` realises its unitary up to the exact phase. -/
theorem export_controlledDraper :
    (importQ 7 (exportQASM (controlledDraper.toGates (XQPL.isMeasFree_ofGates _)))).map
        qelibListMatrix
      = some (Complex.exp (Complex.I *
          (exportPhase (controlledDraper.toGates (XQPL.isMeasFree_ofGates _))).toReal)
        • controlledDraper.unitary (XQPL.isMeasFree_ofGates _)) :=
  XQPL.qelibListMatrix_export_xqpl controlledDraper _ noRz_controlledDraper

attribute [local irreducible] Reg.withEq in
/-- The export of `groverOracle` realises its unitary up to the exact phase. -/
theorem export_groverOracle :
    (importQ 6 (exportQASM (groverOracle.toGates groverOracle_measFree))).map qelibListMatrix
      = some (Complex.exp (Complex.I *
          (exportPhase (groverOracle.toGates groverOracle_measFree)).toReal)
        • groverOracle.unitary groverOracle_measFree) :=
  XQPL.qelibListMatrix_export_xqpl groverOracle _ noRz_groverOracle

attribute [local irreducible] XQPL.withEqLadder in
/-- The export of `groverOracleLadder` realises its unitary up to the exact phase. -/
theorem export_groverOracleLadder :
    (importQ 8 (exportQASM (groverOracleLadder.toGates groverOracleLadder_measFree))).map
        qelibListMatrix
      = some (Complex.exp (Complex.I *
          (exportPhase (groverOracleLadder.toGates groverOracleLadder_measFree)).toReal)
        • groverOracleLadder.unitary groverOracleLadder_measFree) :=
  XQPL.qelibListMatrix_export_xqpl groverOracleLadder _ noRz_groverOracleLadder

/-- The export of `qpeT` realises its unitary up to the exact phase. -/
theorem export_qpeT :
    (importQ 4 (exportQASM (qpeT.toGates qpeT_measFree))).map qelibListMatrix
      = some (Complex.exp (Complex.I * (exportPhase (qpeT.toGates qpeT_measFree)).toReal)
        • qpeT.unitary qpeT_measFree) :=
  XQPL.qelibListMatrix_export_xqpl qpeT _ noRz_qpeT

end CatCrypt.Quantum.Programs.QrispPrograms
