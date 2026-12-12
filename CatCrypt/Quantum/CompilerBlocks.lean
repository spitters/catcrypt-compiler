/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Compiler
public import CatCrypt.Quantum.QrunchRaise
public import CatCrypt.Quantum.QrunchExport

/-!
# The circuit compiler with the statement-level Toffoli passes

`Compiler.compile` works on gate lists in which a Toffoli is the fifteen-gate list
`OpenQASMImport.ccxGates`, so two Toffolis on the same wires around gates that commute with them
are not cancelled. The block route translates a circuit without the real-angle `Rz` into
`qelib1.inc` statements (`QrunchExport.exportQ`), raises the Toffoli and controlled-phase
expansions to single statements (`QrunchRaise.raiseQ`), cancels them as blocks
(`QrunchBlock.blockCancelQ`) and lowers each statement back to gates (`OpenQASMImport.lowerQ`).
The matrix of the result is that of the circuit times a scalar of modulus one, so its unitary
channel is the circuit's. `compileB` compiles both the circuit and its block route and keeps the
cheaper result.

## Main definitions

* `CompilerBlocks.blockStmts`: the statements of the block route of a gate list
* `CompilerBlocks.blockRoute`: the block route of a circuit
* `CompilerBlocks.compileB`: the cheaper of the compiled circuit and the compiled block route

## Main results

* `CompilerBlocks.listMatrix_blockStmts`: the lowered statements realise the gate list up to a
  global phase
* `CompilerBlocks.unitaryDenote_blockRoute`: the block route preserves the unitary channel
* `CompilerBlocks.compileB_denote_eq`: `compileB` preserves the unitary channel
* `CompilerBlocks.compileB_le_compile`, `CompilerBlocks.compileB_le_self`: `compileB` costs no
  more than `Compiler.compile` and no more than the circuit
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.CompilerBlocks

open QCircuit (Circuit Gate circuitToList)
open GateUnitarity (unitaryDenote)
open OpenQASMImport (QGate lowerQ)
open Qelib (qelibListMatrix Distinct listPhase listMatrix_flatMap_lowerQ)
open QrunchBasis (NoRz)
open QrunchExport (exportQ exportPhase qelibListMatrix_exportQ distinct_of_emitted emitted_toQelib)
open QrunchRaise (raiseQ qelibListMatrix_raiseQ distinct_raiseQ)
open QrunchBlock (blockCancelQ qelibListMatrix_blockCancelQ distinct_blockCancelQ)
open QFT (listMatrix)

variable {n : ℕ}

/-- The statements of the block route of a gate list: the export, with the Toffoli and
controlled-phase expansions raised and the blocks cancelled. -/
def blockStmts (l : List (Gate n)) : List (QGate n) :=
  blockCancelQ (raiseQ (exportQ l))

/-- The block route of a circuit: for a circuit whose gates have no real-angle `Rz`, the
lowering of the statements `blockStmts`; the circuit itself otherwise. -/
def blockRoute (c : Circuit n) : Circuit n :=
  if (circuitToList c).all (fun g => decide (NoRz g)) then
    Circuit.ofList ((blockStmts (circuitToList c)).flatMap lowerQ)
  else c

/-- Two gate lists whose matrices differ by the scalar `exp (i · φ)` have the same unitary
channel. -/
theorem unitaryDenote_ofList_eq_of_exp_smul {K K' : List (Gate n)} (φ : ℝ)
    (h : listMatrix K' = Complex.exp (Complex.I * φ) • listMatrix K) :
    unitaryDenote (Circuit.ofList K') = unitaryDenote (Circuit.ofList K) := by
  rw [QFT.unitaryDenote_ofList, QFT.unitaryDenote_ofList]
  refine UnitaryChannel.unitaryChannel_eq_of_val_eq_smul φ ?_
  rw [mul_comm]
  exact h

/-- The statements of the block route have distinct operands. -/
theorem distinct_blockStmts (l : List (Gate n)) : ∀ g ∈ blockStmts l, Distinct g :=
  distinct_blockCancelQ _
    (distinct_raiseQ _ (fun g hg => distinct_of_emitted g (emitted_toQelib l g hg)))

/-- **The lowered statements realise the gate list** up to the global phase
`exp (i · (listPhase (blockStmts l) + exportPhase l))`. -/
theorem listMatrix_blockStmts (l : List (Gate n)) (hl : ∀ g ∈ l, NoRz g) :
    listMatrix ((blockStmts l).flatMap lowerQ)
      = Complex.exp (Complex.I * (listPhase (blockStmts l) + exportPhase l).toReal)
          • listMatrix l := by
  rw [listMatrix_flatMap_lowerQ _ (distinct_blockStmts l), blockStmts,
    qelibListMatrix_blockCancelQ, qelibListMatrix_raiseQ, qelibListMatrix_exportQ l hl,
    smul_smul, ← Complex.exp_add, PiLin.toReal_add]
  congr 3
  push_cast
  ring

/-- **The block route preserves the unitary channel.** -/
@[simp, grind =]
theorem unitaryDenote_blockRoute (c : Circuit n) :
    unitaryDenote (blockRoute c) = unitaryDenote c := by
  unfold blockRoute
  split
  next h =>
    have hl : ∀ g ∈ circuitToList c, NoRz g := by simpa using h
    rw [unitaryDenote_ofList_eq_of_exp_smul _ (listMatrix_blockStmts _ hl),
      Optimization.UnitarySound.unitaryDenote_circuitToList]
  next => rfl

/-- **The compiler with the block route.** The cheaper under `cost` of `Compiler.compile` on
the circuit and on its block route; the former on a tie. -/
def compileB (cost : Circuit n → ℕ) (c : Circuit n) : Circuit n :=
  let a := Compiler.compile cost c
  let b := Compiler.compile cost (blockRoute c)
  if cost b < cost a then b else a

/-- **`compileB` preserves the unitary channel.** -/
@[simp, grind =]
theorem compileB_denote_eq (cost : Circuit n → ℕ) (c : Circuit n) :
    unitaryDenote (compileB cost c) = unitaryDenote c := by
  simp only [compileB]
  split <;> simp [Compiler.compile_denote_eq]

/-- `compileB` costs no more than `Compiler.compile`. -/
theorem compileB_le_compile (cost : Circuit n → ℕ) (c : Circuit n) :
    cost (compileB cost c) ≤ cost (Compiler.compile cost c) := by
  simp only [compileB]
  split <;> omega

/-- `compileB` costs no more than the circuit. -/
theorem compileB_le_self (cost : Circuit n → ℕ) (c : Circuit n) :
    cost (compileB cost c) ≤ cost c :=
  (compileB_le_compile cost c).trans (Compiler.compile_le_self cost c)

end CatCrypt.Quantum.CompilerBlocks
