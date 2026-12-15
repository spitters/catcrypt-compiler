/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrunchBlock

/-!
# Collection of two-qubit blocks across commuting statements

The KAK pass (`Synthesis.KAKPass.collectBlocks`) collects maximal runs of gates on a qubit pair
from the lowered gate list, and a statement on one wire of the pair that does not belong to the
pair closes the run. `blockGatherQ` reorders the statement list first: for each `cx`, `cz`
or `cp` statement on a pair `(i, j)`, it moves the following statements whose atoms are all
on `i` or `j` forward to it, each across statements it commutes with by
`QrunchBlock.stmtComm`, at most `QrunchBlock.blockWindow` statements far. The output is a
permutation of the input with the same qelib1 matrix.

## Main definitions

* `onPairQ`, `pairOfQ` — the statements of a pair and the pair of a two-qubit statement.
* `pullQ` — the first statement of a predicate moved to the front across commuting statements.
* `growQ`, `gatherQ` — the block of a pair and the sweep.
* `blockGatherQ` — the pass.

## Main results

* `qelibListMatrix_blockGatherQ` — the pass keeps the qelib1 matrix.
* `perm_blockGatherQ` — its output is a permutation of its input, so it keeps the length
  (`length_blockGatherQ`), the `cx` count (`cxCount_blockGatherQ`), the T-cost
  (`tCost_blockGatherQ`), distinct operands (`distinct_blockGatherQ`) and the qubit pairs
  (`cxPairs_blockGatherQ_subset`).
* `norm_compileQGates_blockGatherQ_sub_le`, `routed_compileQGates_blockGatherQ` — the compile
  theorem and connectivity for a run behind the pass.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.OpenQASMImport (QGate)
open CatCrypt.Quantum.Qelib
open CatCrypt.Quantum.QrunchFuse (cxCount)
open CatCrypt.Quantum.QrunchRound
open CatCrypt.Quantum.QrunchConnect (cxPairs StagePairs Routed cxPairs_compileQGates_subset
  cxPairs_subset_of_routed)
open CatCrypt.Quantum.QrunchBlock (stmtAtoms stmtComm stmtComm_sound blockWindow)

namespace CatCrypt.Quantum.QrunchGather

variable {n : ℕ}

/-! ## The pass -/

/-- Whether every atom of a statement is on `i` or `j`; `false` for `swap`. -/
def onPairQ (i j : Fin n) (g : QGate n) : Bool :=
  match stmtAtoms g with
  | some S => S.all fun a => a.1 = i || a.1 = j
  | none => false

/-- The qubit pair of a `cx`, `cz` or `cp` statement. -/
def pairOfQ : QGate n → Option (Fin n × Fin n)
  | .cx a b | .cz a b | .cp a b _ => some (a, b)
  | _ => none

/-- The first statement of `l` among the first `k` that satisfies `p`, with the other
statements in order, when it commutes with every statement before it. -/
def pullQ (p : QGate n → Bool) : ℕ → List (QGate n) → Option (QGate n × List (QGate n))
  | 0, _ => none
  | _ + 1, [] => none
  | k + 1, y :: ys =>
    if p y then some (y, ys) else
    match pullQ p k ys with
    | some (z, zs) => if stmtComm y z then some (z, y :: zs) else none
    | none => none

/-- The block of the pair `(i, j)`: at most `k` statements on the pair pulled forward in turn,
each from the first `w` statements, and the statements that remain. -/
def growQ (i j : Fin n) (w : ℕ) : ℕ → List (QGate n) → List (QGate n) × List (QGate n)
  | 0, l => ([], l)
  | k + 1, l =>
    match pullQ (onPairQ i j) w l with
    | some (z, zs) => let r := growQ i j w k zs; (z :: r.1, r.2)
    | none => ([], l)

/-- The sweep: each `cx`, `cz` or `cp` statement is followed by the block of its pair. -/
def gatherQ (w : ℕ) : ℕ → List (QGate n) → List (QGate n)
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, x :: rest =>
    match pairOfQ x with
    | some (i, j) => let r := growQ i j w rest.length rest; x :: (r.1 ++ gatherQ w k r.2)
    | none => x :: gatherQ w k rest

/-- **The pass**: the sweep over the whole list with the window `blockWindow`. -/
def blockGatherQ (l : List (QGate n)) : List (QGate n) := gatherQ blockWindow l.length l

/-! ## Soundness -/

/-- A successful pull returns a permutation of its input with the same qelib1 matrix. -/
theorem pullQ_sound (p : QGate n → Bool) :
    ∀ (k : ℕ) {l zs : List (QGate n)} {z : QGate n}, pullQ p k l = some (z, zs) →
      qelibListMatrix (z :: zs) = qelibListMatrix l ∧ (z :: zs).Perm l
  | 0, _, _, _, h => by simp [pullQ] at h
  | _ + 1, [], _, _, h => by simp [pullQ] at h
  | k + 1, y :: ys, zs, z, h => by
    have hcons : ∀ (g : QGate n) (l : List (QGate n)),
        qelibListMatrix (g :: l) = qelibListMatrix l * qelibMatrix g := fun _ _ => rfl
    by_cases hp : p y = true
    · simp only [pullQ, hp, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, List.Perm.refl _⟩
    · simp only [pullQ, hp, Bool.false_eq_true, ite_false] at h
      split at h
      · next z' zs' hr =>
        split_ifs at h with hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ihM, ihP⟩ := pullQ_sound p k hr
        refine ⟨?_, (List.Perm.swap _ _ _).trans (ihP.cons y)⟩
        rw [hcons, hcons, hcons y ys, ← ihM, hcons, mul_assoc, mul_assoc,
          (stmtComm_sound hc).eq]
      · simp at h

/-- The block and the rest of `growQ`, concatenated, are a permutation of the input with the
same qelib1 matrix. -/
theorem growQ_sound (i j : Fin n) (w : ℕ) :
    ∀ (k : ℕ) (l : List (QGate n)),
      qelibListMatrix ((growQ i j w k l).1 ++ (growQ i j w k l).2) = qelibListMatrix l ∧
        ((growQ i j w k l).1 ++ (growQ i j w k l).2).Perm l
  | 0, l => by simp [growQ]
  | k + 1, l => by
    have hcons : ∀ (g : QGate n) (l : List (QGate n)),
        qelibListMatrix (g :: l) = qelibListMatrix l * qelibMatrix g := fun _ _ => rfl
    rcases hp : pullQ (onPairQ i j) w l with _ | ⟨z, zs⟩
    · simp [growQ, hp]
    · obtain ⟨hM, hP⟩ := pullQ_sound _ w hp
      obtain ⟨ihM, ihP⟩ := growQ_sound i j w k zs
      simp only [growQ, hp, List.cons_append]
      refine ⟨?_, (ihP.cons z).trans hP⟩
      rw [hcons, ihM, ← hcons, hM]

/-- The sweep returns a permutation of its input with the same qelib1 matrix. -/
theorem gatherQ_sound (w : ℕ) :
    ∀ (k : ℕ) (l : List (QGate n)),
      qelibListMatrix (gatherQ w k l) = qelibListMatrix l ∧ (gatherQ w k l).Perm l
  | 0, l => by simp [gatherQ]
  | _ + 1, [] => by simp [gatherQ]
  | k + 1, x :: rest => by
    have hcons : ∀ (g : QGate n) (l : List (QGate n)),
        qelibListMatrix (g :: l) = qelibListMatrix l * qelibMatrix g := fun _ _ => rfl
    rcases hx : pairOfQ x with _ | ⟨i, j⟩
    · obtain ⟨ihM, ihP⟩ := gatherQ_sound w k rest
      simp only [gatherQ, hx]
      exact ⟨by rw [hcons, hcons, ihM], ihP.cons x⟩
    · obtain ⟨gM, gP⟩ := growQ_sound i j w rest.length rest
      obtain ⟨ihM, ihP⟩ := gatherQ_sound w k (growQ i j w rest.length rest).2
      simp only [gatherQ, hx]
      refine ⟨?_, ((ihP.append_left _).trans gP).cons x⟩
      rw [hcons, hcons, QrunchBasis.qelibListMatrix_append, ihM,
        ← QrunchBasis.qelibListMatrix_append, gM]

/-- **The pass is exact**: its output has the qelib1 matrix of its input. -/
theorem qelibListMatrix_blockGatherQ (l : List (QGate n)) :
    qelibListMatrix (blockGatherQ l) = qelibListMatrix l :=
  (gatherQ_sound blockWindow l.length l).1

/-- **The output of the pass is a permutation of its input.** -/
theorem perm_blockGatherQ (l : List (QGate n)) : (blockGatherQ l).Perm l :=
  (gatherQ_sound blockWindow l.length l).2

/-- The pass keeps the statement count. -/
theorem length_blockGatherQ (l : List (QGate n)) : (blockGatherQ l).length = l.length :=
  (perm_blockGatherQ l).length_eq

/-- The pass keeps the `cx` count. -/
theorem cxCount_blockGatherQ (l : List (QGate n)) : cxCount (blockGatherQ l) = cxCount l :=
  (perm_blockGatherQ l).countP_eq _

/-- The pass keeps the T-cost. -/
theorem tCost_blockGatherQ (l : List (QGate n)) : tCost (blockGatherQ l) = tCost l :=
  ((perm_blockGatherQ l).map _).sum_eq

/-- The pass keeps the operands of every statement distinct. -/
theorem distinct_blockGatherQ (l : List (QGate n)) (hl : ∀ g ∈ l, Distinct g) :
    ∀ g ∈ blockGatherQ l, Distinct g :=
  fun g hg => hl g ((perm_blockGatherQ l).subset hg)

/-- **The pass adds no qubit pair.** -/
theorem cxPairs_blockGatherQ_subset (l : List (QGate n)) :
    cxPairs (blockGatherQ l) ⊆ cxPairs l := by
  intro x hx
  simp only [cxPairs, List.mem_flatMap] at hx ⊢
  obtain ⟨g, hg, hx⟩ := hx
  exact ⟨g, (perm_blockGatherQ l).subset hg, hx⟩

open scoped Matrix.Norms.L2Operator in
/-- **The compile theorem behind the pass.** For a run on the output of `blockGatherQ` whose
first round does not refuse, the qelib1 matrix of the input `qs` is within the snap bound plus
the sum of the bounds of the rounds of the output permutation after `e^{-iΦ}` times the qelib1
matrix of the output, `Φ` the sum of the exact phases of the rounds. -/
theorem norm_compileQGates_blockGatherQ_sub_le
    {stage : Circuit n → Optimization.ResynthLevel.Resynth n}
    (hS : StageBound stage) (k : ℕ) (elide snap : Bool) (qs : List (QGate n))
    (cost : Dialect.Objective)
    (h : (compileQGates stage k elide snap (blockGatherQ qs) cost).rounds ≠ []) :
    ‖qelibListMatrix qs -
        SwapElide.wireMatrix (compileQGates stage k elide snap (blockGatherQ qs) cost).perm *
        (Complex.exp (-(Complex.I *
            (sumPhase (compileQGates stage k elide snap (blockGatherQ qs) cost).rounds).toReal)) •
          qelibListMatrix (compileQGates stage k elide snap (blockGatherQ qs) cost).out)‖ ≤
      ((compileQGates stage k elide snap (blockGatherQ qs) cost).snapEps +
        sumEps (compileQGates stage k elide snap (blockGatherQ qs) cost).rounds : ℚ) := by
  have hc := norm_compileQGates_sub_le hS k elide snap (blockGatherQ qs) cost h
  rwa [qelibListMatrix_blockGatherQ] at hc

/-- **Route, then gather blocks and compile**: the run behind the pass, without swap elision
and at a stage that keeps connectivity, maps a statement list routed on a coupling map to one
routed on the map. -/
theorem routed_compileQGates_blockGatherQ {cg : Optimization.HardwareRouting.CouplingGraph n}
    {stage : Circuit n → Optimization.ResynthLevel.Resynth n} (hS : StagePairs stage) (k : ℕ)
    (snap : Bool)
    {qs : List (QGate n)} (hq : Routed cg qs) :
    Routed cg (compileQGates stage k false snap (blockGatherQ qs)).out :=
  cxPairs_subset_of_routed (List.Subset.trans (cxPairs_compileQGates_subset hS k snap _)
    (cxPairs_blockGatherQ_subset qs)) hq

/-! ## The pass fires

A `cx` on `(0, 1)` is moved forward across a `cx` on `(0, 2)`, with which it commutes, and
not across a `cx` on `(1, 2)`, whose control is the target of the first. -/

example : blockGatherQ [QGate.cx (0 : Fin 3) 1, .cx 0 2, .cx 0 1] =
    [.cx 0 1, .cx 0 1, .cx 0 2] := by
  decide +kernel

example : blockGatherQ [QGate.cx (0 : Fin 3) 1, .cx 1 2, .cx 0 1] =
    [.cx 0 1, .cx 1 2, .cx 0 1] := by
  decide +kernel

end CatCrypt.Quantum.QrunchGather
