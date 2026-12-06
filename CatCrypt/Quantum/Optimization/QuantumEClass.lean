/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.ZXGraphPass
public import CatCrypt.Quantum.Optimization.PhasePolyQ
public import CatCrypt.Crypto.Optimizer.Rewrite.EgraphGlobalMin

/-!
# The two circuit optimizers as one e-class, extracted under a chosen metric

`mergedPipeline` runs the gate-level optimizer and then the graph ZX pass. That
is composition: each stage is greedy in its own metric and the second only ever
sees the first's output.

`EgraphGlobalMin.EClass` is the alternative already in the development. A class
is a representative together with members carrying denotation-equality
certificates, and `extractMin` takes the cost function as an argument, with
`extractMin_denote_eq` and `extractMin_cost_min` proving the choice sound and
minimal. Gate count, T-count and depth are then three arguments rather than
three optimizers.

The passes need no new theorems to join: `fullOptimize_unitaryCorrect` and
`unitaryDenote_zxPass` are exactly the equalities `EClass.insertEq` asks for.

## Main definitions

* `circuitEClass` — the class of a circuit: itself, the gate-level optimizer's
  output, the ZX pass's, and the two composed. The extraction route
  `zxCompile` is not a member: `ZXExtractBound.zxCompile_eq_self_or_gateCount_le`
  says it returns either the circuit itself or one of at most `bound` gates,
  and the enumeration it searches is exponential in `bound`, so at a bound the
  search terminates at it cannot better a benchmark circuit.
* `optimizeFor` — the cost-minimal member under a given metric.
* `optimizeForGates`, `optimizeForT` — that metric fixed to gate count and to
  T-count.

## Main results

* `optimizeFor_denote_eq` — what is extracted denotes what went in.
* `optimizeFor_le_gateOpt`, `optimizeFor_le_zxPass`, `optimizeFor_le_self` —
  under its own metric the extraction is no worse than either optimizer alone,
  which is what composition cannot promise.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Optimization.QuantumEClass

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Crypto.Optimizer.Rewrite.EgraphGlobalMin
open CatCrypt.Crypto.Optimizer.Rewrite.ProofCarryingExtraction
open CatCrypt.Quantum.Optimization.FullOptimizer
open CatCrypt.Quantum.Optimization.UnitarySoundCapstone
open CatCrypt.Quantum.ZXGraph.Builder

variable {n : ℕ}

/-- The circuits the two optimizers reach from `c`, each with its
denotation-equality certificate. -/
noncomputable def circuitEClass (level : OptLevel) (fuel rounds : ℕ)
    (c : Circuit n) : EClass (unitaryDenote (n := n)) :=
  EClass.ofEqList c
    [ ⟨fullOptimize level c, (fullOptimize_unitaryCorrect level c).symm⟩,
      ⟨zxPass fuel rounds c, unitaryDenote_zxPass fuel rounds c⟩,
      ⟨zxPass fuel rounds (fullOptimize level c),
        (unitaryDenote_zxPass fuel rounds _).trans
          (fullOptimize_unitaryCorrect level c).symm⟩,
      ⟨fullOptimize level (zxPass fuel rounds c),
        (fullOptimize_unitaryCorrect level _).symm.trans
          (unitaryDenote_zxPass fuel rounds c)⟩ ]

/-- **The cost-minimal member of the class.** The metric is an argument. -/
noncomputable def optimizeFor (cost : Circuit n → ℕ) (level : OptLevel)
    (fuel rounds : ℕ) (c : Circuit n) : Circuit n :=
  extractMin cost (circuitEClass level fuel rounds c)

/-- **What is extracted denotes what went in**, whatever the metric. -/
theorem optimizeFor_denote_eq (cost : Circuit n → ℕ) (level : OptLevel)
    (fuel rounds : ℕ) (c : Circuit n) :
    unitaryDenote (optimizeFor cost level fuel rounds c) = unitaryDenote c :=
  extractMin_denote_eq cost (circuitEClass level fuel rounds c)

/-- The extraction preserves the unitary-channel semantics, in the form the
    `QPass` interface consumes. -/
theorem optimizeFor_unitaryCorrect (cost : Circuit n → ℕ) (level : OptLevel)
    (fuel rounds : ℕ) :
    UnitaryCorrectQ (optimizeFor cost level fuel rounds) :=
  fun c => (optimizeFor_denote_eq cost level fuel rounds c).symm

/-- The extraction as a `QPass`, so it composes with the rest of the pipeline. -/
noncomputable def eclassQPass (cost : Circuit n → ℕ) (level : OptLevel)
    (fuel rounds : ℕ) :
    CatCrypt.Quantum.QPass n where
  transform := optimizeFor cost level fuel rounds
  correct := optimizeFor_unitaryCorrect cost level fuel rounds

/-! ## The extraction is no worse than either optimizer alone -/

/-- **No worse than the gate-level optimizer** under the chosen metric. -/
theorem optimizeFor_le_gateOpt (cost : Circuit n → ℕ) (level : OptLevel)
    (fuel rounds : ℕ) (c : Circuit n) :
    cost (optimizeFor cost level fuel rounds c) ≤ cost (fullOptimize level c) :=
  extractMin_cost_min cost (circuitEClass level fuel rounds c)
    ⟨fullOptimize level c,
      RewriteWitness.ofEq
        (fullOptimize_unitaryCorrect level c).symm⟩
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- **No worse than the graph ZX pass** under the chosen metric. -/
theorem optimizeFor_le_zxPass (cost : Circuit n → ℕ) (level : OptLevel)
    (fuel rounds : ℕ) (c : Circuit n) :
    cost (optimizeFor cost level fuel rounds c) ≤ cost (zxPass fuel rounds c) :=
  extractMin_cost_min cost (circuitEClass level fuel rounds c)
    ⟨zxPass fuel rounds c,
      RewriteWitness.ofEq (unitaryDenote_zxPass fuel rounds c)⟩
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- **No worse than doing nothing.** -/
theorem optimizeFor_le_self (cost : Circuit n → ℕ) (level : OptLevel)
    (fuel rounds : ℕ) (c : Circuit n) :
    cost (optimizeFor cost level fuel rounds c) ≤ cost c :=
  extractMin_cost_min cost (circuitEClass level fuel rounds c)
    (circuitEClass level fuel rounds c).reprMember
    (List.mem_cons_self ..)

/-! ## The metric as an argument

Gate count and T-count are the same extraction with a different argument. -/

/-- Extraction under gate count. -/
noncomputable def optimizeForGates (level : OptLevel) (fuel rounds : ℕ)
    (c : Circuit n) : Circuit n :=
  optimizeFor Circuit.gateCount level fuel rounds c

/-- Extraction under T-count. -/
noncomputable def optimizeForT (level : OptLevel) (fuel rounds : ℕ)
    (c : Circuit n) : Circuit n :=
  optimizeFor TCountOpt.tCount level fuel rounds c

theorem optimizeForGates_le (level : OptLevel) (fuel rounds : ℕ) (c : Circuit n) :
    (optimizeForGates level fuel rounds c).gateCount ≤ (fullOptimize level c).gateCount ∧
    (optimizeForGates level fuel rounds c).gateCount ≤ (zxPass fuel rounds c).gateCount ∧
    (optimizeForGates level fuel rounds c).gateCount ≤ c.gateCount :=
  ⟨optimizeFor_le_gateOpt _ level fuel rounds c,
   optimizeFor_le_zxPass _ level fuel rounds c,
   optimizeFor_le_self _ level fuel rounds c⟩

theorem optimizeForT_le (level : OptLevel) (fuel rounds : ℕ) (c : Circuit n) :
    TCountOpt.tCount (optimizeForT level fuel rounds c)
        ≤ TCountOpt.tCount (fullOptimize level c) ∧
    TCountOpt.tCount (optimizeForT level fuel rounds c)
        ≤ TCountOpt.tCount (zxPass fuel rounds c) ∧
    TCountOpt.tCount (optimizeForT level fuel rounds c) ≤ TCountOpt.tCount c :=
  ⟨optimizeFor_le_gateOpt _ level fuel rounds c,
   optimizeFor_le_zxPass _ level fuel rounds c,
   optimizeFor_le_self _ level fuel rounds c⟩

/-! ## The extraction as a computed `argmin`

`circuitEClass` is a theorem-level object: `EClass` is indexed by the
denotation, and `unitaryDenote` does not compile. The extraction it performs is
an `argmin` over members that all denote the representative, so the running form
is that same `argmin` over a candidate list whose members carry the same
equalities, with the Level 1 and Level 2 runs of `fullOptimize` among them. -/

open CatCrypt.Quantum.Optimization.PhasePolyQ

/-- The best candidate under `cost`, starting from `a`. -/
def bestBy (cost : Circuit n → ℕ) : List (Circuit n) → Circuit n → Circuit n
  | [], a => a
  | t :: ts, a => bestBy cost ts (if cost t < cost a then t else a)

theorem bestBy_mem (cost : Circuit n → ℕ) :
    ∀ (l : List (Circuit n)) (a : Circuit n), bestBy cost l a ∈ a :: l := by
  intro l
  induction l with
  | nil => intro a; exact List.mem_cons_self ..
  | cons t ts ih =>
    intro a
    show bestBy cost ts (if cost t < cost a then t else a) ∈ a :: t :: ts
    by_cases hc : cost t < cost a
    · rw [ite_eq_left hc]
      have h := ih t
      rw [List.mem_cons] at h
      rcases h with h | h
      · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inl h)))
      · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr h)))
    · rw [ite_eq_right hc]
      have h := ih a
      rw [List.mem_cons] at h
      rcases h with h | h
      · exact List.mem_cons.2 (Or.inl h)
      · exact List.mem_cons.2 (Or.inr (List.mem_cons.2 (Or.inr h)))

theorem bestBy_le (cost : Circuit n → ℕ) :
    ∀ (l : List (Circuit n)) (a x : Circuit n), x ∈ a :: l →
      cost (bestBy cost l a) ≤ cost x := by
  intro l
  induction l with
  | nil =>
    intro a x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_refl _
    · simp at hx
  | cons t ts ih =>
    intro a x hx
    show cost (bestBy cost ts (if cost t < cost a then t else a)) ≤ cost x
    have hba : cost (if cost t < cost a then t else a) ≤ cost a := by
      by_cases hc : cost t < cost a
      · rw [ite_eq_left hc]; exact Nat.le_of_lt hc
      · rw [ite_eq_right hc]
    have hbt : cost (if cost t < cost a then t else a) ≤ cost t := by
      by_cases hc : cost t < cost a
      · rw [ite_eq_left hc]
      · rw [ite_eq_right hc]; exact Nat.le_of_not_lt hc
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (ih _ _ (List.mem_cons_self ..)) hba
    · rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_trans (ih _ _ (List.mem_cons_self ..)) hbt
      · exact ih _ x (List.mem_cons_of_mem _ hx)

/-- The circuits the running passes reach from `c`. -/
def candidatesC (fuel rounds : ℕ) (c : Circuit n) : List (Circuit n) :=
  [fullOptimize .Level1 c, fullOptimize .Level2 c, zxPass fuel rounds c,
   zxPass fuel rounds (fullOptimize .Level1 c), fullOptimize .Level1 (zxPass fuel rounds c)]

/-- **Every candidate denotes the circuit it came from.** -/
theorem candidatesC_denote (fuel rounds : ℕ) (c : Circuit n) :
    ∀ t ∈ c :: candidatesC fuel rounds c, unitaryDenote t = unitaryDenote c := by
  intro t ht
  fin_cases ht
  · rfl
  · exact (fullOptimize_unitaryCorrect .Level1 c).symm
  · exact (fullOptimize_unitaryCorrect .Level2 c).symm
  · exact unitaryDenote_zxPass fuel rounds c
  · exact (unitaryDenote_zxPass fuel rounds _).trans (fullOptimize_unitaryCorrect .Level1 c).symm
  · exact (fullOptimize_unitaryCorrect .Level1 _).symm.trans (unitaryDenote_zxPass fuel rounds c)

/-- **The cost-minimal candidate, computed.** -/
def optimizeForC (cost : Circuit n → ℕ) (fuel rounds : ℕ) (c : Circuit n) : Circuit n :=
  bestBy cost (candidatesC fuel rounds c) c

/-- **What is extracted denotes what went in**, whatever the metric. -/
theorem optimizeForC_denote_eq (cost : Circuit n → ℕ) (fuel rounds : ℕ) (c : Circuit n) :
    unitaryDenote (optimizeForC cost fuel rounds c) = unitaryDenote c :=
  candidatesC_denote fuel rounds c _ (bestBy_mem cost _ c)

theorem optimizeForC_unitaryCorrect (cost : Circuit n → ℕ) (fuel rounds : ℕ) :
    UnitaryCorrectQ (optimizeForC cost fuel rounds : Circuit n → Circuit n) :=
  fun c => (optimizeForC_denote_eq cost fuel rounds c).symm

/-- **No worse than the gate-level optimizer.** -/
theorem optimizeForC_le_gateOpt (cost : Circuit n → ℕ) (fuel rounds : ℕ) (c : Circuit n) :
    cost (optimizeForC cost fuel rounds c) ≤ cost (fullOptimize .Level1 c) :=
  bestBy_le cost _ c _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- **No worse than the ZX pass.** -/
theorem optimizeForC_le_zxPass (cost : Circuit n → ℕ) (fuel rounds : ℕ) (c : Circuit n) :
    cost (optimizeForC cost fuel rounds c) ≤ cost (zxPass fuel rounds c) :=
  bestBy_le cost _ c _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))

/-- **No worse than Level 2**, which on its own can be worse than Level 1. -/
theorem optimizeForC_le_gateOpt2 (cost : Circuit n → ℕ) (fuel rounds : ℕ) (c : Circuit n) :
    cost (optimizeForC cost fuel rounds c) ≤ cost (fullOptimize .Level2 c) :=
  bestBy_le cost _ c _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- **No worse than doing nothing.** -/
theorem optimizeForC_le_self (cost : Circuit n → ℕ) (fuel rounds : ℕ) (c : Circuit n) :
    cost (optimizeForC cost fuel rounds c) ≤ cost c :=
  bestBy_le cost _ c _ (List.mem_cons_self ..)

/-! ## The gate-level part on its own

`zxOptimizeStep` builds every circuit obtained by deleting one or two gates and
checks each through the graph, which is minutes at twenty gates. This is the
same extraction over the two gate-level candidates alone, so it runs at any
size the passes themselves do. -/

/-- The candidates the gate-level routes reach: Level 1, Level 2, Level 2
    cleaned up by Level 1, the phase-polynomial pass, and that cleaned up in
    turn. -/
def gateCandidates (c : Circuit n) : List (Circuit n) :=
  [fullOptimize .Level1 c, fullOptimize .Level2 c, fullOptimize .Level1 (fullOptimize .Level2 c),
   phasePolyQPass c, fullOptimize .Level1 (phasePolyQPass c),
   phasePolyQPass (fullOptimize .Level2 c),
   fullOptimize .Level1 (phasePolyQPass (fullOptimize .Level2 c)),
   phasePolyQFloatPass 4 c,
   fullOptimize .Level1 (phasePolyQFloatPass 4 c)]

theorem gateCandidates_denote (c : Circuit n) :
    ∀ t ∈ c :: gateCandidates c, unitaryDenote t = unitaryDenote c := by
  intro t ht
  fin_cases ht
  · rfl
  · exact (fullOptimize_unitaryCorrect .Level1 c).symm
  · exact (fullOptimize_unitaryCorrect .Level2 c).symm
  · exact (fullOptimize_unitaryCorrect .Level1 _).symm.trans
      (fullOptimize_unitaryCorrect .Level2 c).symm
  · exact (phasePolyQPass_unitaryCorrect c).symm
  · exact (fullOptimize_unitaryCorrect .Level1 _).symm.trans
      (phasePolyQPass_unitaryCorrect c).symm
  · exact (phasePolyQPass_unitaryCorrect _).symm.trans
      (fullOptimize_unitaryCorrect .Level2 c).symm
  · exact ((fullOptimize_unitaryCorrect .Level1 _).symm.trans
      (phasePolyQPass_unitaryCorrect _).symm).trans
      (fullOptimize_unitaryCorrect .Level2 c).symm
  · exact (phasePolyQFloatPass_unitaryCorrect 4 c).symm
  · exact (fullOptimize_unitaryCorrect .Level1 _).symm.trans
      (phasePolyQFloatPass_unitaryCorrect 4 c).symm

/-- The cost-minimal of the circuit and the gate-level routes. -/
def optimizeGateOnly (cost : Circuit n → ℕ) (c : Circuit n) : Circuit n :=
  bestBy cost (gateCandidates c) c

theorem optimizeGateOnly_denote_eq (cost : Circuit n → ℕ) (c : Circuit n) :
    unitaryDenote (optimizeGateOnly cost c) = unitaryDenote c :=
  gateCandidates_denote c _ (bestBy_mem cost _ c)

theorem optimizeGateOnly_le_level1 (cost : Circuit n → ℕ) (c : Circuit n) :
    cost (optimizeGateOnly cost c) ≤ cost (fullOptimize .Level1 c) :=
  bestBy_le cost _ c _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem optimizeGateOnly_le_level2 (cost : Circuit n → ℕ) (c : Circuit n) :
    cost (optimizeGateOnly cost c) ≤ cost (fullOptimize .Level2 c) :=
  bestBy_le cost _ c _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-- **No worse than the phase-polynomial pass**, which is the one that moves
    the T-count. -/
theorem optimizeGateOnly_le_phasePoly (cost : Circuit n → ℕ) (c : Circuit n) :
    cost (optimizeGateOnly cost c) ≤ cost (phasePolyQPass c) :=
  bestBy_le cost _ c _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

theorem optimizeGateOnly_le_self (cost : Circuit n → ℕ) (c : Circuit n) :
    cost (optimizeGateOnly cost c) ≤ cost c :=
  bestBy_le cost _ c _ (List.mem_cons_self ..)

end CatCrypt.Quantum.Optimization.QuantumEClass
