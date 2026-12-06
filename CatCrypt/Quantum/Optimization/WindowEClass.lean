/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Optimization.QuantumEClass
public import CatCrypt.Quantum.Optimization.UnitarySound
public import CatCrypt.Quantum.Optimization.QPass

/-!
# E-classes per window of a circuit

`QuantumEClass.circuitEClass` forms one e-class for the whole circuit, so a
pass either rewrites all of it or none of it. This module forms one e-class per
window. The flattened gate list is cut into contiguous runs of a bounded number
of gates; each run, as a circuit, is the representative of an
`EgraphGlobalMin.EClass` whose further members are the outputs of a list of
sound passes (`QPass`) on that run; `extractMin` picks the cost-minimal member
of each class, computing the cost on the window only; the chosen members are
sequenced back together with `Circuit.seq`.

Different windows can therefore take their member from different passes, which
no single whole-circuit candidate does.

## Main definitions

* `chunk` — a list cut into contiguous runs of `k + 1` elements.
* `assemble` — a list of circuits sequenced into one.
* `windows` — the windows of a circuit, as circuits.
* `DenotesAs` — the index of a window's class.
* `windowClass` — the e-class of one window over a list of passes.
* `windowOptimize` — the cost-minimal member of every window's class,
  reassembled.
* `windowQPass` — `windowOptimize` as a `QPass`.
* `CostAdditive` — a cost that is zero on `empty` and adds over `seq`.

## Main results

* `flatten_chunk` — the runs concatenate to the list they were cut from.
* `unitaryDenote_assemble_windows` — the reassembled windows denote the circuit.
* `windowOptimize_denote_eq` — the result denotes what went in.
* `windowOptimize_window_min` — every window's chosen member costs at most
  every member of that window's class.
* `windowOptimize_le_choice` — under an additive cost the result costs at most
  the circuit assembled from any choice of one member per window.
* `windowOptimize_le_windows`, `windowOptimize_le_pass` — under an additive
  cost the result costs at most the input's windows reassembled, and at most
  any one pass run on every window.
* `windowOptimize_gateCount_le` — under gate count, no more gates than the
  input.

The class of a window `w` is indexed by `DenotesAs w`, the proposition that a
circuit denotes what `w` denotes, rather than by `unitaryDenote` itself:
`EClass` takes its denotation as a runtime argument, and `unitaryDenote` does
not compile, while a proposition-valued index is erased.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Optimization.WindowEClass

open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity
open CatCrypt.Crypto.Optimizer.Rewrite.EgraphGlobalMin
open CatCrypt.Crypto.Optimizer.Rewrite.ProofCarryingExtraction
open CatCrypt.Quantum.Optimization.UnitarySound
  (unitaryDenote_ofList_append unitaryDenote_circuitToList)

/-! ## Cutting and reassembling -/

section Chunk

variable {α : Type*}

/-- The list cut into contiguous runs of `k + 1` elements; the last run may be
    shorter. -/
def chunk (k : ℕ) : List α → List (List α)
  | [] => []
  | a :: as => (a :: as).take (k + 1) :: chunk k ((a :: as).drop (k + 1))
termination_by l => l.length
decreasing_by simp

/-- **The runs concatenate to the list they were cut from.** -/
theorem flatten_chunk (k : ℕ) (l : List α) : (chunk k l).flatten = l := by
  fun_induction chunk k l with
  | case1 => rfl
  | case2 a as ih => rw [List.flatten_cons, ih, List.take_append_drop]

end Chunk

variable {n : ℕ}

/-- The circuits of the list in sequence. -/
def assemble : List (Circuit n) → Circuit n
  | [] => .empty
  | w :: ws => .seq w (assemble ws)

/-- The windows of `c` of at most `k + 1` gates each, as circuits. -/
def windows (k : ℕ) (c : Circuit n) : List (Circuit n) :=
  (chunk k (circuitToList c)).map Circuit.ofList

/-- Sequencing gate lists as circuits denotes the concatenated gate list. -/
theorem unitaryDenote_assemble_ofList :
    ∀ ls : List (List (Gate n)),
      unitaryDenote (assemble (ls.map Circuit.ofList)) =
        unitaryDenote (Circuit.ofList ls.flatten)
  | [] => rfl
  | l :: ls => by
    rw [List.map_cons, assemble, List.flatten_cons, unitaryDenote_ofList_append,
      unitaryDenote_seq, unitaryDenote_assemble_ofList ls]

/-- **The reassembled windows denote the circuit.** -/
theorem unitaryDenote_assemble_windows (k : ℕ) (c : Circuit n) :
    unitaryDenote (assemble (windows k c)) = unitaryDenote c := by
  rw [windows, unitaryDenote_assemble_ofList, flatten_chunk, unitaryDenote_circuitToList]

/-- Replacing every circuit of the list by one of the same denotation leaves
    the denotation of the sequence unchanged. -/
theorem unitaryDenote_assemble_map (g : Circuit n → Circuit n) :
    ∀ ws : List (Circuit n), (∀ w ∈ ws, unitaryDenote (g w) = unitaryDenote w) →
      unitaryDenote (assemble (ws.map g)) = unitaryDenote (assemble ws)
  | [], _ => rfl
  | w :: ws, h => by
    rw [List.map_cons, assemble, assemble, unitaryDenote_seq, unitaryDenote_seq,
      h w (List.mem_cons_self ..),
      unitaryDenote_assemble_map g ws (fun v hv => h v (List.mem_cons_of_mem _ hv))]

/-! ## The e-class of a window -/

/-- The denotation a window's class is indexed by: whether a circuit denotes
    what the window `w` denotes. It is a proposition, so the class's runtime
    code never evaluates `unitaryDenote`; its equalities are those of
    `unitaryDenote` relative to `w` (`denotesAs_eq_iff`). -/
def DenotesAs (w c : Circuit n) : Prop :=
  unitaryDenote c = unitaryDenote w

/-- A circuit is equal to the window `w` under `DenotesAs w` exactly when it
    denotes the same unitary channel as `w`. -/
theorem denotesAs_eq_iff (w a : Circuit n) :
    DenotesAs w a = DenotesAs w w ↔ unitaryDenote a = unitaryDenote w := by
  constructor
  · intro h
    exact cast h.symm rfl
  · intro h
    exact propext ⟨fun _ => rfl, fun _ => h⟩

/-- **The e-class of a window**: the window itself as representative, and the
    output of every pass on it as a member, certified by the pass's
    correctness theorem. -/
def windowClass (passes : List (QPass n)) (w : Circuit n) : EClass (DenotesAs w) :=
  EClass.ofEqList w (passes.map fun p =>
    ⟨p.transform w, (denotesAs_eq_iff w _).2 (p.correct w).symm⟩)

/-- Every member of a window's class denotes the window. -/
theorem windowClass_member_denote (passes : List (QPass n)) (w : Circuit n)
    (m : EClassMember (DenotesAs w) (windowClass passes w).repr) :
    unitaryDenote m.term = unitaryDenote w :=
  (denotesAs_eq_iff w _).1 ((windowClass passes w).member_denote_eq m)

/-- Every pass's output on the window is a member of its class. -/
theorem pass_mem_windowClass (passes : List (QPass n)) (w : Circuit n)
    (p : QPass n) (hp : p ∈ passes) :
    ∃ m ∈ (windowClass passes w).members', m.term = p.transform w := by
  refine ⟨⟨p.transform w,
    RewriteWitness.ofEq ((denotesAs_eq_iff w _).2 (p.correct w).symm)⟩, ?_, rfl⟩
  refine List.mem_cons_of_mem _ ?_
  simp only [windowClass, EClass.ofEqList, List.map_map]
  exact List.mem_map.2 ⟨p, hp, rfl⟩

/-- **The window optimizer.** Cut `c` into windows of at most `k + 1` gates,
    extract the cost-minimal member of each window's class, and sequence the
    chosen members. The cost is evaluated on window members only. -/
def windowOptimize (cost : Circuit n → ℕ) (passes : List (QPass n)) (k : ℕ)
    (c : Circuit n) : Circuit n :=
  assemble ((windows k c).map fun w => extractMin cost (windowClass passes w))

/-- **What is extracted denotes what went in**, whatever the cost. -/
theorem windowOptimize_denote_eq (cost : Circuit n → ℕ) (passes : List (QPass n))
    (k : ℕ) (c : Circuit n) :
    unitaryDenote (windowOptimize cost passes k c) = unitaryDenote c := by
  rw [windowOptimize, unitaryDenote_assemble_map _ _
      (fun w _ => (denotesAs_eq_iff w _).1
        (extractMin_denote_eq cost (windowClass passes w))),
    unitaryDenote_assemble_windows]

/-- The window optimizer preserves the unitary channel, in the form `QPass`
    consumes. -/
theorem windowOptimize_unitaryCorrect (cost : Circuit n → ℕ) (passes : List (QPass n))
    (k : ℕ) : UnitaryCorrectQ (windowOptimize cost passes k) :=
  fun c => (windowOptimize_denote_eq cost passes k c).symm

/-- The window optimizer as a `QPass`. -/
def windowQPass (cost : Circuit n → ℕ) (passes : List (QPass n)) (k : ℕ) : QPass n where
  transform := windowOptimize cost passes k
  correct := windowOptimize_unitaryCorrect cost passes k

/-! ## Minimality -/

/-- **Minimality per window.** For every window, the member chosen for it
    costs at most every member of that window's class. -/
theorem windowOptimize_window_min (cost : Circuit n → ℕ) (passes : List (QPass n))
    (k : ℕ) (c : Circuit n) :
    ∀ w ∈ windows k c, ∀ m ∈ (windowClass passes w).members',
      cost (extractMin cost (windowClass passes w)) ≤ cost m.term :=
  fun w _ m hm => extractMin_cost_min cost (windowClass passes w) m hm

/-- A cost that is zero on the empty circuit and adds over `seq`. -/
def CostAdditive (cost : Circuit n → ℕ) : Prop :=
  cost .empty = 0 ∧ ∀ a b : Circuit n, cost (.seq a b) = cost a + cost b

theorem gateCount_additive : CostAdditive (Circuit.gateCount (n := n)) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem tCount_additive : CostAdditive (TCountOpt.tCount (n := n)) :=
  ⟨rfl, fun _ _ => rfl⟩

/-- Under an additive cost, sequencing chosen circuits costs at most sequencing
    any pointwise more expensive circuits. -/
theorem cost_assemble_le {cost : Circuit n → ℕ} (hc : CostAdditive cost) :
    ∀ {as bs : List (Circuit n)}, List.Forall₂ (fun a b => cost a ≤ cost b) as bs →
      cost (assemble as) ≤ cost (assemble bs)
  | _, _, .nil => le_rfl
  | _, _, .cons h hs => by
    rw [assemble, assemble, hc.2, hc.2]
    exact Nat.add_le_add h (cost_assemble_le hc hs)

/-- **Minimality over every choice.** Under an additive cost, the result costs
    at most the circuit assembled from any choice of one class member per
    window. -/
theorem windowOptimize_le_choice {cost : Circuit n → ℕ} (hc : CostAdditive cost)
    (passes : List (QPass n)) (k : ℕ) (c : Circuit n) (ts : List (Circuit n))
    (hts : List.Forall₂ (fun w t => ∃ m ∈ (windowClass passes w).members', m.term = t)
      (windows k c) ts) :
    cost (windowOptimize cost passes k c) ≤ cost (assemble ts) := by
  refine cost_assemble_le hc ?_
  rw [List.forall₂_map_left_iff]
  refine hts.imp ?_
  rintro w t ⟨m, hm, rfl⟩
  exact extractMin_cost_min cost (windowClass passes w) m hm

/-- Under an additive cost, the result costs at most the input's windows
    reassembled: each window is the representative of its own class. -/
theorem windowOptimize_le_windows {cost : Circuit n → ℕ} (hc : CostAdditive cost)
    (passes : List (QPass n)) (k : ℕ) (c : Circuit n) :
    cost (windowOptimize cost passes k c) ≤ cost (assemble (windows k c)) := by
  refine windowOptimize_le_choice hc passes k c _ ?_
  rw [List.forall₂_same]
  exact fun w _ => ⟨(windowClass passes w).reprMember, List.mem_cons_self .., rfl⟩

/-- Under an additive cost, the result costs at most the circuit obtained by
    running one pass on every window. -/
theorem windowOptimize_le_pass {cost : Circuit n → ℕ} (hc : CostAdditive cost)
    (passes : List (QPass n)) (k : ℕ) (c : Circuit n) (p : QPass n) (hp : p ∈ passes) :
    cost (windowOptimize cost passes k c) ≤
      cost (assemble ((windows k c).map p.transform)) := by
  refine windowOptimize_le_choice hc passes k c _ ?_
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  exact fun w _ => pass_mem_windowClass passes w p hp

/-- The gate count of the reassembled windows is the input's. -/
theorem gateCount_assemble_windows (k : ℕ) (c : Circuit n) :
    (assemble (windows k c)).gateCount = c.gateCount := by
  have h : ∀ ls : List (List (Gate n)),
      (assemble (ls.map Circuit.ofList)).gateCount = ls.flatten.length := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      rw [List.map_cons, assemble, Circuit.gateCount, ih, gateCount_ofList,
        List.flatten_cons, List.length_append]
  rw [windows, h, flatten_chunk, circuitToList_length]

/-- **No more gates than the input** when the cost is the gate count. -/
theorem windowOptimize_gateCount_le (passes : List (QPass n)) (k : ℕ) (c : Circuit n) :
    (windowOptimize Circuit.gateCount passes k c).gateCount ≤ c.gateCount :=
  (windowOptimize_le_windows gateCount_additive passes k c).trans
    (gateCount_assemble_windows k c).le

end CatCrypt.Quantum.Optimization.WindowEClass
