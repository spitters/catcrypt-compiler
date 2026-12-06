/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXFlow

/-!
# The flow a builder carries

`CausalFlow` is indexed by a graph, so a step that changes the vertex count
changes the index type and no flow can be transported across it. `BuilderFlow`
states the same conditions at natural-number indices, which is the idiom the
adjacency itself uses, so a flow survives an `append`.

The extra field is what makes transport possible: the successor of a wire's
frontier is that wire's output. `outClean` says the output has no other
neighbour, so this is the only choice consistent with the flow conditions, and
maintaining it is what lets the next `append` know where to splice.

## Main definitions

* `BuilderFlow` — a causal flow at ℕ indices, with the frontier condition.

## Main results

* `seedBuilderFlow` — the seed carries one.
* `of_appendAdj` — what an edge of an append can be, as an elimination.
* `appendFlow` — an append carries the flow forward, splicing the fresh vertex
  between the old frontier and that wire's output.
* `crossFlow` — the two-wire block carries the flow forward. The numbering gives
  both fresh heads the same value, which is what the cross edge needs.
* `hasBuilderFlow_circuitBuilder` — every circuit carries a flow through the
  fold.
* `BuilderFlow.toCausalFlow`, `causalFlow_circuitToGraph` — back at graph
  indices, which is what an extraction procedure consumes.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph.Builder

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.QCircuit

variable {n : ℕ}

/-- Whether a ℕ index is on the output boundary. -/
def isOutNat (n v : ℕ) : Prop := n ≤ v ∧ v < 2 * n

/-- A causal flow on a builder, at ℕ indices, with the frontier condition that
    makes it transportable. -/
structure BuilderFlow (B : Builder n) where
  /-- The successor of each vertex. -/
  succ : ℕ → ℕ
  /-- The order, as a numbering. -/
  ord : ℕ → ℕ
  /-- A non-output is adjacent to its successor. -/
  succ_adj : ∀ v, v < 2 * n + B.numI → ¬ isOutNat n v → B.adj v (succ v) = true
  /-- A non-output precedes its successor. -/
  ord_lt_succ : ∀ v, v < 2 * n + B.numI → ¬ isOutNat n v → ord v < ord (succ v)
  /-- A non-output precedes everything else its successor touches. -/
  ord_lt_of_adj : ∀ v w, v < 2 * n + B.numI → ¬ isOutNat n v → w ≠ v →
    B.adj (succ v) w = true → ord v < ord w
  /-- A wire's frontier hands off to that wire's output. -/
  succ_frontier : ∀ q : Fin n, succ (B.frontier q) = outVtx q
  /-- Every non-output precedes every output. Without this the two-wire block
      cannot place its fresh vertices: each must precede *both* outputs, and
      nothing else relates a wire's frontier to the other wire's output. -/
  ord_out : ∀ v w, ¬ isOutNat n v → isOutNat n w → ord v < ord w

/-! ## The seed -/

@[simp] lemma seed_frontier (n : ℕ) (q : Fin n) :
    (seed n).frontier q = 2 * n + q.val := rfl

/-- The seed's flow: an input's successor is its seed vertex, a seed vertex's is
    its output. -/
noncomputable def seedBuilderFlow (n : ℕ) : BuilderFlow (seed n) where
  succ := fun v =>
    if v < n then 2 * n + (n - 1 - v)
    else if 2 * n ≤ v then n + (n - 1 - (v - 2 * n))
    else v
  ord := fun v => if v < n then 0 else if 2 * n ≤ v then 1 else 2
  succ_adj := by
    intro v hv hout
    rw [isOutNat] at hout
    simp only [seed_numI] at hv
    show seedAdj n v _ = true
    rw [seedAdj, decide_eq_true_eq]
    by_cases h : v < n
    · refine ⟨⟨n - 1 - v, by omega⟩, Or.inl ⟨?_, ?_⟩⟩
      · show v = n - 1 - (n - 1 - v)
        omega
      · show (if v < n then 2 * n + (n - 1 - v) else _) = 2 * n + (n - 1 - v)
        rw [ite_eq_left h]
    · have h2 : 2 * n ≤ v := by omega
      refine ⟨⟨v - 2 * n, by omega⟩, Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))⟩
      · show v = 2 * n + (v - 2 * n)
        omega
      · show (if v < n then _ else if 2 * n ≤ v then n + (n - 1 - (v - 2 * n)) else v)
          = n + (n - 1 - (v - 2 * n))
        rw [ite_eq_right h, ite_eq_left h2]
  ord_lt_succ := by
    intro v hv hout
    rw [isOutNat] at hout
    simp only [seed_numI] at hv
    by_cases h : v < n
    · show (if v < n then 0 else _) < _
      rw [ite_eq_left h]
      show 0 < if (if v < n then 2 * n + (n - 1 - v) else _) < n then 0 else _
      rw [ite_eq_left h]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    · have h2 : 2 * n ≤ v := by omega
      show (if v < n then 0 else if 2 * n ≤ v then 1 else 2) < _
      rw [ite_eq_right h, ite_eq_left h2]
      show 1 < if (if v < n then _ else if 2 * n ≤ v then n + (n - 1 - (v - 2 * n)) else v)
        < n then 0 else _
      rw [ite_eq_right h, ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  ord_lt_of_adj := by
    intro v w hv hout hwv hadj
    rw [isOutNat] at hout
    simp only [seed_numI] at hv
    have hadj' : seedAdj n _ w = true := hadj
    rw [seedAdj, decide_eq_true_eq] at hadj'
    obtain ⟨r, hr⟩ := hadj'
    have hr4 := r.isLt
    unfold inVtx outVtx at hr
    by_cases h : v < n
    · have hs : (if v < n then 2 * n + (n - 1 - v)
          else if 2 * n ≤ v then n + (n - 1 - (v - 2 * n)) else v)
          = 2 * n + (n - 1 - v) := by rw [ite_eq_left h]
      rw [hs] at hr
      show (if v < n then 0 else _) < _
      rw [ite_eq_left h]
      rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (split_ifs <;> omega)
    · have h2 : 2 * n ≤ v := by omega
      have hs : (if v < n then 2 * n + (n - 1 - v)
          else if 2 * n ≤ v then n + (n - 1 - (v - 2 * n)) else v)
          = n + (n - 1 - (v - 2 * n)) := by rw [ite_eq_right h, ite_eq_left h2]
      rw [hs] at hr
      show (if v < n then 0 else if 2 * n ≤ v then 1 else 2) < _
      rw [ite_eq_right h, ite_eq_left h2]
      rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (split_ifs <;> omega)
  succ_frontier := by
    intro q
    have hq := q.isLt
    show (if 2 * n + q.val < n then _
      else if 2 * n ≤ 2 * n + q.val then n + (n - 1 - (2 * n + q.val - 2 * n)) else _)
      = outVtx q
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    show n + (n - 1 - (2 * n + q.val - 2 * n)) = n + (n - 1 - q.val)
    omega
  ord_out := by
    intro v w hv hw
    rw [isOutNat] at hv hw
    show (if v < n then 0 else if 2 * n ≤ v then 1 else 2)
      < if w < n then 0 else if 2 * n ≤ w then 1 else 2
    rw [ite_eq_right (by omega : ¬ w < n), ite_eq_right (by omega : ¬ 2 * n ≤ w)]
    split_ifs <;> omega

/-! ## An append carries the flow forward -/

/-- What an edge of an append can be: one of the three the append touches, or an
    edge of the original. Stated as an elimination so the transport never has to
    `split_ifs` inside a hypothesis. -/
lemma of_appendAdj (B : Builder n) (q : Fin n) (a b : ℕ)
    (h : appendAdj B q a b = true) :
    (a = B.frontier q ∧ b = 2 * n + B.numI) ∨ (a = 2 * n + B.numI ∧ b = B.frontier q) ∨
      (a = 2 * n + B.numI ∧ b = outVtx q) ∨ (a = outVtx q ∧ b = 2 * n + B.numI) ∨
      (B.adj a b = true ∧ ¬ (a = outVtx q ∧ b = B.frontier q) ∧
        ¬ (a = B.frontier q ∧ b = outVtx q)) := by
  unfold appendAdj at h
  split_ifs at h with h1 h2
  · rw [Bool.or_eq_true, pairEq_iff, pairEq_iff] at h2
    tauto
  · rw [pairEq_iff] at h1
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, fun hc => h1 (Or.inl hc),
      fun hc => h1 (Or.inr hc)⟩)))

/-- **An append carries the flow forward.** The fresh vertex is spliced between
    the old frontier and that wire's output, and the numbering is doubled to make
    room for it. -/
noncomputable def appendFlow (B : Builder n) (q : Fin n) (α : ℝ) (F : BuilderFlow B) :
    BuilderFlow (B.append q α) where
  succ := fun v =>
    if v = B.frontier q then 2 * n + B.numI
    else if v = 2 * n + B.numI then outVtx q
    else F.succ v
  ord := fun v =>
    if v = 2 * n + B.numI then 2 * F.ord (B.frontier q) + 1 else 2 * F.ord v
  succ_adj := by
    intro v hv hout
    rw [isOutNat] at hout
    have hf1 := (B.frontier_interior q).1
    have hf2 := (B.frontier_interior q).2
    have ho1 := n_le_outVtx q
    have ho2 := outVtx_lt q
    simp only [append_numI] at hv
    show appendAdj B q v _ = true
    by_cases h1 : v = B.frontier q
    · rw [ite_eq_left h1]
      unfold appendAdj
      rw [ite_eq_right (by rw [pairEq_iff]; omega),
        ite_eq_left (by rw [Bool.or_eq_true, pairEq_iff]; exact Or.inl (Or.inl ⟨h1, rfl⟩))]
    · rw [ite_eq_right h1]
      by_cases h2 : v = 2 * n + B.numI
      · rw [ite_eq_left h2]
        unfold appendAdj
        rw [ite_eq_right (by rw [pairEq_iff]; omega),
          ite_eq_left (by
            rw [Bool.or_eq_true, pairEq_iff, pairEq_iff]
            exact Or.inr (Or.inl ⟨h2, rfl⟩))]
      · rw [ite_eq_right h2]
        have hvb : v < 2 * n + B.numI := by omega
        have hadj := F.succ_adj v hvb (by rw [isOutNat]; omega)
        unfold appendAdj
        rw [ite_eq_right (by
          rw [pairEq_iff]
          rintro (⟨ha, -⟩ | ⟨ha, -⟩)
          · omega
          · exact h1 ha)]
        split_ifs
        · rfl
        · exact hadj
  ord_lt_succ := by
    intro v hv hout
    rw [isOutNat] at hout
    have hf1 := (B.frontier_interior q).1
    have hf2 := (B.frontier_interior q).2
    have ho2 := outVtx_lt q
    have hfo : F.succ (B.frontier q) = outVtx q := F.succ_frontier q
    have hfl : F.ord (B.frontier q) < F.ord (outVtx q) := by
      rw [← hfo]
      exact F.ord_lt_succ _ hf2 (by rw [isOutNat]; omega)
    simp only [append_numI] at hv
    by_cases h1 : v = B.frontier q
    · rw [ite_eq_left h1, ite_eq_right (by omega : ¬ v = 2 * n + B.numI), ite_eq_left rfl, h1]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : v = 2 * n + B.numI
      · rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right (by omega : ¬ outVtx q = 2 * n + B.numI)]
        omega
      · rw [ite_eq_right h2, ite_eq_right h2]
        have hvb : v < 2 * n + B.numI := by omega
        have hnb := F.succ_adj v hvb (by rw [isOutNat]; omega)
        have hsb := (B.adj_bounded _ _ hnb).2
        rw [ite_eq_right (by omega : ¬ F.succ v = 2 * n + B.numI)]
        have := F.ord_lt_succ v hvb (by rw [isOutNat]; omega)
        omega
  ord_lt_of_adj := by
    intro v w hv hout hwv hadj
    rw [isOutNat] at hout
    have hf1 := (B.frontier_interior q).1
    have hf2 := (B.frontier_interior q).2
    have ho1 := n_le_outVtx q
    have ho2 := outVtx_lt q
    have hfo : F.succ (B.frontier q) = outVtx q := F.succ_frontier q
    have hfl : F.ord (B.frontier q) < F.ord (outVtx q) := by
      rw [← hfo]
      exact F.ord_lt_succ _ hf2 (by rw [isOutNat]; omega)
    have hofr : B.adj (outVtx q) (B.frontier q) = true := (B.outClean q _).2 rfl
    simp only [append_numI] at hv
    have hadj' : appendAdj B q _ w = true := hadj
    by_cases h1 : v = B.frontier q
    · rw [ite_eq_left h1] at hadj'
      rw [ite_eq_right (by omega : ¬ v = 2 * n + B.numI), h1]
      rcases of_appendAdj B q _ _ hadj' with ⟨ha, -⟩ | ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨ha, -⟩ | ⟨hb, -, -⟩
      · omega
      · exact absurd (hb.trans h1.symm) hwv
      · rw [hb, ite_eq_right (by omega : ¬ outVtx q = 2 * n + B.numI)]
        omega
      · omega
      · exact absurd (B.adj_bounded _ _ hb).1 (by omega)
    · rw [ite_eq_right h1] at hadj'
      by_cases h2 : v = 2 * n + B.numI
      · rw [ite_eq_left h2] at hadj'
        rcases of_appendAdj B q _ _ hadj' with ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨-, hb⟩ | ⟨hb, hne, -⟩
        · omega
        · omega
        · omega
        · exact absurd (hb.trans h2.symm) hwv
        · exact absurd ((B.outClean q w).1 hb) (fun hh => hne ⟨rfl, hh⟩)
      · rw [ite_eq_right h2] at hadj'
        have hvb : v < 2 * n + B.numI := by omega
        have hnout : ¬ isOutNat n v := by rw [isOutNat]; omega
        have hnb := F.succ_adj v hvb hnout
        have hsb := (B.adj_bounded _ _ hnb).2
        have hfv : F.ord v < F.ord (F.succ v) := F.ord_lt_succ v hvb hnout
        rw [ite_eq_right h2]
        rcases of_appendAdj B q _ _ hadj' with ⟨ha, hb⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, hb⟩ | ⟨hb, -, -⟩
        · rw [ha] at hfv
          rw [hb, ite_eq_left rfl]
          omega
        · omega
        · omega
        · rw [hb, ite_eq_left rfl]
          have hlt : F.ord v < F.ord (B.frontier q) :=
            F.ord_lt_of_adj v (B.frontier q) hvb hnout (fun hh => h1 hh.symm)
              (by rw [ha]; exact hofr)
          omega
        · have hwb := (B.adj_bounded _ _ hb).2
          rw [ite_eq_right (by omega : ¬ w = 2 * n + B.numI)]
          have := F.ord_lt_of_adj v w hvb hnout hwv hb
          omega
  succ_frontier := by
    intro r
    by_cases hr : r = q
    · subst hr
      rw [append_frontier_self, ite_eq_right (by have := (B.frontier_interior r).2; omega),
        ite_eq_left rfl]
    · rw [append_frontier_of_ne _ _ _ hr]
      have h1 : B.frontier r ≠ B.frontier q := fun hh => hr (B.frontier_inj hh)
      have h2 : B.frontier r ≠ 2 * n + B.numI := by
        have := (B.frontier_interior r).2
        omega
      rw [ite_eq_right h1, ite_eq_right h2]
      exact F.succ_frontier r
  ord_out := by
    intro v w hv hw
    have hf1 := (B.frontier_interior q).1
    have hf2 := (B.frontier_interior q).2
    have hwn : ¬ w = 2 * n + B.numI := by
      rw [isOutNat] at hw
      omega
    rw [ite_eq_right hwn]
    by_cases h : v = 2 * n + B.numI
    · rw [ite_eq_left h]
      have := F.ord_out (B.frontier q) w (by rw [isOutNat]; omega) hw
      omega
    · rw [ite_eq_right h]
      have := F.ord_out v w hv hw
      omega

/-! ## Carrying the flow along the fold -/

/-- That a builder carries some flow. The fold does not need a particular one. -/
def HasBuilderFlow (B : Builder n) : Prop := Nonempty (BuilderFlow B)

theorem hasBuilderFlow_seed (n : ℕ) : HasBuilderFlow (seed n) :=
  ⟨seedBuilderFlow n⟩

theorem hasBuilderFlow_append (B : Builder n) (q : Fin n) (α : ℝ)
    (h : HasBuilderFlow B) : HasBuilderFlow (B.append q α) :=
  h.elim fun F => ⟨appendFlow B q α F⟩

/-- The one-wire gate blocks are appends, so each carries the flow forward. -/
theorem hasBuilderFlow_gateBlock_unary (B : Builder n) (h : HasBuilderFlow B) :
    (∀ q : Fin n, HasBuilderFlow (gateBlock (Gate.H q) B)) ∧
      (∀ (q : Fin n) (θ : ℝ), HasBuilderFlow (gateBlock (Gate.Rz q θ) B)) ∧
      (∀ q : Fin n, HasBuilderFlow (gateBlock (Gate.Z q) B)) ∧
      (∀ q : Fin n, HasBuilderFlow (gateBlock (Gate.S q) B)) ∧
      (∀ q : Fin n, HasBuilderFlow (gateBlock (Gate.T q) B)) ∧
      (∀ q : Fin n, HasBuilderFlow (gateBlock (Gate.Tdg q) B)) ∧
      (∀ q : Fin n, HasBuilderFlow (gateBlock (Gate.X q) B)) ∧
      (∀ q : Fin n, HasBuilderFlow (gateBlock (Gate.Y q) B)) := by
  refine ⟨fun q => hasBuilderFlow_append _ q 0 h, fun q θ => ?_, fun q => ?_, fun q => ?_,
    fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩ <;>
    exact hasBuilderFlow_append _ q _ (hasBuilderFlow_append _ q _ h)

/-! ## The two-wire block -/

/-- The successor two composed appends give, written out. -/
lemma crossSucc_eq (B : Builder n) (c t : Fin n) (hct : c ≠ t) (F : BuilderFlow B) (v : ℕ) :
    (appendFlow (B.append c 0) t 0 (appendFlow B c 0 F)).succ v =
      if v = B.frontier t then 2 * n + B.numI + 1
      else if v = 2 * n + B.numI + 1 then outVtx t
      else if v = B.frontier c then 2 * n + B.numI
      else if v = 2 * n + B.numI then outVtx c
      else F.succ v := by
  show (if v = (B.append c 0).frontier t then 2 * n + (B.append c 0).numI
      else if v = 2 * n + (B.append c 0).numI then outVtx t
      else if v = B.frontier c then 2 * n + B.numI
      else if v = 2 * n + B.numI then outVtx c else F.succ v) = _
  rw [append_frontier_of_ne _ _ _ (Ne.symm hct), append_numI,
    show 2 * n + (B.numI + 1) = 2 * n + B.numI + 1 from by omega]

/-- The cross builder's adjacency contains the two composed appends'. -/
lemma cross_adj_of_append (B : Builder n) (c t : Fin n) (hct : c ≠ t) (a b : ℕ)
    (h : ((B.append c 0).append t 0).adj a b = true) :
    (B.appendCross c t hct).adj a b = true := by
  show addEdgeAdj _ _ _ a b = true
  rw [addEdgeAdj, Bool.or_eq_true]
  exact Or.inr h

/-- What an edge of the cross builder can be. -/
lemma of_crossAdj (B : Builder n) (c t : Fin n) (hct : c ≠ t) (a b : ℕ)
    (h : (B.appendCross c t hct).adj a b = true) :
    (a = 2 * n + B.numI ∧ b = 2 * n + B.numI + 1) ∨
      (a = 2 * n + B.numI + 1 ∧ b = 2 * n + B.numI) ∨
      (a = B.frontier t ∧ b = 2 * n + B.numI + 1) ∨
      (a = 2 * n + B.numI + 1 ∧ b = B.frontier t) ∨
      (a = 2 * n + B.numI + 1 ∧ b = outVtx t) ∨ (a = outVtx t ∧ b = 2 * n + B.numI + 1) ∨
      (a = B.frontier c ∧ b = 2 * n + B.numI) ∨ (a = 2 * n + B.numI ∧ b = B.frontier c) ∨
      (a = 2 * n + B.numI ∧ b = outVtx c) ∨ (a = outVtx c ∧ b = 2 * n + B.numI) ∨
      (B.adj a b = true ∧ ¬ (a = outVtx c ∧ b = B.frontier c) ∧
        ¬ (a = outVtx t ∧ b = B.frontier t)) := by
  have hb : (B.appendCross c t hct).adj a b = addEdgeAdj _ _ _ a b := rfl
  rw [hb, addEdgeAdj, Bool.or_eq_true, pairEq_iff] at h
  have hnum : 2 * n + (B.numI + 1) = 2 * n + B.numI + 1 := by omega
  rcases h with (⟨ha, hb'⟩ | ⟨ha, hb'⟩) | h2
  · left; exact ⟨ha, hb'⟩
  · right; left; exact ⟨ha, hb'⟩
  · have h2' : appendAdj (B.append c 0) t a b = true := h2
    rcases of_appendAdj (B.append c 0) t a b h2' with
      ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨h3, hx1, hx2⟩
    · rw [append_frontier_of_ne _ _ _ (Ne.symm hct)] at ha
      rw [append_numI, hnum] at hb'
      right; right; left; exact ⟨ha, hb'⟩
    · rw [append_frontier_of_ne _ _ _ (Ne.symm hct)] at hb'
      rw [append_numI, hnum] at ha
      right; right; right; left; exact ⟨ha, hb'⟩
    · rw [append_numI, hnum] at ha
      right; right; right; right; left; exact ⟨ha, hb'⟩
    · rw [append_numI, hnum] at hb'
      right; right; right; right; right; left; exact ⟨ha, hb'⟩
    · rw [append_frontier_of_ne _ _ _ (Ne.symm hct)] at hx1
      have h3' : appendAdj B c a b = true := h3
      rcases of_appendAdj B c a b h3' with
        ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨h4, hy1, hy2⟩
      · right; right; right; right; right; right; left; exact ⟨ha, hb'⟩
      · right; right; right; right; right; right; right; left; exact ⟨ha, hb'⟩
      · right; right; right; right; right; right; right; right; left; exact ⟨ha, hb'⟩
      · right; right; right; right; right; right; right; right; right; left
        exact ⟨ha, hb'⟩
      · right; right; right; right; right; right; right; right; right; right
        exact ⟨h4, hy1, hx1⟩

/-- **The two-wire block carries the flow forward.** The successor is the one two
    composed appends give; the numbering gives both fresh heads the same value,
    which is what the cross edge needs — each must precede the other's output,
    and `ord_out` is what puts it there. -/
noncomputable def crossFlow (B : Builder n) (c t : Fin n) (hct : c ≠ t)
    (F : BuilderFlow B) : BuilderFlow (B.appendCross c t hct) where
  succ := (appendFlow (B.append c 0) t 0 (appendFlow B c 0 F)).succ
  ord := fun v =>
    if v = 2 * n + B.numI ∨ v = 2 * n + B.numI + 1 then
      2 * max (F.ord (B.frontier c)) (F.ord (B.frontier t)) + 1
    else 2 * F.ord v
  succ_adj := by
    intro v hv hout
    refine cross_adj_of_append B c t hct v _ ?_
    exact (appendFlow (B.append c 0) t 0 (appendFlow B c 0 F)).succ_adj v
      (by simp only [append_numI]; simp only [appendCross_numI] at hv; omega) hout
  succ_frontier := fun r =>
    (appendFlow (B.append c 0) t 0 (appendFlow B c 0 F)).succ_frontier r
  ord_lt_succ := by
    intro v hv hout
    rw [isOutNat] at hout
    have hfc := B.frontier_interior c
    have hft := B.frontier_interior t
    have hoc1 := n_le_outVtx c
    have hoc2 := outVtx_lt c
    have hot1 := n_le_outVtx t
    have hot2 := outVtx_lt t
    have hmc : F.ord (B.frontier c) < F.ord (outVtx c) := by
      rw [← F.succ_frontier c]
      exact F.ord_lt_succ _ hfc.2 (by rw [isOutNat]; omega)
    have hmt : F.ord (B.frontier t) < F.ord (outVtx t) := by
      rw [← F.succ_frontier t]
      exact F.ord_lt_succ _ hft.2 (by rw [isOutNat]; omega)
    have hxc : F.ord (B.frontier t) < F.ord (outVtx c) :=
      F.ord_out _ _ (by rw [isOutNat]; omega) (by rw [isOutNat]; omega)
    have hxt : F.ord (B.frontier c) < F.ord (outVtx t) :=
      F.ord_out _ _ (by rw [isOutNat]; omega) (by rw [isOutNat]; omega)
    have hml := le_max_left (F.ord (B.frontier c)) (F.ord (B.frontier t))
    have hmr := le_max_right (F.ord (B.frontier c)) (F.ord (B.frontier t))
    have hoo : outVtx c ≠ outVtx t := fun hh => hct (outVtx_injective hh)
    simp only [appendCross_numI] at hv
    rw [crossSucc_eq B c t hct F v]
    by_cases h1 : v = B.frontier t
    · rw [ite_eq_left h1, ite_eq_left (Or.inr rfl), ite_eq_right (by omega), h1]
      omega
    · rw [ite_eq_right h1]
      by_cases h2 : v = 2 * n + B.numI + 1
      · rw [ite_eq_left h2, ite_eq_left (Or.inr h2), ite_eq_right (by omega)]
        omega
      · rw [ite_eq_right h2]
        by_cases h3 : v = B.frontier c
        · rw [ite_eq_left h3, ite_eq_left (Or.inl rfl), ite_eq_right (by omega), h3]
          omega
        · rw [ite_eq_right h3]
          by_cases h4 : v = 2 * n + B.numI
          · rw [ite_eq_left h4, ite_eq_left (Or.inl h4), ite_eq_right (by omega)]
            omega
          · rw [ite_eq_right h4, ite_eq_right (by omega)]
            have hvb : v < 2 * n + B.numI := by omega
            have hnout : ¬ isOutNat n v := by rw [isOutNat]; omega
            have hsb := (B.adj_bounded _ _ (F.succ_adj v hvb hnout)).2
            rw [ite_eq_right (by omega)]
            have := F.ord_lt_succ v hvb hnout
            omega
  ord_lt_of_adj := by
    intro v w hv hout hwv hadj
    rw [isOutNat] at hout
    have hfc := B.frontier_interior c
    have hft := B.frontier_interior t
    have hne : B.frontier c ≠ B.frontier t := fun hh => hct (B.frontier_inj hh)
    have hoc1 := n_le_outVtx c
    have hoc2 := outVtx_lt c
    have hot1 := n_le_outVtx t
    have hot2 := outVtx_lt t
    have hmc : F.ord (B.frontier c) < F.ord (outVtx c) := by
      rw [← F.succ_frontier c]
      exact F.ord_lt_succ _ hfc.2 (by rw [isOutNat]; omega)
    have hmt : F.ord (B.frontier t) < F.ord (outVtx t) := by
      rw [← F.succ_frontier t]
      exact F.ord_lt_succ _ hft.2 (by rw [isOutNat]; omega)
    have hxc : F.ord (B.frontier t) < F.ord (outVtx c) :=
      F.ord_out _ _ (by rw [isOutNat]; omega) (by rw [isOutNat]; omega)
    have hxt : F.ord (B.frontier c) < F.ord (outVtx t) :=
      F.ord_out _ _ (by rw [isOutNat]; omega) (by rw [isOutNat]; omega)
    have hml := le_max_left (F.ord (B.frontier c)) (F.ord (B.frontier t))
    have hmr := le_max_right (F.ord (B.frontier c)) (F.ord (B.frontier t))
    have hoo : outVtx c ≠ outVtx t := fun hh => hct (outVtx_injective hh)
    have hocf : B.adj (outVtx c) (B.frontier c) = true := (B.outClean c _).2 rfl
    have hotf : B.adj (outVtx t) (B.frontier t) = true := (B.outClean t _).2 rfl
    simp only [appendCross_numI] at hv
    have hadj' : (B.appendCross c t hct).adj
        ((appendFlow (B.append c 0) t 0 (appendFlow B c 0 F)).succ v) w = true := hadj
    rw [crossSucc_eq B c t hct F v] at hadj'
    by_cases h1 : v = B.frontier t
    · rw [ite_eq_left h1] at hadj'
      rw [ite_eq_right (by omega : ¬ (v = 2 * n + B.numI ∨ v = 2 * n + B.numI + 1)), h1]
      rcases of_crossAdj B c t hct _ _ hadj' with
        ⟨ha, -⟩ | ⟨-, hb⟩ | ⟨ha, -⟩ | ⟨-, hb⟩ | ⟨-, hb⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ |
          ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨hb, -, -⟩
      · omega
      · rw [ite_eq_left (Or.inl hb)]; omega
      · omega
      · exact absurd (hb.trans h1.symm) hwv
      · rw [hb, ite_eq_right (by omega)]; omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact absurd (B.adj_bounded _ _ hb).1 (by omega)
    · rw [ite_eq_right h1] at hadj'
      by_cases h2 : v = 2 * n + B.numI + 1
      · rw [ite_eq_left h2] at hadj'
        rw [ite_eq_left (Or.inr h2)]
        rcases of_crossAdj B c t hct _ _ hadj' with
          ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨-, hb⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ |
            ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨hb, -, hx⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · exact absurd (hb.trans h2.symm) hwv
        · omega
        · omega
        · omega
        · exact absurd ha.symm hoo
        · exact absurd ((B.outClean t w).1 hb) (fun hh => hx ⟨rfl, hh⟩)
      · rw [ite_eq_right h2] at hadj'
        by_cases h3 : v = B.frontier c
        · rw [ite_eq_left h3] at hadj'
          rw [ite_eq_right (by omega : ¬ (v = 2 * n + B.numI ∨ v = 2 * n + B.numI + 1)), h3]
          rcases of_crossAdj B c t hct _ _ hadj' with
            ⟨-, hb⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨-, hb⟩ |
              ⟨-, hb⟩ | ⟨ha, -⟩ | ⟨hb, -, -⟩
          · rw [ite_eq_left (Or.inr hb)]; omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · exact absurd (hb.trans h3.symm) hwv
          · rw [hb, ite_eq_right (by omega)]; omega
          · omega
          · exact absurd (B.adj_bounded _ _ hb).1 (by omega)
        · rw [ite_eq_right h3] at hadj'
          by_cases h4 : v = 2 * n + B.numI
          · rw [ite_eq_left h4] at hadj'
            rw [ite_eq_left (Or.inl h4)]
            rcases of_crossAdj B c t hct _ _ hadj' with
              ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ |
                ⟨ha, -⟩ | ⟨-, hb⟩ | ⟨hb, hx, -⟩
            · omega
            · omega
            · omega
            · omega
            · omega
            · exact absurd ha hoo
            · omega
            · omega
            · omega
            · exact absurd (hb.trans h4.symm) hwv
            · exact absurd ((B.outClean c w).1 hb) (fun hh => hx ⟨rfl, hh⟩)
          · rw [ite_eq_right h4] at hadj'
            rw [ite_eq_right (by omega : ¬ (v = 2 * n + B.numI ∨ v = 2 * n + B.numI + 1))]
            have hvb : v < 2 * n + B.numI := by omega
            have hnout : ¬ isOutNat n v := by rw [isOutNat]; omega
            have hsb := (B.adj_bounded _ _ (F.succ_adj v hvb hnout)).2
            have hfv := F.ord_lt_succ v hvb hnout
            rcases of_crossAdj B c t hct _ _ hadj' with
              ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, hb⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, hb⟩ |
                ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨hb, -, -⟩
            · omega
            · omega
            · rw [ha] at hfv
              rw [hb, ite_eq_left (Or.inr rfl)]
              omega
            · omega
            · omega
            · have hsv := F.succ_adj v hvb hnout
              rw [ha, B.adj_symm] at hsv
              exact absurd ((B.outClean t v).1 hsv) h1
            · rw [ha] at hfv
              rw [hb, ite_eq_left (Or.inl rfl)]
              omega
            · omega
            · omega
            · have hsv := F.succ_adj v hvb hnout
              rw [ha, B.adj_symm] at hsv
              exact absurd ((B.outClean c v).1 hsv) h3
            · have hwb := (B.adj_bounded _ _ hb).2
              rw [ite_eq_right (by omega)]
              have := F.ord_lt_of_adj v w hvb hnout hwv hb
              omega
  ord_out := by
    intro v w hv hw
    rw [isOutNat] at hv hw
    have hfc := B.frontier_interior c
    have hft := B.frontier_interior t
    have hwc : F.ord (B.frontier c) < F.ord w :=
      F.ord_out _ _ (by rw [isOutNat]; omega) (by rw [isOutNat]; omega)
    have hwt : F.ord (B.frontier t) < F.ord w :=
      F.ord_out _ _ (by rw [isOutNat]; omega) (by rw [isOutNat]; omega)
    rw [ite_eq_right (by omega : ¬ (w = 2 * n + B.numI ∨ w = 2 * n + B.numI + 1))]
    by_cases h : v = 2 * n + B.numI ∨ v = 2 * n + B.numI + 1
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      have := F.ord_out v w (by rw [isOutNat]; omega) (by rw [isOutNat]; omega)
      omega

theorem hasBuilderFlow_appendCross (B : Builder n) (c t : Fin n) (hct : c ≠ t)
    (h : HasBuilderFlow B) : HasBuilderFlow (B.appendCross c t hct) :=
  h.elim fun F => ⟨crossFlow B c t hct F⟩

/-- Every gate block carries the flow forward. -/
theorem hasBuilderFlow_gateBlock (g : Gate n) (B : Builder n)
    (h : HasBuilderFlow B) : HasBuilderFlow (gateBlock g B) := by
  obtain ⟨hH, hRz, hZ, hS, hT, hTdg, hX, hY⟩ := hasBuilderFlow_gateBlock_unary B h
  cases g with
  | H q => exact hH q
  | X q => exact hX q
  | Y q => exact hY q
  | Z q => exact hZ q
  | S q => exact hS q
  | T q => exact hT q
  | Tdg q => exact hTdg q
  | Rz q θ => exact hRz q θ
  | RzQ q a => exact hRz q (PiLin.toReal a)
  | CNOT c t =>
    show HasBuilderFlow (if hh : c = t then B else _)
    by_cases hh : c = t
    · rw [dite_eq_left hh]; exact h
    · rw [dite_eq_right hh]
      exact hasBuilderFlow_append _ c 0
        (hasBuilderFlow_appendCross _ c t hh (hasBuilderFlow_append _ t 0 h))
  | CZ c t =>
    show HasBuilderFlow (if hh : c = t then B else _)
    by_cases hh : c = t
    · rw [dite_eq_left hh]; exact h
    · rw [dite_eq_right hh]
      exact hasBuilderFlow_append _ t 0
        (hasBuilderFlow_append _ c 0 (hasBuilderFlow_appendCross _ c t hh h))

/-- **The fold carries the flow.** Every circuit's builder has one, by induction
    over the gates: the one-wire blocks are appends, the two-wire blocks are an
    `appendCross` between appends. -/
theorem hasBuilderFlow_buildCircuit (k : Circuit n) (B : Builder n)
    (h : HasBuilderFlow B) : HasBuilderFlow (buildCircuit k B) := by
  induction k generalizing B with
  | empty => exact h
  | gate g k ih => exact ih (gateBlock g B) (hasBuilderFlow_gateBlock g B h)
  | seq k₁ k₂ ih₁ ih₂ => exact ih₂ _ (ih₁ B h)

/-- **Every circuit's translation carries a flow.** -/
theorem hasBuilderFlow_circuitBuilder (k : Circuit n) :
    HasBuilderFlow (buildCircuit k (seed n)) :=
  hasBuilderFlow_buildCircuit k (seed n) (hasBuilderFlow_seed n)

/-! ## Back to the graph index

The ℕ indices are what makes the fold provable; `CausalFlow` at `Fin` indices is
what an extraction procedure consumes. -/

/-- **A builder's flow is a causal flow on its graph.** The successor is clamped
    on the outputs, where both notions leave it unconstrained. -/
noncomputable def BuilderFlow.toCausalFlow (B : Builder n) (F : BuilderFlow B) :
    CausalFlow (toGraph B) where
  succ v := if h : F.succ v.val < (toGraph B).totalVertices then ⟨F.succ v.val, h⟩ else v
  ord v := F.ord v.val
  succ_adj := by
    intro v hv
    rw [isOutputVertex] at hv
    have hvb : v.val < 2 * n + B.numI := by have := v.isLt; simpa using this
    have hnout : ¬ isOutNat n v.val := by rw [isOutNat]; omega
    have hsa := F.succ_adj v.val hvb hnout
    have hb : F.succ v.val < (toGraph B).totalVertices := by
      have := (B.adj_bounded _ _ hsa).2; simpa using this
    rw [dite_eq_left hb, toGraph_adj]
    exact hsa
  ord_lt_succ := by
    intro v hv
    rw [isOutputVertex] at hv
    have hvb : v.val < 2 * n + B.numI := by have := v.isLt; simpa using this
    have hnout : ¬ isOutNat n v.val := by rw [isOutNat]; omega
    have hb : F.succ v.val < (toGraph B).totalVertices := by
      have := (B.adj_bounded _ _ (F.succ_adj v.val hvb hnout)).2; simpa using this
    rw [dite_eq_left hb]
    exact F.ord_lt_succ v.val hvb hnout
  ord_lt_of_adj_succ := by
    intro v w hv hwv hadj
    rw [isOutputVertex] at hv
    have hvb : v.val < 2 * n + B.numI := by have := v.isLt; simpa using this
    have hnout : ¬ isOutNat n v.val := by rw [isOutNat]; omega
    have hb : F.succ v.val < (toGraph B).totalVertices := by
      have := (B.adj_bounded _ _ (F.succ_adj v.val hvb hnout)).2; simpa using this
    rw [dite_eq_left hb, toGraph_adj] at hadj
    exact F.ord_lt_of_adj v.val w.val hvb hnout (fun hh => hwv (Fin.ext hh)) hadj

/-- **Every circuit's graph carries a causal flow.** -/
theorem causalFlow_circuitToGraph (k : Circuit n) :
    Nonempty (CausalFlow (circuitToGraph k)) :=
  (hasBuilderFlow_circuitBuilder k).elim fun F => ⟨F.toCausalFlow _⟩

end CatCrypt.Quantum.ZXGraph.Builder
