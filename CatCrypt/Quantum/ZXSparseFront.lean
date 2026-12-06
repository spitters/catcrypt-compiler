/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXSparseReduce
public import CatCrypt.Quantum.ZXFront

/-!
# The front on neighbour lists

`circuitToResGraph` folds a circuit into an `SBuilder`, whose adjacency is a
function: each appended vertex wraps the previous adjacency in one more test, so
a lookup after `k` appends runs through `k` tests. `SpBuilder` runs the same fold
on neighbour lists: an append rewrites the lists of the wire's frontier vertex
and output vertex and pushes the list of the fresh vertex, at the cost of those
two degrees. Its result is an `SpGraph`, the input of the sparse reduction.

`SpRel` says a list builder and a residue builder describe the same state; each
step of the two folds keeps it, so the list fold succeeds exactly when the
residue fold does and the graphs they produce are equal.

## Main definitions

* `SpBuilder`, `spBuildCircuit` — the fold on neighbour lists.
* `circuitToSpGraph` — the front on neighbour lists, `none` off the Clifford+T
  fragment.
* `reduceSparseFromSp` — the sparse reduction started from neighbour lists.
* `reduceSparseCircuit` — the front on neighbour lists, then the sparse
  reduction.

## Main results

* `map_toRes_circuitToSpGraph` — the list front's graph is `circuitToResGraph`'s.
* `graphEquiv_reduceSparseFromSp`, `tCount_reduceSparseFromSp_le` — the
  reduction from lists preserves the denotation up to a nonzero scalar and does
  not raise the T-count.
* `graphEquiv_reduceSparseCircuit`, `tCount_reduceSparseCircuit_le` — the same
  for the circuit entry, against the circuit's graph and `circuitToResGraph`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

variable {m n : ℕ}

/-! ## The sparse reduction from neighbour lists -/

/-- **The sparse reduction started from neighbour lists**: `reduceSparse`
    without the conversion from the table. -/
def reduceSparseFromSp (k : ℕ) (t₀ : SpGraph m n) : ResGraph m n :=
  let t := t₀.insulateS (boundaryEdges t₀.toRes)
  tabulate (SpGraph.roundsS k (m + n + t.numInterior + 1) t).toRes

/-- **The reduction from lists preserves the denotation up to a nonzero
    scalar.** -/
theorem graphEquiv_reduceSparseFromSp (k : ℕ) (t : SpGraph m n) :
    GraphEquiv (graphDenote (reduceSparseFromSp k t).toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  rw [reduceSparseFromSp, tabulate_eq]
  refine GraphEquiv.trans (SpGraph.graphEquiv_roundsS _ _ _) ?_
  rw [SpGraph.toRes_insulateS, graphDenote_insulateResidue]

/-- **The reduction from lists does not raise the T-count.** -/
theorem tCount_reduceSparseFromSp_le (k : ℕ) (t : SpGraph m n) :
    tCount (reduceSparseFromSp k t) ≤ tCount t.toRes := by
  rw [reduceSparseFromSp, tCount_tabulate]
  refine (SpGraph.tCount_roundsS_le _ _ _).trans (le_of_eq ?_)
  rw [SpGraph.toRes_insulateS, tCount_insulateResidue]

namespace Builder

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.QCircuit

/-! ## The fold on neighbour lists -/

/-- The fold state on neighbour lists: the vertex count, the frontier vertex of
    each wire, the residue of each interior vertex by interior index, and the
    neighbours of each vertex. -/
structure SpBuilder (n : ℕ) where
  /-- Interior vertices allocated so far. -/
  numI : ℕ
  /-- The interior vertex carrying each wire, by wire index. -/
  front : Array ℕ
  /-- The residue of each interior vertex, by interior index. -/
  phases : Array (Fin 8)
  /-- The neighbours of each vertex. -/
  rows : Array (List ℕ)

/-- The neighbours of vertex `a` in the graph of the empty circuit: an input or
    output vertex lists its wire's interior vertex, and the interior vertex of
    wire `q` lists the input and output of `q`. -/
def spSeedRow (n a : ℕ) : List ℕ :=
  if a < n then [2 * n + (n - 1 - a)]
  else if a < 2 * n then [2 * n + (2 * n - 1 - a)]
  else if a < 2 * n + n then [n - 1 - (a - 2 * n), n + (n - 1 - (a - 2 * n))]
  else []

/-- The list fold's seed, the graph of the empty circuit. -/
def spSeed (n : ℕ) : SpBuilder n where
  numI := n
  front := Array.ofFn fun q : Fin n => 2 * n + q.val
  phases := Array.replicate n 0
  rows := Array.ofFn fun a : Fin (2 * n + n) => spSeedRow n a.val

/-- The lists after appending the fresh vertex `w` to the edge from the frontier
    vertex `f` to the output vertex `o`: `f` lists `w` in place of `o`, `o` lists
    `w` in place of `f`, and `w` lists `o` and `f`. The fresh vertex goes to the
    end of each list, which keeps the lists in ascending order, the order of
    `ResGraph.toSp`. -/
def spAppendRows (rows : Array (List ℕ)) (f o w : ℕ) : Array (List ℕ) :=
  let rf := rows.getD f []
  let ro := rows.getD o []
  ((rows.setIfInBounds f (rf.filter (· != o) ++ [w])).setIfInBounds o
    (ro.filter (· != f) ++ [w])).push [o, f]

/-- Append a fresh vertex of residue `k` to wire `q`. -/
def spAppend (X : SpBuilder n) (q : Fin n) (k : Fin 8) : SpBuilder n where
  numI := X.numI + 1
  front := X.front.setIfInBounds q.val (2 * n + X.numI)
  phases := X.phases.push k
  rows := spAppendRows X.rows (X.front.getD q.val 0) (outVtx q) (2 * n + X.numI)

/-- The lists after adding the edge `{x, y}`, each new entry at the end of its
    list. -/
def spAddEdgeRows (rows : Array (List ℕ)) (x y : ℕ) : Array (List ℕ) :=
  let rx := rows.getD x []
  let ry := rows.getD y []
  (rows.setIfInBounds x (rx ++ [y])).setIfInBounds y (ry ++ [x])

/-- Append a fresh vertex to each of `c` and `t` and join the two. -/
def spAppendCross (X : SpBuilder n) (c t : Fin n) : SpBuilder n :=
  let X' := spAppend (spAppend X c 0) t 0
  { X' with rows := spAddEdgeRows X'.rows (2 * n + X.numI) (2 * n + X.numI + 1) }

/-- A gate's block on the lists, `none` off the Clifford+T fragment. -/
def spGateBlock : Gate n → SpBuilder n → Option (SpBuilder n)
  | .H q, X => some (spAppend X q 0)
  | .Z q, X => some (spAppend (spAppend X q 4) q 0)
  | .S q, X => some (spAppend (spAppend X q 2) q 0)
  | .T q, X => some (spAppend (spAppend X q 1) q 0)
  | .Tdg q, X => some (spAppend (spAppend X q 7) q 0)
  | .Rz _ _, _ => none
  | .RzQ q a, X =>
      match quarterResidue a with
      | some r => some (spAppend (spAppend X q r) q 0)
      | none => none
  | .X q, X => some (spAppend (spAppend X q 0) q 4)
  | .Y q, X => some (spAppend (spAppend X q 4) q 4)
  | .CZ c t, X =>
      if c = t then some X else some (spAppend (spAppend (spAppendCross X c t) c 0) t 0)
  | .CNOT c t, X =>
      if c = t then some X else some (spAppend (spAppendCross (spAppend X t 0) c t) c 0)

/-- Fold a circuit into the list builder, head gate first. -/
def spBuildCircuit : Circuit n → SpBuilder n → Option (SpBuilder n)
  | .empty, X => some X
  | .gate g c, X => (spGateBlock g X).bind (spBuildCircuit c)
  | .seq c₁ c₂, X => (spBuildCircuit c₁ X).bind (spBuildCircuit c₂)

/-! ## The list fold and the residue fold stay in step -/

/-- A list builder describes a residue builder: same vertex count, frontier,
    residues and adjacency. -/
structure SpRel (X : SpBuilder n) (S : SBuilder n) : Prop where
  /-- Same vertex count. -/
  numI : X.numI = S.numI
  /-- One frontier entry per wire. -/
  front_size : X.front.size = n
  /-- Same frontier. -/
  front : ∀ q : Fin n, X.front.getD q.val 0 = S.frontier q
  /-- One residue per interior vertex. -/
  phases_size : X.phases.size = X.numI
  /-- Same residues. -/
  phases : ∀ i, i < X.numI → X.phases.getD i 0 = S.rphase (2 * n + i)
  /-- One list per vertex. -/
  rows_size : X.rows.size = 2 * n + X.numI
  /-- Membership in the lists is the adjacency. -/
  rows : ∀ a b, b ∈ X.rows.getD a [] ↔ S.adj a b = true

/-- The relation the two folds keep: the list builder describes the residue
    builder, and the residue builder agrees with some real builder. -/
def SpAgrees (X : SpBuilder n) (S : SBuilder n) : Prop :=
  SpRel X S ∧ ∃ B : Builder n, Agrees S B

lemma mem_spSeedRow (n a b : ℕ) : b ∈ spSeedRow n a ↔ seedAdj n a b = true := by
  unfold spSeedRow seedAdj
  rw [decide_eq_true_iff]
  unfold inVtx outVtx
  constructor
  · intro h
    split_ifs at h with h1 h2 h3
    · rw [List.mem_singleton] at h
      exact ⟨⟨n - 1 - a, by omega⟩, Or.inl ⟨by simp; omega, by simp; omega⟩⟩
    · rw [List.mem_singleton] at h
      exact ⟨⟨2 * n - 1 - a, by omega⟩, Or.inr (Or.inr (Or.inl ⟨by simp; omega, by simp; omega⟩))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact ⟨⟨a - 2 * n, by omega⟩, Or.inr (Or.inl ⟨by simp; omega, by simp; omega⟩)⟩
      · exact ⟨⟨a - 2 * n, by omega⟩, Or.inr (Or.inr (Or.inr ⟨by simp; omega, by simp; omega⟩))⟩
    · exact absurd h List.not_mem_nil
  · rintro ⟨q, h | h | h | h⟩ <;> have hq := q.isLt <;> obtain ⟨ha, hb⟩ := h <;>
      split_ifs <;> simp <;> omega

lemma spAgrees_spSeed (n : ℕ) : SpAgrees (spSeed n) (sSeed n) := by
  refine ⟨⟨rfl, Array.size_ofFn, ?_, Array.size_replicate, ?_, Array.size_ofFn, ?_⟩,
    _, agrees_sSeed n⟩
  · intro q
    simp [spSeed, sSeed, Array.getD_eq_getD_getElem?, q.isLt]
  · intro i hi
    have hi' : i < n := hi
    simp [spSeed, sSeed, Array.getD_eq_getD_getElem?, hi']
  · intro a b
    show b ∈ (Array.ofFn fun a : Fin (2 * n + n) => spSeedRow n a.val).getD a [] ↔
      seedAdj n a b = true
    rw [← mem_spSeedRow]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    by_cases ha : a < 2 * n + n
    · simp [ha]
    · simp [ha, spSeedRow, show ¬ a < n by omega, show ¬ a < 2 * n by omega]

/-- The entries of `spAppendRows`. -/
lemma getD_spAppendRows (rows : Array (List ℕ)) {f o w : ℕ} (hf : f < rows.size)
    (ho : o < rows.size) (hw : rows.size = w) (hfo : f ≠ o) (a : ℕ) :
    (spAppendRows rows f o w).getD a [] =
      if a = f then (rows.getD f []).filter (· != o) ++ [w]
      else if a = o then (rows.getD o []).filter (· != f) ++ [w]
      else if a = w then [o, f]
      else rows.getD a [] := by
  simp only [spAppendRows, Array.getD_eq_getD_getElem?, Array.getElem?_push,
    Array.size_setIfInBounds, Array.getElem?_setIfInBounds]
  split_ifs <;> first | rfl | omega

lemma spRel_spAppend {X : SpBuilder n} {S : SBuilder n} {B : Builder n} (h : SpRel X S)
    (hA : Agrees S B) (q : Fin n) (k : Fin 8) : SpRel (spAppend X q k) (sAppend S q k) := by
  have hfB := B.frontier_interior q
  have hf : X.front.getD q.val 0 = B.frontier q := (h.front q).trans (hA.frontier q)
  have ho := outVtx_lt q
  have hn := hA.numI
  have hw : ∀ b, S.adj (2 * n + S.numI) b = false := by
    intro b
    rw [← Bool.not_eq_true, ← h.rows, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_none (by rw [h.rows_size, h.numI])]
    exact List.not_mem_nil
  refine ⟨by simp [spAppend, sAppend, h.numI], by simp [spAppend, h.front_size], ?_,
    by simp [spAppend, h.phases_size], ?_, ?_, ?_⟩
  · intro r
    show (X.front.setIfInBounds q.val (2 * n + X.numI)).getD r.val 0 =
      Function.update S.frontier q (2 * n + S.numI) r
    rw [getD_setIfInBounds, h.numI]
    by_cases hr : r = q
    · subst hr; simp [h.front_size]
    · rw [Function.update_of_ne hr, ← h.front r]
      have : r.val ≠ q.val := fun e => hr (Fin.ext e)
      simp [this]
  · intro i hi
    show (X.phases.push k).getD i 0 =
      (if 2 * n + i = 2 * n + S.numI then k else S.rphase (2 * n + i))
    have hi' : i < X.numI + 1 := hi
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_push, h.phases_size]
    by_cases h1 : i = X.numI
    · subst h1; simp [h.numI]
    · rw [ite_eq_right h1, ite_eq_right (by rw [← h.numI]; omega), ← Array.getD_eq_getD_getElem?,
        h.phases i (by omega)]
  · simp [spAppend, spAppendRows, h.rows_size]; omega
  · intro a b
    show b ∈ (spAppendRows X.rows (X.front.getD q.val 0) (outVtx q) (2 * n + X.numI)).getD a [] ↔
      sAppendAdj S q a b = true
    rw [getD_spAppendRows X.rows (by rw [hf, h.rows_size, h.numI, hn]; omega)
      (by rw [h.rows_size]; omega) h.rows_size (by rw [hf]; omega), hf, sAppendAdj,
      hA.frontier q, h.numI, hn]
    rw [hn] at hw
    have e1 : B.frontier q ≠ outVtx q := by omega
    have e2 : B.frontier q ≠ 2 * n + B.numI := by omega
    have e3 : outVtx q ≠ 2 * n + B.numI := by omega
    by_cases ha : a = B.frontier q
    · subst ha
      simp [pairEq, e1, e2]
      rw [← h.rows, Array.getD_eq_getD_getElem?]
      by_cases hb : b = outVtx q <;> by_cases hb' : b = 2 * n + B.numI <;> simp_all
    by_cases ho' : a = outVtx q
    · subst ho'
      simp [pairEq, e1.symm, e3]
      rw [← h.rows, Array.getD_eq_getD_getElem?]
      by_cases hb : b = B.frontier q <;> by_cases hb' : b = 2 * n + B.numI <;> simp_all
    by_cases hw' : a = 2 * n + B.numI
    · subst hw'
      simp [pairEq, e2.symm, e3.symm, hw, or_comm]
    · simp [pairEq, ha, ho', hw']
      rw [← h.rows, Array.getD_eq_getD_getElem?]

/-- Membership in the lists after adding the edge `{x, y}`. -/
lemma mem_spAddEdgeRows (rows : Array (List ℕ)) {x y : ℕ} (hx : x < rows.size)
    (hy : y < rows.size) (hxy : x ≠ y) (a b : ℕ) :
    b ∈ (spAddEdgeRows rows x y).getD a [] ↔ pairEq a b x y = true ∨ b ∈ rows.getD a [] := by
  simp only [spAddEdgeRows, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
    Array.size_setIfInBounds]
  by_cases hay : a = y
  · subst hay; simp [pairEq, hy, Ne.symm hxy, or_comm]
  · by_cases hax : a = x
    · subst hax; simp [pairEq, hx, hxy, Ne.symm hay, or_comm]
    · simp [pairEq, Ne.symm hay, Ne.symm hax, hax, hay]

lemma spAppendCross_rows (X : SpBuilder n) (c t : Fin n) :
    (spAppendCross X c t).rows = spAddEdgeRows (spAppend (spAppend X c 0) t 0).rows
      (2 * n + X.numI) (2 * n + X.numI + 1) := by
  dsimp only [spAppendCross]

lemma spRel_spAppendCross {X : SpBuilder n} {S : SBuilder n} {B : Builder n} (h : SpRel X S)
    (hA : Agrees S B) (c t : Fin n) : SpRel (spAppendCross X c t) (sAppendCross S c t) := by
  have h2 := spRel_spAppend (spRel_spAppend h hA c 0) (agrees_sAppend hA c 0) t 0
  have hs : (spAppend (spAppend X c 0) t 0).rows.size = 2 * n + X.numI + 2 := h2.rows_size
  refine ⟨h2.numI, h2.front_size, h2.front, h2.phases_size, h2.phases, ?_, ?_⟩
  · rw [spAppendCross_rows]
    simp only [spAddEdgeRows, Array.size_setIfInBounds, hs]
    rfl
  intro a b
  have e : (sAppendCross S c t).adj a b = (pairEq a b (2 * n + S.numI) (2 * n + S.numI + 1) ||
      (sAppend (sAppend S c 0) t 0).adj a b) := rfl
  rw [spAppendCross_rows, e, mem_spAddEdgeRows _ (by omega) (by omega) (by omega), h2.rows, h.numI, Bool.or_eq_true]

lemma spAgrees_spAppend {X : SpBuilder n} {S : SBuilder n} (h : SpAgrees X S) (q : Fin n)
    (k : Fin 8) : SpAgrees (spAppend X q k) (sAppend S q k) := by
  obtain ⟨hR, B, hA⟩ := h
  exact ⟨spRel_spAppend hR hA q k, _, agrees_sAppend hA q k⟩

lemma spAgrees_spAppendCross {X : SpBuilder n} {S : SBuilder n} (h : SpAgrees X S)
    (c t : Fin n) (hct : c ≠ t) : SpAgrees (spAppendCross X c t) (sAppendCross S c t) := by
  obtain ⟨hR, B, hA⟩ := h
  exact ⟨spRel_spAppendCross hR hA c t, _, agrees_sAppendCross hA c t hct⟩

lemma optionRel_bind {α β γ δ : Type} {R : α → β → Prop} {R' : γ → δ → Prop}
    {a : Option α} {b : Option β} {f : α → Option γ} {g : β → Option δ}
    (h : Option.Rel R a b) (hf : ∀ x y, R x y → Option.Rel R' (f x) (g y)) :
    Option.Rel R' (a.bind f) (b.bind g) := by
  cases h with
  | none => exact .none
  | some hxy => exact hf _ _ hxy

/-- **A gate's block keeps the two folds in step**: both fail, or both succeed
    in related states. -/
theorem rel_spGateBlock (g : Gate n) {X : SpBuilder n} {S : SBuilder n} (h : SpAgrees X S) :
    Option.Rel SpAgrees (spGateBlock g X) (sGateBlock g S) := by
  cases g with
  | H q => exact .some (spAgrees_spAppend h q 0)
  | Z q => exact .some (spAgrees_spAppend (spAgrees_spAppend h q 4) q 0)
  | S q => exact .some (spAgrees_spAppend (spAgrees_spAppend h q 2) q 0)
  | T q => exact .some (spAgrees_spAppend (spAgrees_spAppend h q 1) q 0)
  | Tdg q => exact .some (spAgrees_spAppend (spAgrees_spAppend h q 7) q 0)
  | Rz q θ => exact .none
  | RzQ q a =>
    rcases hq : quarterResidue a with _ | r <;> simp only [spGateBlock, sGateBlock, hq]
    · exact .none
    · exact .some (spAgrees_spAppend (spAgrees_spAppend h q r) q 0)
  | X q => exact .some (spAgrees_spAppend (spAgrees_spAppend h q 0) q 4)
  | Y q => exact .some (spAgrees_spAppend (spAgrees_spAppend h q 4) q 4)
  | CZ c t =>
    by_cases hct : c = t <;> simp only [spGateBlock, sGateBlock, hct, ite_true, ite_false]
    · exact .some h
    · exact .some (spAgrees_spAppend (spAgrees_spAppend (spAgrees_spAppendCross h c t hct) c 0) t 0)
  | CNOT c t =>
    by_cases hct : c = t <;> simp only [spGateBlock, sGateBlock, hct, ite_true, ite_false]
    · exact .some h
    · exact .some (spAgrees_spAppend (spAgrees_spAppendCross (spAgrees_spAppend h t 0) c t hct) c 0)

/-- **The two folds stay in step over a circuit.** -/
theorem rel_spBuildCircuit (c : Circuit n) : ∀ {X : SpBuilder n} {S : SBuilder n},
    SpAgrees X S → Option.Rel SpAgrees (spBuildCircuit c X) (sBuildCircuit c S) := by
  induction c with
  | empty => intro X S h; exact .some h
  | gate g k ih =>
    intro X S h
    rw [spBuildCircuit, sBuildCircuit]
    exact optionRel_bind (rel_spGateBlock g h) (fun _ _ => ih)
  | seq k₁ k₂ ih₁ ih₂ =>
    intro X S h
    rw [spBuildCircuit, sBuildCircuit]
    exact optionRel_bind (ih₁ h) (fun _ _ => ih₂)

/-! ## The front on neighbour lists -/

/-- The neighbour-list graph a list builder describes. -/
def SpBuilder.toSpGraph (X : SpBuilder n) (h : ∃ S, SpAgrees X S) : SpGraph n n where
  numInterior := X.numI
  phases := X.phases
  rows := X.rows
  phases_size := by obtain ⟨S, hR, -⟩ := h; exact hR.phases_size
  rows_size := by obtain ⟨S, hR, -⟩ := h; rw [hR.rows_size, two_mul]
  symm := fun i j => by
    obtain ⟨S, hR, B, hA⟩ := h
    rw [hR.rows, hR.rows, hA.symm_adj]
  irrefl := fun i hm => by
    obtain ⟨S, hR, B, hA⟩ := h
    have := (hR.rows i i).1 hm
    rw [hA.irrefl_adj] at this
    exact Bool.false_ne_true this

lemma exists_spAgrees_of_spBuildCircuit (c : Circuit n) {X : SpBuilder n}
    (hX : spBuildCircuit c (spSeed n) = some X) : ∃ S, SpAgrees X S := by
  have hr := rel_spBuildCircuit c (spAgrees_spSeed n)
  rw [hX] at hr
  generalize sBuildCircuit c (sSeed n) = o at hr
  cases hr with
  | some h => exact ⟨_, h⟩

/-- **The neighbour-list graph of a circuit**, when the circuit is Clifford+T. -/
def circuitToSpGraph (c : Circuit n) : Option (SpGraph n n) :=
  match hX : spBuildCircuit c (spSeed n) with
  | none => none
  | some X => some (X.toSpGraph (exists_spAgrees_of_spBuildCircuit c hX))

theorem toRes_toSpGraph {X : SpBuilder n} {S : SBuilder n} (h : ∃ S, SpAgrees X S)
    (hR : SpRel X S) (hs : ∀ a b, S.adj a b = S.adj b a) (hi : ∀ a, S.adj a a = false) :
    (X.toSpGraph h).toRes = S.toResGraph hs hi := by
  revert h hR hs hi
  obtain ⟨xn, xf, xp, xr⟩ := X
  obtain ⟨sn, sf, sp, sa⟩ := S
  intro h hR hs hi
  have hn : xn = sn := hR.numI
  subst hn
  apply ResGraph.mk_eq_mk
  · funext i
    exact hR.phases i.val i.isLt
  · funext i j
    show decide (j.val ∈ xr.getD i.val []) = sa i.val j.val
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact hR.rows _ _

/-- **The list front's graph is `circuitToResGraph`'s.** -/
theorem map_toRes_circuitToSpGraph (c : Circuit n) :
    (circuitToSpGraph c).map SpGraph.toRes = circuitToResGraph c := by
  have hr := rel_spBuildCircuit c (spAgrees_spSeed n)
  unfold circuitToSpGraph circuitToResGraph
  split <;> split
  · rfl
  · next hX _ hS => rw [hX, hS] at hr; cases hr
  · next _ hX hS => rw [hX, hS] at hr; cases hr
  · next X hX S hS =>
    rw [hX, hS] at hr
    cases hr with
    | some h => exact congrArg some (toRes_toSpGraph _ h.1 _ _)

/-! ## The circuit entry of the sparse reduction -/

/-- **The front on neighbour lists, then the sparse reduction.** -/
def reduceSparseCircuit (k : ℕ) (c : Circuit n) : Option (ResGraph n n) :=
  (circuitToSpGraph c).map (reduceSparseFromSp k)

lemma circuitToResGraph_of_reduceSparseCircuit {k : ℕ} {c : Circuit n} {r : ResGraph n n}
    (h : reduceSparseCircuit k c = some r) :
    ∃ t : SpGraph n n, circuitToResGraph c = some t.toRes ∧ r = reduceSparseFromSp k t := by
  rw [reduceSparseCircuit, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, by rw [← map_toRes_circuitToSpGraph, ht]; rfl, rfl⟩

/-- **The circuit entry preserves the circuit's denotation up to a nonzero
    scalar.** -/
theorem graphEquiv_reduceSparseCircuit {k : ℕ} {c : Circuit n} {r : ResGraph n n}
    (h : reduceSparseCircuit k c = some r) :
    GraphEquiv (graphDenote r.toZXGraph) (graphDenote (circuitToGraph c)) := by
  obtain ⟨t, hs, rfl⟩ := circuitToResGraph_of_reduceSparseCircuit h
  rw [← graphDenote_circuitToResGraph c _ hs]
  exact graphEquiv_reduceSparseFromSp k t

/-- **The circuit entry does not raise the T-count of `circuitToResGraph`.** -/
theorem tCount_reduceSparseCircuit_le {k : ℕ} {c : Circuit n} {r : ResGraph n n}
    (h : reduceSparseCircuit k c = some r) :
    ∃ s, circuitToResGraph c = some s ∧ tCount r ≤ tCount s := by
  obtain ⟨t, hs, rfl⟩ := circuitToResGraph_of_reduceSparseCircuit h
  exact ⟨_, hs, tCount_reduceSparseFromSp_le k t⟩

end Builder

end CatCrypt.Quantum.ZXGraph
