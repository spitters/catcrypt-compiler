/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXCompact

/-!
# Searching for a relabelling

`unitaryDenote_eq_of_reducedWitness` takes the relabelling as an argument. This
is where one is found.

Brute force over every permutation is hopeless — two padded graphs of thirteen
interior vertices give `13!` candidates. The rewrites isolate rather than delete,
so most of those vertices carry no edges and any assignment among them does. Only
the live ones have to be matched, and after a reduction there are few: matching
them is a permutation of a short list, and the isolated ones are paired off in
order.

## Main definitions

* `liveInterior`, `deadInterior` — the interior vertices that carry an edge, and
  those that do not.
* `permOfFn?` — a permutation from a function, when it is injective.
* `searchWitness` — the relabelling, if one identifies the two graphs.

## Main results

* `beq_of_searchWitness` — what the search returns passes the comparison, which
  is what the witness theorem needs of it.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

/-! ## Live and dead vertices -/

/-- Whether an interior vertex carries any edge. -/
def interiorLive (g : ResGraph m n) (k : Fin g.numInterior) : Bool :=
  (List.finRange (m + n + g.numInterior)).any (fun w => g.adj (vertexOfInterior g k) w)

/-- The interior vertices that carry an edge. -/
def liveInterior (g : ResGraph m n) : List (Fin g.numInterior) :=
  (List.finRange g.numInterior).filter (interiorLive g)

/-- The interior vertices the rewrites have isolated. -/
def deadInterior (g : ResGraph m n) : List (Fin g.numInterior) :=
  (List.finRange g.numInterior).filter (fun k => !interiorLive g k)

/-! ## Building a permutation -/

/-- The function an association list describes, the identity off its domain. -/
def fnOfPairs {N : ℕ} (ps : List (Fin N × Fin N)) : Fin N → Fin N := fun i =>
  match ps.find? (fun p => p.1 = i) with
  | some p => p.2
  | none => i

/-- `ResGraph.beq` as a list traversal. It decides the same thing as the `decide`
    over `Fin _ × Fin _` that `beq` uses, and stops at the first pair that
    disagrees instead of building the whole product; on the graphs a reduction
    leaves, that is the difference between the search running and not. -/
def beqList (g h : ResGraph m n) : Bool :=
  if e : h.numInterior = g.numInterior then
    (List.finRange (m + n + g.numInterior)).all (fun i =>
      (List.finRange (m + n + g.numInterior)).all (fun j =>
        g.adj i j == h.adj (Fin.cast (by omega) i) (Fin.cast (by omega) j))) &&
      (List.finRange g.numInterior).all (fun i => g.phase i == h.phase (Fin.cast e.symm i))
  else false

theorem beq_of_beqList {g h : ResGraph m n} (hb : beqList g h = true) :
    ResGraph.beq g h = true := by
  rw [beqList] at hb
  split at hb
  · next e =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true .. ▸ hb
    rw [ResGraph.beq, dite_eq_left e]
    refine Bool.and_eq_true .. ▸ ⟨decide_eq_true ?_, decide_eq_true ?_⟩
    · intro i j
      have := (List.all_eq_true.1 h1) i (List.mem_finRange i)
      have := (List.all_eq_true.1 this) j (List.mem_finRange j)
      exact of_decide_eq_true (by simpa using this)
    · intro i
      have := (List.all_eq_true.1 h2) i (List.mem_finRange i)
      exact of_decide_eq_true (by simpa using this)
  · exact absurd hb (by simp)

/-- A candidate passes when it identifies the two graphs and is injective. Both
    halves are decidable, so the search runs. The comparison comes first because
    it stops at the first pair that disagrees, where the injectivity test always
    scans every pair. -/
def relabelOk (P₁ P₂ : ResGraph m n) (f : Fin P₁.numInterior → Fin P₁.numInterior) :
    Bool :=
  beqList (sPermuteFn P₁ f) P₂ && decide (Function.Injective f)

/-! ## The search -/

/-- How many live vertices the search will enumerate permutations of.
    `List.permutations` is built before anything consumes it, so the bound has
    to be on the input and not on the output: at eight the list is already forty
    thousand functions. Above the bound only the two cheap candidates below are
    tried, which costs completeness and not soundness. -/
def liveCap : ℕ := 5

/-- The candidates, cheapest first.

    The identity comes first: two reductions that agree on the nose need no
    relabelling at all, which is the common case when the two circuits are
    similar, since the rules fire in a deterministic order. Next is the
    order-preserving matching, which pairs the live vertices by position and the
    isolated ones after them. Only then are the permutations enumerated, and
    only below `liveCap` — without this the search declined outright on every
    graph a circuit of realistic size reduces to.

    Every candidate is checked by `relabelOk`, so adding candidates can only
    make the search succeed more often. -/
def relabelCandidates {N : ℕ} (L₁ L₂ D₁ D₂ : List (Fin N)) : List (Fin N → Fin N) :=
  if L₁.length = L₂.length ∧ D₁.length = D₂.length then
    id :: fnOfPairs (L₁.zip L₂ ++ D₁.zip D₂) ::
      (if L₂.length ≤ liveCap then
        L₂.permutations.map (fun L => fnOfPairs (L₁.zip L ++ D₁.zip D₂))
      else [])
  else []

/-- Search the candidates for one that identifies the two graphs. -/
def searchWitness (P₁ P₂ : ResGraph m n) :
    Option (Fin P₁.numInterior → Fin P₁.numInterior) :=
  if h : P₂.numInterior = P₁.numInterior then
    -- `sPermuteFn P₁ f` reads `P₁` at `f i` to fill position `i`, so `f` maps
    -- the result's positions — `P₂`'s — to `P₁`'s.
    (relabelCandidates ((liveInterior P₂).map (Fin.cast h)) (liveInterior P₁)
      ((deadInterior P₂).map (Fin.cast h)) (deadInterior P₁)).find?
        (relabelOk P₁ P₂)
  else none

/-- **What the search returns is injective and passes the comparison.** -/
theorem relabelOk_of_searchWitness {P₁ P₂ : ResGraph m n}
    {f : Fin P₁.numInterior → Fin P₁.numInterior} (h : searchWitness P₁ P₂ = some f) :
    relabelOk P₁ P₂ f = true := by
  rw [searchWitness] at h
  split at h
  · exact List.find?_some h
  · exact absurd h (by simp)

theorem injective_of_searchWitness {P₁ P₂ : ResGraph m n}
    {f : Fin P₁.numInterior → Fin P₁.numInterior} (h : searchWitness P₁ P₂ = some f) :
    Function.Injective f :=
  of_decide_eq_true (Bool.and_eq_true .. ▸ relabelOk_of_searchWitness h |>.2)

theorem beq_of_searchWitness {P₁ P₂ : ResGraph m n}
    {f : Fin P₁.numInterior → Fin P₁.numInterior} (h : searchWitness P₁ P₂ = some f) :
    ResGraph.beq (sPermuteFn P₁ f) P₂ = true :=
  beq_of_beqList (Bool.and_eq_true .. ▸ relabelOk_of_searchWitness h).1

end CatCrypt.Quantum.ZXGraph
