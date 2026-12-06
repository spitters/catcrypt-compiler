/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXExtractDefs
public import CatCrypt.Quantum.ZXIdFuseRes
public import CatCrypt.Quantum.RzQGates

/-!
# A frontier extractor

`ZXFront.extract` searches every circuit of at most `bound` gates, and
`Benchmark/ExtractLimit` shows what that costs. This extractor reads the
circuit off the graph instead, from the output side, the way
Duncan–Kissinger–Perdrix–van de Wetering do: each output's single interior
neighbour is that wire's *frontier* spider, and a step is one of five rewrites
on the frontier, each paid for by gates on the output wires:

* `unfuseR` removes a frontier spider whose only further neighbour is a single
  vertex, emitting `Rz` then `H` (`graphDenote_unfuse`);
* `zeroPhaseR` resets a frontier spider's residue, emitting `H · Rz · H`
  (`graphDenote_frontPhase`);
* `uncrossR` removes two joined frontier spiders at once, emitting `CZ` then
  `H` on both wires (`graphDenote_uncross`);
* `removeEdgeR` drops an edge between two frontier spiders, emitting
  `(H ⊗ H) · CZ · (H ⊗ H)` (`graphDenote_removeEdge`);
* `rowAddR` is the biadjacency row operation a `CNOT` performs
  (`graphDenote_rowAdd`); `ExtractGraph.gaussPassT` chooses the operations
  that reduce the frontier's biadjacency matrix to echelon form, after which
  some spider has a single further neighbour whenever the graph has a
  generalised flow.

It stops when every wire is `in — f — out` with `f` at residue `0` and
everything else isolated, which denotes the identity (`graphDenote_wires`).

The extractor is sound by construction: every step is a rewrite with a
denotation lemma, and it answers `none` rather than take a step it cannot
justify. That it succeeds on every graph with a generalised flow is a separate
statement.

The steps and the loop run on `ExtractGraph`, a residue graph whose adjacency
is a table and whose residues are an array, so that a rewrite updates the rows
it touches and a lookup reads one entry. The rewrites and the steps on
residue graphs are the statements the soundness proofs are about; the `_g`
and `_eq` lemmas say the array versions compute them, and `extractLoop_succ`
gives the loop's equation on graphs.

## Main definitions

* `frontOf` — a wire's frontier spider, when the output has exactly one.
* `unfuseR`, `uncrossR`, `rowAddR`, `removeEdgeR`, `zeroPhaseR` — the
  rewrites, on residues.
* `unfuseAt`, `wirePhaseAt`, `uncrossAt`, `cnotAt`, `frontEdgeAt` — the
  steps, on residue graphs.
* `ExtractGraph` — a residue graph with its adjacency table and residue array.
* `ExtractGraph.gaussPassT` — one elimination pass over the frontier rows.
* `ExtractGraph.extractStepT`, `extractStep` — one step, or `none`.
* `CnotChain` — a sequence of `cnotAt` steps, the shape a pass and a swap
  produce.
* `extractFrontier` — the loop, producing a circuit.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.QCircuit

variable {n : ℕ}

/-! ## The wire ends, on residue graphs -/

/-- The output vertex of wire `q`. -/
def outIdx (g : ResGraph n n) (q : Fin n) : Fin (n + n + g.numInterior) :=
  ⟨n + (n - 1 - q.val), by have := q.isLt; omega⟩

/-- The input vertex of wire `q`. -/
def inIdx (g : ResGraph n n) (q : Fin n) : Fin (n + n + g.numInterior) :=
  ⟨n - 1 - q.val, by have := q.isLt; omega⟩

/-- A wire's frontier spider: the output's single neighbour, when it has exactly
    one and it is interior. -/
def frontOf (g : ResGraph n n) (q : Fin n) : Option (Fin (n + n + g.numInterior)) :=
  match nbrList g (outIdx g q) with
  | [f] => if n + n ≤ f.val then some f else none
  | _ => none

/-- The single neighbour of `f` other than wire `q`'s output, when there is
    exactly one. -/
def otherNbr (g : ResGraph n n) (q : Fin n) (f : Fin (n + n + g.numInterior)) :
    Option (Fin (n + n + g.numInterior)) :=
  match (nbrList g f).filter (fun z => z != outIdx g q) with
  | [w] => some w
  | _ => none

/-! ## The two rewrites, on residues -/

/-- `unfuseAdj`, on a residue graph. -/
def unfuseAdjR (g : ResGraph n n) (q : Fin n) (f w : Fin (n + n + g.numInterior))
    (i j : Fin (n + n + g.numInterior)) : Bool :=
  if i = f ∨ j = f ∨ i = j then false
  else if (i = outIdx g q ∧ j = w) ∨ (i = w ∧ j = outIdx g q) then true
  else g.adj i j

lemma unfuseAdjR_symm (g : ResGraph n n) (q : Fin n) (f w i j : Fin (n + n + g.numInterior)) :
    unfuseAdjR g q f w i j = unfuseAdjR g q f w j i := by
  simp only [unfuseAdjR]
  by_cases h1 : i = f ∨ j = f ∨ i = j
  · rw [ite_eq_left h1, ite_eq_left (by tauto : j = f ∨ i = f ∨ j = i)]
  · rw [ite_eq_right h1, ite_eq_right (show ¬ (j = f ∨ i = f ∨ j = i) from fun h => h1 (by tauto))]
    by_cases h2 : (i = outIdx g q ∧ j = w) ∨ (i = w ∧ j = outIdx g q)
    · rw [ite_eq_left h2, ite_eq_left (by tauto : (j = outIdx g q ∧ i = w) ∨ (j = w ∧ i = outIdx g q))]
    · rw [ite_eq_right h2,
        ite_eq_right (show ¬ ((j = outIdx g q ∧ i = w) ∨ (j = w ∧ i = outIdx g q)) from
          fun h => h2 (by tauto)), g.adj_symm]

lemma unfuseAdjR_irrefl (g : ResGraph n n) (q : Fin n) (f w i : Fin (n + n + g.numInterior)) :
    unfuseAdjR g q f w i i = false := by
  simp only [unfuseAdjR]; simp

/-- Remove the frontier spider `f` of wire `q`, joining the output to `w`. -/
def unfuseR (g : ResGraph n n) (q : Fin n) (f w : Fin (n + n + g.numInterior)) :
    ResGraph n n where
  numInterior := g.numInterior
  phase := fun i => if n + n + i.val = f.val then 0 else g.phase i
  adj := unfuseAdjR g q f w
  adj_symm := unfuseAdjR_symm g q f w
  adj_irrefl := unfuseAdjR_irrefl g q f w

/-- `uncrossAdj`, on a residue graph. -/
def uncrossAdjR (g : ResGraph n n) (c t : Fin n) (fc ft wc wt : Fin (n + n + g.numInterior))
    (i j : Fin (n + n + g.numInterior)) : Bool :=
  if i = fc ∨ j = fc ∨ i = ft ∨ j = ft ∨ i = j then false
  else if (i = outIdx g c ∧ j = wc) ∨ (i = wc ∧ j = outIdx g c)
      ∨ (i = outIdx g t ∧ j = wt) ∨ (i = wt ∧ j = outIdx g t) then true
  else g.adj i j

lemma uncrossAdjR_symm (g : ResGraph n n) (c t : Fin n)
    (fc ft wc wt i j : Fin (n + n + g.numInterior)) :
    uncrossAdjR g c t fc ft wc wt i j = uncrossAdjR g c t fc ft wc wt j i := by
  simp only [uncrossAdjR]
  by_cases h1 : i = fc ∨ j = fc ∨ i = ft ∨ j = ft ∨ i = j
  · rw [ite_eq_left h1, ite_eq_left (by tauto : j = fc ∨ i = fc ∨ j = ft ∨ i = ft ∨ j = i)]
  · rw [ite_eq_right h1,
      ite_eq_right (show ¬ (j = fc ∨ i = fc ∨ j = ft ∨ i = ft ∨ j = i) from fun h => h1 (by tauto))]
    by_cases h2 : (i = outIdx g c ∧ j = wc) ∨ (i = wc ∧ j = outIdx g c)
        ∨ (i = outIdx g t ∧ j = wt) ∨ (i = wt ∧ j = outIdx g t)
    · rw [ite_eq_left h2, ite_eq_left (by tauto : (j = outIdx g c ∧ i = wc) ∨ (j = wc ∧ i = outIdx g c)
          ∨ (j = outIdx g t ∧ i = wt) ∨ (j = wt ∧ i = outIdx g t))]
    · rw [ite_eq_right h2,
        ite_eq_right (show ¬ ((j = outIdx g c ∧ i = wc) ∨ (j = wc ∧ i = outIdx g c)
            ∨ (j = outIdx g t ∧ i = wt) ∨ (j = wt ∧ i = outIdx g t)) from
          fun h => h2 (by tauto)), g.adj_symm]

lemma uncrossAdjR_irrefl (g : ResGraph n n) (c t : Fin n)
    (fc ft wc wt i : Fin (n + n + g.numInterior)) :
    uncrossAdjR g c t fc ft wc wt i i = false := by
  simp only [uncrossAdjR]; simp

/-- Remove the joined frontier spiders `fc` and `ft` of wires `c` and `t`. -/
def uncrossR (g : ResGraph n n) (c t : Fin n) (fc ft wc wt : Fin (n + n + g.numInterior)) :
    ResGraph n n where
  numInterior := g.numInterior
  phase := fun i => if n + n + i.val = fc.val ∨ n + n + i.val = ft.val then 0 else g.phase i
  adj := uncrossAdjR g c t fc ft wc wt
  adj_symm := uncrossAdjR_symm g c t fc ft wc wt
  adj_irrefl := uncrossAdjR_irrefl g c t fc ft wc wt

/-- Set the residue of the interior vertex at index `v` to `0`. The index is a
    number rather than a `Fin`, so a fold over a list of vertices keeps one
    accumulator type. -/
def zeroPhaseR (g : ResGraph n n) (v : ℕ) : ResGraph n n where
  numInterior := g.numInterior
  phase := fun i => if n + n + i.val = v then 0 else g.phase i
  adj := g.adj
  adj_symm := g.adj_symm
  adj_irrefl := g.adj_irrefl

/-! ## The CNOT step and the frontier edge

`rowAddR` is the biadjacency row operation of the DKPvdW extraction: a `CNOT`
with control `c` and target `t` on the outputs toggles `ft`'s edges to every
neighbour of `fc` other than `c`'s output, and adds `π` (residue `4`) to `ft`
when the two spiders were joined. `removeEdgeR` drops the edge between two
frontier spiders, which `(H ⊗ H) · CZ · (H ⊗ H)` on the two outputs pays for. -/

/-- `rowAddAdj`, on a residue graph. -/
def rowAddAdjR (g : ResGraph n n) (c : Fin n) (fc ft : Fin (n + n + g.numInterior))
    (i j : Fin (n + n + g.numInterior)) : Bool :=
  if i = j then false
  else if i = ft ∧ j ≠ outIdx g c ∧ j ≠ ft then g.adj i j != g.adj fc j
  else if j = ft ∧ i ≠ outIdx g c ∧ i ≠ ft then g.adj i j != g.adj fc i
  else g.adj i j

lemma rowAddAdjR_symm (g : ResGraph n n) (c : Fin n)
    (fc ft i j : Fin (n + n + g.numInterior)) :
    rowAddAdjR g c fc ft i j = rowAddAdjR g c fc ft j i := by
  simp only [rowAddAdjR]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    by_cases h1 : i = ft ∧ j ≠ outIdx g c ∧ j ≠ ft
    · rw [ite_eq_left h1,
        ite_eq_right (show ¬ (j = ft ∧ i ≠ outIdx g c ∧ i ≠ ft) from fun h => h.2.2 h1.1),
        ite_eq_left h1, g.adj_symm i j]
    · rw [ite_eq_right h1]
      by_cases h2 : j = ft ∧ i ≠ outIdx g c ∧ i ≠ ft
      · rw [ite_eq_left h2, ite_eq_left h2, g.adj_symm i j]
      · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h1, g.adj_symm i j]

lemma rowAddAdjR_irrefl (g : ResGraph n n) (c : Fin n)
    (fc ft i : Fin (n + n + g.numInterior)) :
    rowAddAdjR g c fc ft i i = false := by
  simp [rowAddAdjR]

/-- `rowAdd`, on a residue graph: the row operation a `CNOT` from `c` to `t`
    performs on the frontier spiders `fc` and `ft`. -/
def rowAddR (g : ResGraph n n) (c : Fin n) (fc ft : Fin (n + n + g.numInterior)) :
    ResGraph n n where
  numInterior := g.numInterior
  phase := fun i => if n + n + i.val = ft.val ∧ g.adj fc ft then g.phase i + 4 else g.phase i
  adj := rowAddAdjR g c fc ft
  adj_symm := rowAddAdjR_symm g c fc ft
  adj_irrefl := rowAddAdjR_irrefl g c fc ft

/-- `removeEdgeAdj`, on a residue graph. -/
def removeEdgeAdjR (g : ResGraph n n) (u v : Fin (n + n + g.numInterior))
    (i j : Fin (n + n + g.numInterior)) : Bool :=
  if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then false else g.adj i j

lemma removeEdgeAdjR_symm (g : ResGraph n n) (u v i j : Fin (n + n + g.numInterior)) :
    removeEdgeAdjR g u v i j = removeEdgeAdjR g u v j i := by
  simp only [removeEdgeAdjR]
  by_cases h : (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  · rw [ite_eq_left h, ite_eq_left (by tauto : (j = u ∧ i = v) ∨ (j = v ∧ i = u))]
  · rw [ite_eq_right h, ite_eq_right (show ¬ ((j = u ∧ i = v) ∨ (j = v ∧ i = u)) from fun h' => h (by tauto)),
      g.adj_symm]

lemma removeEdgeAdjR_irrefl (g : ResGraph n n) (u v i : Fin (n + n + g.numInterior)) :
    removeEdgeAdjR g u v i i = false := by
  simp only [removeEdgeAdjR]
  split_ifs <;> first | rfl | exact g.adj_irrefl i

/-- `removeEdge`, on a residue graph. -/
def removeEdgeR (g : ResGraph n n) (u v : Fin (n + n + g.numInterior)) : ResGraph n n where
  numInterior := g.numInterior
  phase := g.phase
  adj := removeEdgeAdjR g u v
  adj_symm := removeEdgeAdjR_symm g u v
  adj_irrefl := removeEdgeAdjR_irrefl g u v

/-! ## The gates a step emits

A frontier spider at residue `r` peels off as `Rz(r · π/4)` then `H`, the
matrix `H · Rz` that `graphDenote_append` names; `RzQGates.quarterGates` writes
the rotation as `Z`, `S` and `T`. Two joined spiders peel off as `crossGate`,
which is `CZ` followed by `H` on both wires. -/

/-- The gates for one frontier spider at residue `r`, in application order. -/
def peelGates (q : Fin n) (r : Fin 8) : List (Gate n) :=
  RzQGates.quarterGates q r.val ++ [Gate.H q]

/-- The gates for two joined frontier spiders, in application order. -/
def crossGates (c t : Fin n) : List (Gate n) :=
  [Gate.CZ c t, Gate.H t, Gate.H c]

/-! ## One step -/

/-- Try to remove wire `q`'s frontier spider. A spider whose further neighbour
    is an input is left for `wirePhaseAt`: removing it would join the output to
    the input by a Hadamard edge, which no terminal shape has. -/
def unfuseAt (g : ResGraph n n) (q : Fin n) : Option (List (Gate n) × ResGraph n n) := do
  let f ← frontOf g q
  let w ← otherNbr g q f
  if w = f ∨ w.val < n then none
  else some (peelGates q (residueAt g f), unfuseR g q f w)

/-- The gates for a wire `in — f — out` whose spider sits at residue `r`, in
    application order: the matrix `H · Rz · H` that the wire denotes. -/
def wireGates (q : Fin n) (r : Fin 8) : List (Gate n) :=
  Gate.H q :: RzQGates.quarterGates q r.val ++ [Gate.H q]

/-- Try to reset wire `q`'s frontier spider: when its residue is not `0`, emit
    `wireGates` and set the residue to `0`. The spider's other neighbours do not
    matter: its phase reaches the output through the one Hadamard edge as
    `H · Rz · H`. -/
def wirePhaseAt (g : ResGraph n n) (q : Fin n) : Option (List (Gate n) × ResGraph n n) := do
  let f ← frontOf g q
  if residueAt g f ≠ 0 then
    some (wireGates q (residueAt g f), zeroPhaseR g f.val)
  else none

/-- Try to remove the joined frontier spiders of wires `c` and `t`. Both must
    sit at residue `0`, be joined, and have exactly one further neighbour each,
    neither an input. -/
def uncrossAt (g : ResGraph n n) (c t : Fin n) : Option (List (Gate n) × ResGraph n n) := do
  if c = t then none
  else
    let fc ← frontOf g c
    let ft ← frontOf g t
    if fc = ft ∨ residueAt g fc ≠ 0 ∨ residueAt g ft ≠ 0 ∨ g.adj fc ft = false then none
    else
      match (nbrList g fc).filter (fun z => z != outIdx g c && z != ft),
          (nbrList g ft).filter (fun z => z != outIdx g t && z != fc) with
      | [wc], [wt] =>
        if wc = fc ∨ wc = ft ∨ wt = fc ∨ wt = ft ∨ wc.val < n ∨ wt.val < n then none
        else some (crossGates c t, uncrossR g c t fc ft wc wt)
      | _, _ => none

/-- Try `CNOT` with control `c` and target `t`: `c`'s frontier spider must sit
    at residue `0`. -/
def cnotAt (g : ResGraph n n) (c t : Fin n) : Option (List (Gate n) × ResGraph n n) := do
  if c = t then none
  else
    let fc ← frontOf g c
    let ft ← frontOf g t
    if fc = ft ∨ residueAt g fc ≠ 0 then none
    else some ([Gate.CNOT c t], rowAddR g c fc ft)

/-- The gates that remove an edge between two frontier spiders, in application
    order: `(H ⊗ H) · CZ · (H ⊗ H)`. -/
def edgeGates (c t : Fin n) : List (Gate n) :=
  [Gate.H c, Gate.H t, Gate.CZ c t, Gate.H c, Gate.H t]

/-- Try to remove the edge between the frontier spiders of `c` and `t`. -/
def frontEdgeAt (g : ResGraph n n) (c t : Fin n) : Option (List (Gate n) × ResGraph n n) := do
  if c = t then none
  else
    let fc ← frontOf g c
    let ft ← frontOf g t
    if fc = ft ∨ g.adj fc ft = false then none
    else some (edgeGates c t, removeEdgeR g fc ft)

/-! ## Gaussian elimination over the frontier

With no edge left between frontier spiders, the rows of the biadjacency matrix
between the frontier and its further neighbours are the wires. Reducing it to
row echelon form by `CNOT`s is what makes a row with a single `1` appear, and
that row's spider then unfuses. The pass, `ExtractGraph.gaussPassT`, runs on
the arrays. -/

/-- The further neighbours of wire `q`'s frontier spider, as indices. -/
def furtherNbrs (g : ResGraph n n) (q : Fin n) : List ℕ :=
  match frontOf g q with
  | some f => ((nbrList g f).filter (fun z => z != outIdx g q)).map Fin.val
  | none => []

/-! ## The extractor's representation

`ResGraph.adj` and `ResGraph.phase` are functions, and every rewrite defines
its own as a closure over the previous graph's, so a lookup after `k` rewrites
re-enters `k` closures. `ExtractGraph` carries the adjacency as a table and
the residues as an array, together with the graph the arrays describe; each
rewrite updates the rows it touches and reads everything else through the
table, and `ofGraph_g` says the two views agree. -/

/-- A residue graph read from arrays: `tab` has one row of
    `n + n + g.numInterior` entries per vertex, `phs` one residue per interior
    vertex, and `g` is the graph that reads its adjacency and residues from
    them. -/
structure ExtractGraph (n : ℕ) where
  /-- The graph the arrays describe. -/
  g : ResGraph n n
  /-- The adjacency, by vertex. -/
  tab : Array (Array Bool)
  /-- The residues, by interior index. -/
  phs : Array (Fin 8)
  /-- The graph reads its adjacency from the table. -/
  adj_eq : g.adj = adjOfTable (N := n + n + g.numInterior) tab
  /-- The graph reads its residues from the array. -/
  phase_eq : ∀ i, g.phase i = phs.getD i.val 0
  /-- One row per vertex. -/
  size_tab : tab.size = n + n + g.numInterior
  /-- One entry per vertex in each row. -/
  size_row : ∀ i, i < n + n + g.numInterior →
    (tab.getD i #[]).size = n + n + g.numInterior
  /-- One residue per interior vertex. -/
  size_phs : phs.size = g.numInterior

namespace ExtractGraph

/-! ### Array reads -/

lemma ofFn_getD {α : Type} {k : ℕ} (f : Fin k → α) {i : ℕ} (hi : i < k) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD_eq_getD_getElem?, hi]

lemma mapIdx_getD {α : Type} (f : ℕ → α → α) (a : Array α) {i : ℕ} (hi : i < a.size) (d : α) :
    (Array.mapIdx f a).getD i d = f i (a.getD i d) := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_mapIdx, Array.getElem?_eq_getElem hi]

lemma setIfInBounds_getD {α : Type} (a : Array α) (j k : ℕ) (b d : α) :
    (a.setIfInBounds j b).getD k d = if k = j ∧ j < a.size then b else a.getD k d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hk : j = k
  · subst hk
    by_cases hj : j < a.size
    · simp [hj]
    · simp [hj]
  · simp [hk, Ne.symm hk]

lemma replicate_getD {α : Type} (k : ℕ) (v : α) (i : ℕ) (d : α) :
    (Array.replicate k v).getD i d = if i < k then v else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split_ifs <;> rfl

/-- `row` with entry `j` set to `b`; `row` itself when it already reads `b`. -/
def setCell (row : Array Bool) (j : ℕ) (b : Bool) : Array Bool :=
  if row.getD j false = b then row else row.setIfInBounds j b

lemma size_setCell (row : Array Bool) (j : ℕ) (b : Bool) : (setCell row j b).size = row.size := by
  rw [setCell]; split_ifs <;> simp

lemma setCell_getD (row : Array Bool) {j : ℕ} (k : ℕ) (b : Bool) (hj : j < row.size) :
    (setCell row j b).getD k false = if k = j then b else row.getD k false := by
  by_cases h1 : row.getD j false = b
  · rw [setCell, ite_eq_left h1]
    by_cases h2 : k = j
    · rw [ite_eq_left h2, h2, h1]
    · rw [ite_eq_right h2]
  · rw [setCell, ite_eq_right h1, setIfInBounds_getD]
    by_cases h2 : k = j
    · rw [ite_eq_left ⟨h2, hj⟩, ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 h.1), ite_eq_right h2]

/-- Whether some entry among the first `k` of `row` is `true`. -/
def anyBelow (row : Array Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => row.getD k false || anyBelow row k

lemma anyBelow_eq_true (row : Array Bool) (k : ℕ) :
    anyBelow row k = true ↔ ∃ j, j < k ∧ row.getD j false = true := by
  induction k with
  | zero => simp [anyBelow]
  | succ k ih =>
    rw [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨j, hj, hr⟩)
      · exact ⟨k, Nat.lt_succ_self k, h⟩
      · exact ⟨j, Nat.lt_succ_of_lt hj, hr⟩
    · rintro ⟨j, hj, hr⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inr ⟨j, hj, hr⟩
      · exact Or.inl hr

/-- The indices from `k` on whose entry in `row` is `true`, ascending, as
    elements of `Fin V`. -/
def nbrsFrom {V : ℕ} (row : Array Bool) (k : ℕ) : List (Fin V) :=
  if h : k < V then
    if row.getD k false then ⟨k, h⟩ :: nbrsFrom row (k + 1) else nbrsFrom row (k + 1)
  else []
termination_by V - k

lemma mem_nbrsFrom {V : ℕ} (row : Array Bool) : ∀ (d k : ℕ), V - k = d → ∀ w : Fin V,
    (w ∈ nbrsFrom row k ↔ k ≤ w.val ∧ row.getD w.val false = true)
  | 0, k, hd, w => by
    rw [nbrsFrom, dite_eq_right (by omega)]
    have := w.isLt
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hk
    omega
  | d + 1, k, hd, w => by
    have hk : k < V := by omega
    rw [nbrsFrom, dite_eq_left hk]
    have ih := mem_nbrsFrom row d (k + 1) (by omega) w
    by_cases hr : row.getD k false = true
    · rw [ite_eq_left hr, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Nat.le_refl _, hr⟩
        · exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hw : w.val = k
        · exact Or.inl (Fin.ext hw)
        · exact Or.inr ⟨by omega, h2⟩
    · rw [ite_eq_right hr, ih]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_cases hw : w.val = k
        · rw [hw] at h2
          exact absurd h2 hr
        · omega

lemma pairwise_nbrsFrom {V : ℕ} (row : Array Bool) : ∀ (d k : ℕ), V - k = d →
    (nbrsFrom (V := V) row k).Pairwise (· < ·)
  | 0, k, hd => by
    rw [nbrsFrom, dite_eq_right (by omega)]
    exact List.Pairwise.nil
  | d + 1, k, hd => by
    have hk : k < V := by omega
    rw [nbrsFrom, dite_eq_left hk]
    have ih := pairwise_nbrsFrom (V := V) row d (k + 1) (by omega)
    split_ifs
    · refine List.pairwise_cons.2 ⟨fun w hw => ?_, ih⟩
      have := (mem_nbrsFrom (V := V) row d (k + 1) (by omega) w).1 hw
      show k < w.val
      omega
    · exact ih

variable {n : ℕ}

/-- Two residue graphs with the same interior count, residues and adjacency
    are equal. -/
lemma resGraph_mk_eq {N : ℕ} {p p' : Fin N → Fin 8}
    {a a' : Fin (n + n + N) → Fin (n + n + N) → Bool}
    {s : ∀ i j, a i j = a j i} {s' : ∀ i j, a' i j = a' j i}
    {r : ∀ i, a i i = false} {r' : ∀ i, a' i i = false}
    (hp : ∀ i, p i = p' i) (ha : ∀ i j, a i j = a' i j) :
    ResGraph.mk N p a s r = ResGraph.mk N p' a' s' r' := by
  have hp' : p = p' := funext hp
  have ha' : a = a' := funext fun i => funext (ha i)
  subst hp'; subst ha'; rfl

/-- Two `ExtractGraph`s with the same graph and arrays are equal. -/
lemma ext' {x y : ExtractGraph n} (hg : x.g = y.g) (ht : x.tab = y.tab) (hp : x.phs = y.phs) :
    x = y := by
  obtain ⟨g₁, t₁, p₁, _, _, _, _, _⟩ := x
  obtain ⟨g₂, t₂, p₂, _, _, _, _, _⟩ := y
  dsimp only at hg ht hp
  subst hg; subst ht; subst hp
  rfl

/-- A table entry, read as the graph's adjacency. -/
lemma tab_getD (x : ExtractGraph n) (i j : Fin (n + n + x.g.numInterior)) :
    (x.tab.getD i.val #[]).getD j.val false = x.g.adj i j := by
  rw [x.adj_eq]; rfl

/-! ### Neighbour lists from the table

`nbrList` filters `List.finRange` through the adjacency; on the arrays the
same list is a scan of the vertex's row. `frontOfT`, `otherNbrT` and
`furtherNbrsT` are `frontOf`, `otherNbr` and `furtherNbrs` over that scan. -/

/-- The neighbours of `v`, by a scan of its row. -/
def nbrsT (x : ExtractGraph n) (v : Fin (n + n + x.g.numInterior)) :
    List (Fin (n + n + x.g.numInterior)) :=
  nbrsFrom (x.tab.getD v.val #[]) 0

theorem nbrsT_eq (x : ExtractGraph n) (v : Fin (n + n + x.g.numInterior)) :
    nbrsT x v = nbrList x.g v := by
  have hm : ∀ w, w ∈ nbrsT x v ↔ w ∈ nbrList x.g v := fun w => by
    rw [nbrsT, mem_nbrsFrom _ _ 0 rfl, mem_nbrList, tab_getD]
    simp
  have h₁ := pairwise_nbrsFrom (V := n + n + x.g.numInterior) (x.tab.getD v.val #[]) _ 0 rfl
  have h₂ : (nbrList x.g v).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter (fun w => x.g.adj v w)
  exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => absurd hba (not_lt.2 (le_of_lt hab)))
    h₁ h₂ ((List.perm_ext_iff_of_nodup h₁.nodup h₂.nodup).2 hm)

theorem nbrsT_fun (x : ExtractGraph n) : nbrsT x = nbrList x.g := funext (nbrsT_eq x)

/-- `frontOf`, over the row scan. -/
def frontOfT (x : ExtractGraph n) (q : Fin n) : Option (Fin (n + n + x.g.numInterior)) :=
  match nbrsT x (outIdx x.g q) with
  | [f] => if n + n ≤ f.val then some f else none
  | _ => none

theorem frontOfT_eq (x : ExtractGraph n) (q : Fin n) : frontOfT x q = frontOf x.g q := by
  rw [frontOfT, frontOf, nbrsT_eq]
  rcases nbrList x.g (outIdx x.g q) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

theorem frontOfT_fun (x : ExtractGraph n) : frontOfT x = frontOf x.g := funext (frontOfT_eq x)

/-- `otherNbr`, over the row scan. -/
def otherNbrT (x : ExtractGraph n) (q : Fin n) (f : Fin (n + n + x.g.numInterior)) :
    Option (Fin (n + n + x.g.numInterior)) :=
  match (nbrsT x f).filter (fun z => z != outIdx x.g q) with
  | [w] => some w
  | _ => none

theorem otherNbrT_eq (x : ExtractGraph n) (q : Fin n) (f : Fin (n + n + x.g.numInterior)) :
    otherNbrT x q f = otherNbr x.g q f := by
  rw [otherNbrT, otherNbr, nbrsT_eq]
  rcases (nbrList x.g f).filter (fun z => z != outIdx x.g q) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

/-- `furtherNbrs`, over the row scan. -/
def furtherNbrsT (x : ExtractGraph n) (q : Fin n) : List ℕ :=
  match frontOfT x q with
  | some f => ((nbrsT x f).filter (fun z => z != outIdx x.g q)).map Fin.val
  | none => []

theorem furtherNbrsT_eq (x : ExtractGraph n) (q : Fin n) :
    furtherNbrsT x q = furtherNbrs x.g q := by
  rw [furtherNbrsT, furtherNbrs, frontOfT_eq]
  cases frontOf x.g q with
  | none => rfl
  | some f =>
    dsimp only
    rw [nbrsT_eq]

/-! ### Building the arrays -/

/-- A row of `adjTable`, at an index of its range. -/
lemma adjTable_getD (g : ResGraph n n) {i : ℕ} (hi : i < n + n + g.numInterior) :
    (adjTable g).getD i #[] = Array.ofFn (n := n + n + g.numInterior) fun j => g.adj ⟨i, hi⟩ j := by
  unfold adjTable
  exact ofFn_getD _ hi _

/-- The arrays of a residue graph. -/
def ofGraph (g : ResGraph n n) : ExtractGraph n where
  g := { numInterior := g.numInterior
         phase := fun i => (Array.ofFn g.phase).getD i.val 0
         adj := adjOfTable (N := n + n + g.numInterior) (adjTable g)
         adj_symm := (tabulate g).adj_symm
         adj_irrefl := (tabulate g).adj_irrefl }
  tab := adjTable g
  phs := Array.ofFn g.phase
  adj_eq := rfl
  phase_eq := fun _ => rfl
  size_tab := Array.size_ofFn
  size_row := fun i hi => by rw [adjTable_getD g hi]; exact Array.size_ofFn
  size_phs := Array.size_ofFn

/-- **Building the arrays changes nothing.** -/
theorem ofGraph_g (g : ResGraph n n) : (ofGraph g).g = g := by
  obtain ⟨N, ph, adj, hs, hi⟩ := g
  show ResGraph.mk N _ _ _ _ = ResGraph.mk N _ _ _ _
  exact resGraph_mk_eq (fun i => ofFn_getD ph i.isLt 0)
    (fun i j => adjOfTable_adjTable (ResGraph.mk N ph adj hs hi) i j)

/-- **The arrays of the graph an `ExtractGraph` describes are its own.** -/
theorem ofGraph_self (x : ExtractGraph n) : ofGraph x.g = x := by
  have ht : adjTable x.g = x.tab := by
    have hsz : (adjTable x.g).size = n + n + x.g.numInterior := by
      unfold adjTable; exact Array.size_ofFn
    refine Array.ext (by rw [hsz, x.size_tab]) fun i hi₁ hi₂ => ?_
    rw [hsz] at hi₁
    have hrow : x.tab[i] = x.tab.getD i #[] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi₂]; rfl
    have hl : (adjTable x.g)[i] =
        Array.ofFn (n := n + n + x.g.numInterior) fun j => x.g.adj ⟨i, hi₁⟩ j := by
      rw [← adjTable_getD x.g hi₁, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem]; rfl
    rw [hl, hrow]
    refine Array.ext (by rw [Array.size_ofFn, x.size_row i hi₁]) fun j hj₁ hj₂ => ?_
    rw [Array.size_ofFn] at hj₁
    rw [Array.getElem_ofFn, ← tab_getD x ⟨i, hi₁⟩ ⟨j, hj₁⟩, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hj₂]
    rfl
  have hp : Array.ofFn x.g.phase = x.phs := by
    refine Array.ext (by rw [Array.size_ofFn, x.size_phs]) fun i hi₁ hi₂ => ?_
    rw [Array.size_ofFn] at hi₁
    rw [Array.getElem_ofFn, x.phase_eq ⟨i, hi₁⟩, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi₂]
    rfl
  exact ext' (ofGraph_g x.g) ht hp

/-! ### The residue array under the rewrites -/

/-- `phs` with the residue of the interior vertex at index `v` set to `0`;
    unchanged when `v` is a boundary index. -/
def zeroPhs (n : ℕ) (phs : Array (Fin 8)) (v : ℕ) : Array (Fin 8) :=
  if n + n ≤ v then phs.setIfInBounds (v - (n + n)) 0 else phs

lemma size_zeroPhs (phs : Array (Fin 8)) (v : ℕ) : (zeroPhs n phs v).size = phs.size := by
  rw [zeroPhs]; split_ifs <;> simp

lemma zeroPhs_getD (phs : Array (Fin 8)) (v : ℕ) {i : ℕ} (hi : i < phs.size) :
    (zeroPhs n phs v).getD i 0 = if n + n + i = v then 0 else phs.getD i 0 := by
  rw [zeroPhs]
  by_cases hv : n + n ≤ v
  · rw [ite_eq_left hv, setIfInBounds_getD]
    by_cases h : n + n + i = v
    · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (by omega)), ite_eq_right h]
  · rw [ite_eq_right hv, ite_eq_right (fun h => hv (by omega))]

/-- `x.phs` with `4` added to the residue of `ft` when `fc` and `ft` are joined
    and `ft` is interior: the residue change of `rowAddR`. -/
def rowAddPhs (x : ExtractGraph n) (fc ft : Fin (n + n + x.g.numInterior)) : Array (Fin 8) :=
  if n + n ≤ ft.val ∧ x.g.adj fc ft = true then
    x.phs.setIfInBounds (ft.val - (n + n)) (x.phs.getD (ft.val - (n + n)) 0 + 4)
  else x.phs

lemma size_rowAddPhs (x : ExtractGraph n) (fc ft : Fin (n + n + x.g.numInterior)) :
    (rowAddPhs x fc ft).size = x.phs.size := by
  rw [rowAddPhs]; split_ifs <;> simp

lemma rowAddPhs_getD (x : ExtractGraph n) (fc ft : Fin (n + n + x.g.numInterior))
    (i : Fin x.g.numInterior) :
    (rowAddPhs x fc ft).getD i.val 0 =
      if n + n + i.val = ft.val ∧ x.g.adj fc ft = true then x.g.phase i + 4 else x.g.phase i := by
  rw [rowAddPhs]
  by_cases hc : n + n ≤ ft.val ∧ x.g.adj fc ft = true
  · rw [ite_eq_left hc, setIfInBounds_getD]
    by_cases h : n + n + i.val = ft.val ∧ x.g.adj fc ft = true
    · have hi : i.val = ft.val - (n + n) := by omega
      rw [ite_eq_left ⟨hi, by rw [x.size_phs]; omega⟩, ite_eq_left h, ← hi, x.phase_eq]
    · rw [ite_eq_right (fun h' => h ⟨by omega, hc.2⟩), ite_eq_right h, x.phase_eq]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc ⟨by omega, h.2⟩), x.phase_eq]

/-! ### The table under the rewrites

Each rewrite rebuilds the rows of the vertices it names by `Array.ofFn` over
the rewrite's adjacency, clears the rows of the vertices it isolates, and
updates every other row at the columns it touches. -/

/-- The table after `rowAddR`: row `ft` is rebuilt, and every other row is
    updated at column `ft`. -/
def rowAddTab (x : ExtractGraph n) (c : Fin n) (fc ft : Fin (n + n + x.g.numInterior)) :
    Array (Array Bool) :=
  Array.mapIdx (fun i row =>
    if h : i < n + n + x.g.numInterior then
      if i = ft.val then
        Array.ofFn (n := n + n + x.g.numInterior) fun j => rowAddAdjR x.g c fc ft ft j
      else setCell row ft.val (rowAddAdjR x.g c fc ft ⟨i, h⟩ ft)
    else row) x.tab

lemma size_rowAddTab (x : ExtractGraph n) (c : Fin n) (fc ft : Fin (n + n + x.g.numInterior)) :
    (rowAddTab x c fc ft).size = n + n + x.g.numInterior := by
  rw [rowAddTab, Array.size_mapIdx, x.size_tab]

lemma size_row_rowAddTab (x : ExtractGraph n) (c : Fin n)
    (fc ft : Fin (n + n + x.g.numInterior)) {i : ℕ} (hi : i < n + n + x.g.numInterior) :
    ((rowAddTab x c fc ft).getD i #[]).size = n + n + x.g.numInterior := by
  rw [rowAddTab, mapIdx_getD _ _ (by rw [x.size_tab]; exact hi), dite_eq_left hi]
  split_ifs
  · exact Array.size_ofFn
  · rw [size_setCell, x.size_row i hi]

lemma adjOfTable_rowAddTab (x : ExtractGraph n) (c : Fin n)
    (fc ft i j : Fin (n + n + x.g.numInterior)) :
    adjOfTable (rowAddTab x c fc ft) i j = rowAddAdjR x.g c fc ft i j := by
  show ((rowAddTab x c fc ft).getD i.val #[]).getD j.val false = _
  rw [rowAddTab, mapIdx_getD _ _ (by rw [x.size_tab]; exact i.isLt), dite_eq_left i.isLt]
  by_cases hi : i.val = ft.val
  · obtain rfl : i = ft := Fin.ext hi
    rw [ite_eq_left rfl, ofFn_getD _ j.isLt]
  · rw [ite_eq_right hi, setCell_getD _ _ _ (by rw [x.size_row i.val i.isLt]; exact ft.isLt)]
    by_cases hj : j.val = ft.val
    · obtain rfl : j = ft := Fin.ext hj
      rw [ite_eq_left rfl]
    · rw [ite_eq_right hj, tab_getD]
      have hi' : i ≠ ft := fun h => hi (congrArg Fin.val h)
      have hj' : j ≠ ft := fun h => hj (congrArg Fin.val h)
      rw [rowAddAdjR]
      by_cases hij : i = j
      · rw [ite_eq_left hij, hij, x.g.adj_irrefl]
      · rw [ite_eq_right hij, ite_eq_right (fun h => hi' h.1), ite_eq_right (fun h => hj' h.1)]

/-- The table after `removeEdgeR`: rows `u` and `v` lose each other's column. -/
def removeEdgeTab (x : ExtractGraph n) (u v : Fin (n + n + x.g.numInterior)) :
    Array (Array Bool) :=
  Array.mapIdx (fun i row =>
    if i = u.val then setCell row v.val false
    else if i = v.val then setCell row u.val false
    else row) x.tab

lemma size_removeEdgeTab (x : ExtractGraph n) (u v : Fin (n + n + x.g.numInterior)) :
    (removeEdgeTab x u v).size = n + n + x.g.numInterior := by
  rw [removeEdgeTab, Array.size_mapIdx, x.size_tab]

lemma size_row_removeEdgeTab (x : ExtractGraph n) (u v : Fin (n + n + x.g.numInterior))
    {i : ℕ} (hi : i < n + n + x.g.numInterior) :
    ((removeEdgeTab x u v).getD i #[]).size = n + n + x.g.numInterior := by
  rw [removeEdgeTab, mapIdx_getD _ _ (by rw [x.size_tab]; exact hi)]
  split_ifs <;> simp only [size_setCell, x.size_row i hi]

lemma adjOfTable_removeEdgeTab (x : ExtractGraph n)
    (u v i j : Fin (n + n + x.g.numInterior)) :
    adjOfTable (removeEdgeTab x u v) i j = removeEdgeAdjR x.g u v i j := by
  show ((removeEdgeTab x u v).getD i.val #[]).getD j.val false = _
  rw [removeEdgeTab, mapIdx_getD _ _ (by rw [x.size_tab]; exact i.isLt)]
  simp only [removeEdgeAdjR]
  by_cases hiu : i.val = u.val
  · obtain rfl : i = u := Fin.ext hiu
    rw [ite_eq_left rfl, setCell_getD _ _ _ (by rw [x.size_row i.val i.isLt]; exact v.isLt)]
    by_cases hjv : j.val = v.val
    · obtain rfl : j = v := Fin.ext hjv
      rw [ite_eq_left rfl, ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
    · have hjv' : j ≠ v := fun h => hjv (congrArg Fin.val h)
      rw [ite_eq_right hjv, tab_getD, ite_eq_right]
      rintro (⟨-, h⟩ | ⟨h1, h2⟩)
      · exact hjv' h
      · exact hjv' (h2.trans h1)
  · have hiu' : i ≠ u := fun h => hiu (congrArg Fin.val h)
    rw [ite_eq_right hiu]
    by_cases hiv : i.val = v.val
    · obtain rfl : i = v := Fin.ext hiv
      rw [ite_eq_left rfl, setCell_getD _ _ _ (by rw [x.size_row i.val i.isLt]; exact u.isLt)]
      by_cases hju : j.val = u.val
      · obtain rfl : j = u := Fin.ext hju
        rw [ite_eq_left rfl, ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
      · have hju' : j ≠ u := fun h => hju (congrArg Fin.val h)
        rw [ite_eq_right hju, tab_getD, ite_eq_right]
        rintro (⟨h1, -⟩ | ⟨-, h2⟩)
        · exact hiu' h1
        · exact hju' h2
    · have hiv' : i ≠ v := fun h => hiv (congrArg Fin.val h)
      rw [ite_eq_right hiv, tab_getD, ite_eq_right]
      rintro (⟨h1, -⟩ | ⟨h1, -⟩)
      · exact hiu' h1
      · exact hiv' h1

/-- The table after `unfuseR`: row `f` is cleared, the rows of wire `q`'s
    output and of `w` are rebuilt, and every other row loses column `f`. -/
def unfuseTab (x : ExtractGraph n) (q : Fin n) (f w : Fin (n + n + x.g.numInterior)) :
    Array (Array Bool) :=
  Array.mapIdx (fun i row =>
    if h : i < n + n + x.g.numInterior then
      if i = f.val then Array.replicate (n + n + x.g.numInterior) false
      else if i = (outIdx x.g q).val ∨ i = w.val then
        Array.ofFn (n := n + n + x.g.numInterior) fun j => unfuseAdjR x.g q f w ⟨i, h⟩ j
      else setCell row f.val false
    else row) x.tab

lemma size_unfuseTab (x : ExtractGraph n) (q : Fin n) (f w : Fin (n + n + x.g.numInterior)) :
    (unfuseTab x q f w).size = n + n + x.g.numInterior := by
  rw [unfuseTab, Array.size_mapIdx, x.size_tab]

lemma size_row_unfuseTab (x : ExtractGraph n) (q : Fin n)
    (f w : Fin (n + n + x.g.numInterior)) {i : ℕ} (hi : i < n + n + x.g.numInterior) :
    ((unfuseTab x q f w).getD i #[]).size = n + n + x.g.numInterior := by
  rw [unfuseTab, mapIdx_getD _ _ (by rw [x.size_tab]; exact hi), dite_eq_left hi]
  split_ifs
  · exact Array.size_replicate
  · exact Array.size_ofFn
  · rw [size_setCell, x.size_row i hi]

lemma adjOfTable_unfuseTab (x : ExtractGraph n) (q : Fin n)
    (f w i j : Fin (n + n + x.g.numInterior)) :
    adjOfTable (unfuseTab x q f w) i j = unfuseAdjR x.g q f w i j := by
  show ((unfuseTab x q f w).getD i.val #[]).getD j.val false = _
  rw [unfuseTab, mapIdx_getD _ _ (by rw [x.size_tab]; exact i.isLt), dite_eq_left i.isLt]
  by_cases hif : i.val = f.val
  · obtain rfl : i = f := Fin.ext hif
    rw [ite_eq_left rfl, replicate_getD, ite_eq_left j.isLt, unfuseAdjR, ite_eq_left (Or.inl rfl)]
  · have hif' : i ≠ f := fun h => hif (congrArg Fin.val h)
    rw [ite_eq_right hif]
    by_cases hiow : i.val = (outIdx x.g q).val ∨ i.val = w.val
    · rw [ite_eq_left hiow, ofFn_getD _ j.isLt]
    · rw [ite_eq_right hiow, setCell_getD _ _ _ (by rw [x.size_row i.val i.isLt]; exact f.isLt),
        unfuseAdjR]
      by_cases hjf : j.val = f.val
      · obtain rfl : j = f := Fin.ext hjf
        rw [ite_eq_left rfl, ite_eq_left (Or.inr (Or.inl rfl))]
      · have hjf' : j ≠ f := fun h => hjf (congrArg Fin.val h)
        rw [ite_eq_right hjf, tab_getD]
        by_cases hij : i = j
        · rw [ite_eq_left (Or.inr (Or.inr hij)), hij, x.g.adj_irrefl]
        · rw [ite_eq_right (fun h => h.elim hif' (fun h => h.elim hjf' hij)), ite_eq_right]
          rintro (⟨h1, -⟩ | ⟨h1, -⟩)
          · exact hiow (Or.inl (congrArg Fin.val h1))
          · exact hiow (Or.inr (congrArg Fin.val h1))

/-- The table after `uncrossR`: rows `fc` and `ft` are cleared, the rows of the
    two outputs and of `wc` and `wt` are rebuilt, and every other row loses
    columns `fc` and `ft`. -/
def uncrossTab (x : ExtractGraph n) (c t : Fin n)
    (fc ft wc wt : Fin (n + n + x.g.numInterior)) : Array (Array Bool) :=
  Array.mapIdx (fun i row =>
    if h : i < n + n + x.g.numInterior then
      if i = fc.val ∨ i = ft.val then Array.replicate (n + n + x.g.numInterior) false
      else if i = (outIdx x.g c).val ∨ i = wc.val ∨ i = (outIdx x.g t).val ∨ i = wt.val then
        Array.ofFn (n := n + n + x.g.numInterior) fun j =>
          uncrossAdjR x.g c t fc ft wc wt ⟨i, h⟩ j
      else setCell (setCell row fc.val false) ft.val false
    else row) x.tab

lemma size_uncrossTab (x : ExtractGraph n) (c t : Fin n)
    (fc ft wc wt : Fin (n + n + x.g.numInterior)) :
    (uncrossTab x c t fc ft wc wt).size = n + n + x.g.numInterior := by
  rw [uncrossTab, Array.size_mapIdx, x.size_tab]

lemma size_row_uncrossTab (x : ExtractGraph n) (c t : Fin n)
    (fc ft wc wt : Fin (n + n + x.g.numInterior)) {i : ℕ} (hi : i < n + n + x.g.numInterior) :
    ((uncrossTab x c t fc ft wc wt).getD i #[]).size = n + n + x.g.numInterior := by
  rw [uncrossTab, mapIdx_getD _ _ (by rw [x.size_tab]; exact hi), dite_eq_left hi]
  split_ifs
  · exact Array.size_replicate
  · exact Array.size_ofFn
  · rw [size_setCell, size_setCell, x.size_row i hi]

lemma adjOfTable_uncrossTab (x : ExtractGraph n) (c t : Fin n)
    (fc ft wc wt i j : Fin (n + n + x.g.numInterior)) :
    adjOfTable (uncrossTab x c t fc ft wc wt) i j = uncrossAdjR x.g c t fc ft wc wt i j := by
  show ((uncrossTab x c t fc ft wc wt).getD i.val #[]).getD j.val false = _
  rw [uncrossTab, mapIdx_getD _ _ (by rw [x.size_tab]; exact i.isLt), dite_eq_left i.isLt]
  by_cases hif : i.val = fc.val ∨ i.val = ft.val
  · rw [ite_eq_left hif, replicate_getD, ite_eq_left j.isLt, uncrossAdjR]
    rcases hif with hif | hif
    · rw [ite_eq_left (Or.inl (Fin.ext hif))]
    · rw [ite_eq_left (Or.inr (Or.inr (Or.inl (Fin.ext hif))))]
  · have hifc : i ≠ fc := fun h => hif (Or.inl (congrArg Fin.val h))
    have hift : i ≠ ft := fun h => hif (Or.inr (congrArg Fin.val h))
    rw [ite_eq_right hif]
    by_cases hiow : i.val = (outIdx x.g c).val ∨ i.val = wc.val ∨ i.val = (outIdx x.g t).val
        ∨ i.val = wt.val
    · rw [ite_eq_left hiow, ofFn_getD _ j.isLt]
    · have hrow : (x.tab.getD i.val #[]).size = n + n + x.g.numInterior := x.size_row i.val i.isLt
      rw [ite_eq_right hiow, setCell_getD _ _ _ (by rw [size_setCell, hrow]; exact ft.isLt),
        setCell_getD _ _ _ (by rw [hrow]; exact fc.isLt), uncrossAdjR]
      by_cases hjt : j.val = ft.val
      · obtain rfl : j = ft := Fin.ext hjt
        rw [ite_eq_left rfl, ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
      · have hjt' : j ≠ ft := fun h => hjt (congrArg Fin.val h)
        rw [ite_eq_right hjt]
        by_cases hjc : j.val = fc.val
        · obtain rfl : j = fc := Fin.ext hjc
          rw [ite_eq_left rfl, ite_eq_left (Or.inr (Or.inl rfl))]
        · have hjc' : j ≠ fc := fun h => hjc (congrArg Fin.val h)
          rw [ite_eq_right hjc, tab_getD]
          by_cases hij : i = j
          · rw [ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hij)))), hij, x.g.adj_irrefl]
          · rw [ite_eq_right (fun h => h.elim hifc (fun h => h.elim hjc'
                (fun h => h.elim hift (fun h => h.elim hjt' hij)))), ite_eq_right]
            rintro (⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩)
            · exact hiow (Or.inl (congrArg Fin.val h1))
            · exact hiow (Or.inr (Or.inl (congrArg Fin.val h1)))
            · exact hiow (Or.inr (Or.inr (Or.inl (congrArg Fin.val h1))))
            · exact hiow (Or.inr (Or.inr (Or.inr (congrArg Fin.val h1))))

/-! ### The rewrites on the arrays

Each is the residue rewrite with its adjacency read from the updated table and
its residues from the updated array; the `_g` lemma says the graph it describes
is the rewrite's. -/

/-- `zeroPhaseR`, on the arrays. -/
def zeroPhaseT (x : ExtractGraph n) (v : ℕ) : ExtractGraph n where
  g := { numInterior := x.g.numInterior
         phase := fun i => (zeroPhs n x.phs v).getD i.val 0
         adj := x.g.adj
         adj_symm := x.g.adj_symm
         adj_irrefl := x.g.adj_irrefl }
  tab := x.tab
  phs := zeroPhs n x.phs v
  adj_eq := x.adj_eq
  phase_eq := fun _ => rfl
  size_tab := x.size_tab
  size_row := x.size_row
  size_phs := by rw [size_zeroPhs, x.size_phs]

theorem zeroPhaseT_g (x : ExtractGraph n) (v : ℕ) : (zeroPhaseT x v).g = zeroPhaseR x.g v :=
  resGraph_mk_eq (fun i => by
      rw [zeroPhs_getD _ _ (by rw [x.size_phs]; exact i.isLt), x.phase_eq])
    (fun _ _ => rfl)

/-- `rowAddR`, on the arrays. -/
def rowAddT (x : ExtractGraph n) (c : Fin n) (fc ft : Fin (n + n + x.g.numInterior)) :
    ExtractGraph n where
  g := { numInterior := x.g.numInterior
         phase := fun i => (rowAddPhs x fc ft).getD i.val 0
         adj := adjOfTable (N := n + n + x.g.numInterior) (rowAddTab x c fc ft)
         adj_symm := fun i j => by
           rw [adjOfTable_rowAddTab, adjOfTable_rowAddTab]; exact rowAddAdjR_symm x.g c fc ft i j
         adj_irrefl := fun i => by
           rw [adjOfTable_rowAddTab]; exact rowAddAdjR_irrefl x.g c fc ft i }
  tab := rowAddTab x c fc ft
  phs := rowAddPhs x fc ft
  adj_eq := rfl
  phase_eq := fun _ => rfl
  size_tab := size_rowAddTab x c fc ft
  size_row := fun _ hi => size_row_rowAddTab x c fc ft hi
  size_phs := by rw [size_rowAddPhs, x.size_phs]

theorem rowAddT_g (x : ExtractGraph n) (c : Fin n) (fc ft : Fin (n + n + x.g.numInterior)) :
    (rowAddT x c fc ft).g = rowAddR x.g c fc ft :=
  resGraph_mk_eq (fun i => rowAddPhs_getD x fc ft i) (fun i j => adjOfTable_rowAddTab x c fc ft i j)

/-- `removeEdgeR`, on the arrays. -/
def removeEdgeT (x : ExtractGraph n) (u v : Fin (n + n + x.g.numInterior)) : ExtractGraph n where
  g := { numInterior := x.g.numInterior
         phase := x.g.phase
         adj := adjOfTable (N := n + n + x.g.numInterior) (removeEdgeTab x u v)
         adj_symm := fun i j => by
           rw [adjOfTable_removeEdgeTab, adjOfTable_removeEdgeTab]
           exact removeEdgeAdjR_symm x.g u v i j
         adj_irrefl := fun i => by
           rw [adjOfTable_removeEdgeTab]; exact removeEdgeAdjR_irrefl x.g u v i }
  tab := removeEdgeTab x u v
  phs := x.phs
  adj_eq := rfl
  phase_eq := x.phase_eq
  size_tab := size_removeEdgeTab x u v
  size_row := fun _ hi => size_row_removeEdgeTab x u v hi
  size_phs := x.size_phs

theorem removeEdgeT_g (x : ExtractGraph n) (u v : Fin (n + n + x.g.numInterior)) :
    (removeEdgeT x u v).g = removeEdgeR x.g u v :=
  resGraph_mk_eq (fun _ => rfl) (fun i j => adjOfTable_removeEdgeTab x u v i j)

/-- `unfuseR`, on the arrays. -/
def unfuseT (x : ExtractGraph n) (q : Fin n) (f w : Fin (n + n + x.g.numInterior)) :
    ExtractGraph n where
  g := { numInterior := x.g.numInterior
         phase := fun i => (zeroPhs n x.phs f.val).getD i.val 0
         adj := adjOfTable (N := n + n + x.g.numInterior) (unfuseTab x q f w)
         adj_symm := fun i j => by
           rw [adjOfTable_unfuseTab, adjOfTable_unfuseTab]; exact unfuseAdjR_symm x.g q f w i j
         adj_irrefl := fun i => by
           rw [adjOfTable_unfuseTab]; exact unfuseAdjR_irrefl x.g q f w i }
  tab := unfuseTab x q f w
  phs := zeroPhs n x.phs f.val
  adj_eq := rfl
  phase_eq := fun _ => rfl
  size_tab := size_unfuseTab x q f w
  size_row := fun _ hi => size_row_unfuseTab x q f w hi
  size_phs := by rw [size_zeroPhs, x.size_phs]

theorem unfuseT_g (x : ExtractGraph n) (q : Fin n) (f w : Fin (n + n + x.g.numInterior)) :
    (unfuseT x q f w).g = unfuseR x.g q f w :=
  resGraph_mk_eq (fun i => by
      rw [zeroPhs_getD _ _ (by rw [x.size_phs]; exact i.isLt), x.phase_eq])
    (fun i j => adjOfTable_unfuseTab x q f w i j)

/-- `uncrossR`, on the arrays. -/
def uncrossT (x : ExtractGraph n) (c t : Fin n) (fc ft wc wt : Fin (n + n + x.g.numInterior)) :
    ExtractGraph n where
  g := { numInterior := x.g.numInterior
         phase := fun i => (zeroPhs n (zeroPhs n x.phs fc.val) ft.val).getD i.val 0
         adj := adjOfTable (N := n + n + x.g.numInterior) (uncrossTab x c t fc ft wc wt)
         adj_symm := fun i j => by
           rw [adjOfTable_uncrossTab, adjOfTable_uncrossTab]
           exact uncrossAdjR_symm x.g c t fc ft wc wt i j
         adj_irrefl := fun i => by
           rw [adjOfTable_uncrossTab]; exact uncrossAdjR_irrefl x.g c t fc ft wc wt i }
  tab := uncrossTab x c t fc ft wc wt
  phs := zeroPhs n (zeroPhs n x.phs fc.val) ft.val
  adj_eq := rfl
  phase_eq := fun _ => rfl
  size_tab := size_uncrossTab x c t fc ft wc wt
  size_row := fun _ hi => size_row_uncrossTab x c t fc ft wc wt hi
  size_phs := by rw [size_zeroPhs, size_zeroPhs, x.size_phs]

theorem uncrossT_g (x : ExtractGraph n) (c t : Fin n)
    (fc ft wc wt : Fin (n + n + x.g.numInterior)) :
    (uncrossT x c t fc ft wc wt).g = uncrossR x.g c t fc ft wc wt :=
  resGraph_mk_eq (fun i => by
      have hi : i.val < (zeroPhs n x.phs fc.val).size := by
        rw [size_zeroPhs, x.size_phs]; exact i.isLt
      rw [zeroPhs_getD _ _ hi, zeroPhs_getD _ _ (by rw [x.size_phs]; exact i.isLt), x.phase_eq]
      by_cases ht : n + n + i.val = ft.val
      · rw [ite_eq_left ht, ite_eq_left (Or.inr ht)]
      · rw [ite_eq_right ht]
        by_cases hc : n + n + i.val = fc.val
        · rw [ite_eq_left hc, ite_eq_left (Or.inl hc)]
        · rw [ite_eq_right hc, ite_eq_right (fun h => h.elim hc ht)])
    (fun i j => adjOfTable_uncrossTab x c t fc ft wc wt i j)

/-! ### The steps on the arrays

Each step is the residue step with its rewrite taken on the arrays; the
frontier spiders are read from `fronts`, the array `frontArr` fills with
`frontOf`, so that a pass over every wire or pair of wires does not rescan the
output rows. The `_eq` lemmas say a step that answers is the residue step
answering the same gates and the graph the answer describes. -/

/-- The frontier spider of every wire. -/
def frontArr (x : ExtractGraph n) : Array (Option (Fin (n + n + x.g.numInterior))) :=
  Array.ofFn fun q : Fin n => frontOfT x q

lemma frontArr_getD (x : ExtractGraph n) (q : Fin n) :
    (frontArr x).getD q.val none = frontOf x.g q :=
  (ofFn_getD _ q.isLt none).trans (frontOfT_eq x q)

/-- The reading of `fronts` that every step uses. -/
def FrontsOf (x : ExtractGraph n) (fronts : Array (Option (Fin (n + n + x.g.numInterior)))) :
    Prop :=
  ∀ q : Fin n, fronts.getD q.val none = frontOf x.g q

lemma frontsOf_frontArr (x : ExtractGraph n) : FrontsOf x (frontArr x) := frontArr_getD x

/-- `unfuseAt`, on the arrays. -/
def unfuseAtT (x : ExtractGraph n) (fronts : Array (Option (Fin (n + n + x.g.numInterior))))
    (q : Fin n) : Option (List (Gate n) × ExtractGraph n) := do
  let f ← fronts.getD q.val none
  let w ← otherNbrT x q f
  if w = f ∨ w.val < n then none
  else some (peelGates q (residueAt x.g f), unfuseT x q f w)

theorem unfuseAtT_eq {x x' : ExtractGraph n}
    {fronts : Array (Option (Fin (n + n + x.g.numInterior)))} (hf : FrontsOf x fronts)
    {q : Fin n} {gs : List (Gate n)} (h : unfuseAtT x fronts q = some (gs, x')) :
    unfuseAt x.g q = some (gs, x'.g) := by
  simp only [unfuseAtT, unfuseAt, bind, Option.bind_eq_some_iff, hf q, otherNbrT_eq] at h ⊢
  obtain ⟨f, hf', w, hw, h⟩ := h
  refine ⟨f, hf', w, hw, ?_⟩
  split at h
  · exact absurd h (by simp)
  · rename_i hne
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [ite_eq_right hne, unfuseT_g]

/-- `wirePhaseAt`, on the arrays. -/
def wirePhaseAtT (x : ExtractGraph n) (fronts : Array (Option (Fin (n + n + x.g.numInterior))))
    (q : Fin n) : Option (List (Gate n) × ExtractGraph n) := do
  let f ← fronts.getD q.val none
  if residueAt x.g f ≠ 0 then
    some (wireGates q (residueAt x.g f), zeroPhaseT x f.val)
  else none

theorem wirePhaseAtT_eq {x x' : ExtractGraph n}
    {fronts : Array (Option (Fin (n + n + x.g.numInterior)))} (hf : FrontsOf x fronts)
    {q : Fin n} {gs : List (Gate n)} (h : wirePhaseAtT x fronts q = some (gs, x')) :
    wirePhaseAt x.g q = some (gs, x'.g) := by
  simp only [wirePhaseAtT, wirePhaseAt, bind, Option.bind_eq_some_iff, hf q] at h ⊢
  obtain ⟨f, hf', h⟩ := h
  refine ⟨f, hf', ?_⟩
  split at h
  · rename_i hne
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rw [ite_eq_left hne, zeroPhaseT_g]
  · exact absurd h (by simp)

/-- `uncrossAt`, on the arrays. -/
def uncrossAtT (x : ExtractGraph n) (fronts : Array (Option (Fin (n + n + x.g.numInterior))))
    (c t : Fin n) : Option (List (Gate n) × ExtractGraph n) := do
  if c = t then none
  else
    let fc ← fronts.getD c.val none
    let ft ← fronts.getD t.val none
    if fc = ft ∨ residueAt x.g fc ≠ 0 ∨ residueAt x.g ft ≠ 0 ∨ x.g.adj fc ft = false then none
    else
      match (nbrsT x fc).filter (fun z => z != outIdx x.g c && z != ft),
          (nbrsT x ft).filter (fun z => z != outIdx x.g t && z != fc) with
      | [wc], [wt] =>
        if wc = fc ∨ wc = ft ∨ wt = fc ∨ wt = ft ∨ wc.val < n ∨ wt.val < n then none
        else some (crossGates c t, uncrossT x c t fc ft wc wt)
      | _, _ => none

theorem uncrossAtT_eq {x x' : ExtractGraph n}
    {fronts : Array (Option (Fin (n + n + x.g.numInterior)))} (hf : FrontsOf x fronts)
    {c t : Fin n} {gs : List (Gate n)} (h : uncrossAtT x fronts c t = some (gs, x')) :
    uncrossAt x.g c t = some (gs, x'.g) := by
  by_cases hct : c = t
  · simp [uncrossAtT, hct] at h
  · simp only [uncrossAtT, uncrossAt, ite_eq_right hct, bind, Option.bind_eq_some_iff, hf c, hf t,
      nbrsT_eq] at h ⊢
    obtain ⟨fc, hfc, ft, hft, h⟩ := h
    refine ⟨fc, hfc, ft, hft, ?_⟩
    split at h
    · exact absurd h (by simp)
    · rename_i hne1
      rw [ite_eq_right hne1]
      split at h
      · rename_i wc wt hlc hlt
        rw [hlc, hlt]
        split at h
        · exact absurd h (by simp)
        · rename_i hne2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          dsimp only
          rw [ite_eq_right hne2, uncrossT_g]
      · exact absurd h (by simp)

/-- `cnotAt`, on the arrays. The frontier spiders are read from the graph,
    since the pass that emits `CNOT`s takes several steps on one reading of
    `fronts`. -/
def cnotAtT (x : ExtractGraph n) (c t : Fin n) : Option (List (Gate n) × ExtractGraph n) := do
  if c = t then none
  else
    let fc ← frontOfT x c
    let ft ← frontOfT x t
    if fc = ft ∨ residueAt x.g fc ≠ 0 then none
    else some ([Gate.CNOT c t], rowAddT x c fc ft)

theorem cnotAtT_eq {x x' : ExtractGraph n} {c t : Fin n} {gs : List (Gate n)}
    (h : cnotAtT x c t = some (gs, x')) : cnotAt x.g c t = some (gs, x'.g) := by
  by_cases hct : c = t
  · simp [cnotAtT, hct] at h
  · simp only [cnotAtT, cnotAt, ite_eq_right hct, bind, Option.bind_eq_some_iff, frontOfT_eq] at h ⊢
    obtain ⟨fc, hfc, ft, hft, h⟩ := h
    refine ⟨fc, hfc, ft, hft, ?_⟩
    split at h
    · exact absurd h (by simp)
    · rename_i hne
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [ite_eq_right hne, rowAddT_g]

/-- `frontEdgeAt`, on the arrays. -/
def frontEdgeAtT (x : ExtractGraph n) (fronts : Array (Option (Fin (n + n + x.g.numInterior))))
    (c t : Fin n) : Option (List (Gate n) × ExtractGraph n) := do
  if c = t then none
  else
    let fc ← fronts.getD c.val none
    let ft ← fronts.getD t.val none
    if fc = ft ∨ x.g.adj fc ft = false then none
    else some (edgeGates c t, removeEdgeT x fc ft)

theorem frontEdgeAtT_eq {x x' : ExtractGraph n}
    {fronts : Array (Option (Fin (n + n + x.g.numInterior)))} (hf : FrontsOf x fronts)
    {c t : Fin n} {gs : List (Gate n)} (h : frontEdgeAtT x fronts c t = some (gs, x')) :
    frontEdgeAt x.g c t = some (gs, x'.g) := by
  by_cases hct : c = t
  · simp [frontEdgeAtT, hct] at h
  · simp only [frontEdgeAtT, frontEdgeAt, ite_eq_right hct, bind, Option.bind_eq_some_iff, hf c, hf t]
      at h ⊢
    obtain ⟨fc, hfc, ft, hft, h⟩ := h
    refine ⟨fc, hfc, ft, hft, ?_⟩
    split at h
    · exact absurd h (by simp)
    · rename_i hne
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [ite_eq_right hne, removeEdgeT_g]

end ExtractGraph

/-! ## Sequences of `CNOT` steps

The elimination pass and the swap emit `CNOT`s alone, each by a `cnotAt` step
on the graph in front of it. `CnotChain` records such a sequence, with the
gates concatenated latest first, which is the shape the fold accumulators
produce. -/

/-- `gs` is the concatenation, latest first, of the gates of a sequence of
    `cnotAt` steps from `g` to `g'`. -/
inductive CnotChain : ResGraph n n → List (Gate n) → ResGraph n n → Prop
  | nil (g : ResGraph n n) : CnotChain g [] g
  | cons {g g₁ g₂ : ResGraph n n} {c t : Fin n} {gs₁ gs₂ : List (Gate n)} :
      cnotAt g c t = some (gs₁, g₁) → CnotChain g₁ gs₂ g₂ → CnotChain g (gs₂ ++ gs₁) g₂

lemma CnotChain.single {g g' : ResGraph n n} {c t : Fin n} {gs : List (Gate n)}
    (h : cnotAt g c t = some (gs, g')) : CnotChain g gs g' := by
  have := CnotChain.cons h (CnotChain.nil g')
  rwa [List.nil_append] at this

lemma CnotChain.trans {g g₁ g₂ : ResGraph n n} {gs₁ gs₂ : List (Gate n)}
    (h₁ : CnotChain g gs₁ g₁) (h₂ : CnotChain g₁ gs₂ g₂) : CnotChain g (gs₂ ++ gs₁) g₂ := by
  induction h₁ with
  | nil g => rwa [List.append_nil]
  | cons hc _ ih => rw [← List.append_assoc]; exact CnotChain.cons hc (ih h₂)

/-- A fold whose every iteration prepends the gates of a `CNOT` sequence is a
    `CNOT` sequence from the initial graph to the final one. -/
lemma foldl_cnotChain {α σ : Type*} (gates : σ → List (Gate n)) (graph : σ → ResGraph n n)
    (F : σ → α → σ)
    (hF : ∀ s a, ∃ gs, gates (F s a) = gs ++ gates s ∧ CnotChain (graph s) gs (graph (F s a)))
    (l : List α) : ∀ s : σ,
      ∃ gs, gates (l.foldl F s) = gs ++ gates s ∧ CnotChain (graph s) gs (graph (l.foldl F s)) := by
  induction l with
  | nil => exact fun s => ⟨[], (List.nil_append _).symm, CnotChain.nil _⟩
  | cons a l ih =>
    intro s
    obtain ⟨gs₁, h₁, hs₁⟩ := hF s a
    obtain ⟨gs₂, h₂, hs₂⟩ := ih (F s a)
    refine ⟨gs₂ ++ gs₁, ?_, ?_⟩
    · rw [List.foldl_cons, h₂, h₁, List.append_assoc]
    · rw [List.foldl_cons]
      exact CnotChain.trans hs₁ hs₂

namespace ExtractGraph

variable {n : ℕ}

/-- `swapAt`, on the arrays: three `CNOT`s exchange wire `q` with the wire
    whose input is its frontier spider's only further neighbour. -/
def swapAtT (x : ExtractGraph n) (fronts : Array (Option (Fin (n + n + x.g.numInterior))))
    (q : Fin n) : Option (List (Gate n) × ExtractGraph n) := do
  let f ← fronts.getD q.val none
  let w ← otherNbrT x q f
  if h : w.val < n then
    let q' : Fin n := ⟨n - 1 - w.val, by omega⟩
    if q' = q then none
    else
      let (g1, s1) ← cnotAtT x q q'
      let (g2, s2) ← cnotAtT s1 q' q
      let (g3, s3) ← cnotAtT s2 q q'
      some (g3 ++ g2 ++ g1, s3)
  else none

theorem swapAtT_chain {x x' : ExtractGraph n}
    {fronts : Array (Option (Fin (n + n + x.g.numInterior)))}
    {q : Fin n} {gs : List (Gate n)} (h : swapAtT x fronts q = some (gs, x')) :
    CnotChain x.g gs x'.g := by
  simp only [swapAtT, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, -, w, -, h⟩ := h
  split at h
  · split at h
    · exact absurd h (by simp)
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨g₁, s₁⟩, h₁, h⟩ := h
      obtain ⟨⟨g₂, s₂⟩, h₂, h⟩ := h
      obtain ⟨⟨g₃, s₃⟩, h₃, h⟩ := h
      dsimp only at h₂ h₃ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact CnotChain.cons (cnotAtT_eq h₁)
        (CnotChain.cons (cnotAtT_eq h₂) (CnotChain.single (cnotAtT_eq h₃)))
  · exact absurd h (by simp)

/-! ### Gaussian elimination over the frontier

The pass keeps the further-neighbour row of every wire, `furtherNbrs`, in an
array, and rebuilds the array from the graph after each `CNOT` it emits, so
the rows are those of the graph in front of every choice. The rows only
choose the `CNOT`s to try; each is a `cnotAtT` step on the graph in front of
it, so the pass is a `CNOT` sequence whatever the rows say. -/

/-- The further-neighbour rows of every wire. -/
def furtherRows (x : ExtractGraph n) : Array (List ℕ) :=
  Array.ofFn fun q : Fin n => furtherNbrsT x q

/-- Clear column `z` from every wire other than the pivot `p` whose row sees
    it, rebuilding the rows after each `CNOT`. -/
def clearColumnT (x : ExtractGraph n) (rows : Array (List ℕ)) (p : Fin n) (z : ℕ) :
    List (Gate n) × ExtractGraph n × Array (List ℕ) :=
  (List.finRange n).foldl (fun (acc, x, rows) r =>
    if r = p ∨ !(rows.getD r.val []).contains z then (acc, x, rows)
    else
      match cnotAtT x p r with
      | some (gs, x') => (gs ++ acc, x', furtherRows x')
      | none => (acc, x, rows)) ([], x, rows)

theorem clearColumnT_chain (x : ExtractGraph n) (rows : Array (List ℕ)) (p : Fin n) (z : ℕ) :
    CnotChain x.g (clearColumnT x rows p z).1 (clearColumnT x rows p z).2.1.g := by
  have hF : ∀ (s : List (Gate n) × ExtractGraph n × Array (List ℕ)) (r : Fin n), ∃ gs,
      (if r = p ∨ !(s.2.2.getD r.val []).contains z then s
        else match cnotAtT s.2.1 p r with
          | some (gs, x') => (gs ++ s.1, x', furtherRows x')
          | none => s).1 = gs ++ s.1 ∧
      CnotChain s.2.1.g gs (if r = p ∨ !(s.2.2.getD r.val []).contains z then s
        else match cnotAtT s.2.1 p r with
          | some (gs, x') => (gs ++ s.1, x', furtherRows x')
          | none => s).2.1.g := by
    intro s r
    split
    · exact ⟨[], (List.nil_append _).symm, CnotChain.nil _⟩
    · split
      · rename_i gs x' hc
        exact ⟨gs, rfl, CnotChain.single (cnotAtT_eq hc)⟩
      · exact ⟨[], (List.nil_append _).symm, CnotChain.nil _⟩
  obtain ⟨gs, hg, hs⟩ := foldl_cnotChain Prod.fst (fun s => s.2.1.g) _ hF (List.finRange n)
    ([], x, rows)
  rw [List.append_nil] at hg
  have e : (clearColumnT x rows p z).1 = gs := hg
  rw [e]
  exact hs

/-- One elimination pass over the frontier rows: for each column in turn, the
    first wire not yet used as a pivot whose row sees it clears it from every
    other wire. `none` when no `CNOT` was emitted. -/
def gaussPassT (x : ExtractGraph n) : Option (List (Gate n) × ExtractGraph n) :=
  let rows := furtherRows x
  let cols := (rows.toList.flatMap id).eraseDups
  let (gates, x', _, _) := cols.foldl (fun (acc, x, rows, used) z =>
      match (List.finRange n).find?
          (fun q => !(used : List (Fin n)).contains q && (rows.getD q.val []).contains z) with
      | none => (acc, x, rows, used)
      | some p =>
        let (gs, x', rows') := clearColumnT x rows p z
        (gs ++ acc, x', rows', p :: used)) ([], x, rows, ([] : List (Fin n)))
  if gates.isEmpty then none else some (gates, x')

theorem gaussPassT_chain {x x' : ExtractGraph n} {gs : List (Gate n)}
    (h : gaussPassT x = some (gs, x')) : CnotChain x.g gs x'.g := by
  dsimp only [gaussPassT] at h
  split at h
  · exact absurd h (by simp)
  · obtain ⟨hg₁, hg₂⟩ := Prod.mk.inj (Option.some.inj h)
    let F : List (Gate n) × ExtractGraph n × Array (List ℕ) × List (Fin n) → ℕ →
        List (Gate n) × ExtractGraph n × Array (List ℕ) × List (Fin n) := fun s z =>
      match (List.finRange n).find?
          (fun q => !s.2.2.2.contains q && (s.2.2.1.getD q.val []).contains z) with
        | none => (s.1, s.2.1, s.2.2.1, s.2.2.2)
        | some p => ((clearColumnT s.2.1 s.2.2.1 p z).1 ++ s.1, (clearColumnT s.2.1 s.2.2.1 p z).2.1,
            (clearColumnT s.2.1 s.2.2.1 p z).2.2, p :: s.2.2.2)
    have hF : ∀ s z, ∃ gs, (F s z).1 = gs ++ s.1 ∧ CnotChain s.2.1.g gs (F s z).2.1.g := by
      intro s z
      dsimp only [F]
      split
      · exact ⟨[], (List.nil_append _).symm, CnotChain.nil _⟩
      · rename_i p hp
        exact ⟨(clearColumnT s.2.1 s.2.2.1 p z).1, rfl, clearColumnT_chain s.2.1 s.2.2.1 p z⟩
    obtain ⟨gs₀, hg, hs⟩ := foldl_cnotChain
      (σ := List (Gate n) × ExtractGraph n × Array (List ℕ) × List (Fin n))
      Prod.fst (fun s => s.2.1.g) F hF (((furtherRows x).toList.flatMap id).eraseDups)
      ([], x, furtherRows x, [])
    rw [List.append_nil] at hg
    have e₁ : gs = gs₀ := hg₁.symm.trans hg
    have e₂ : (List.foldl F ([], x, furtherRows x, [])
        (((furtherRows x).toList.flatMap id).eraseDups)).2.1 = x' := hg₂
    rw [e₂] at hs
    rw [e₁]
    exact hs

/-! ### One step -/

/-- `extractStep`, on the arrays: the first alternative that applies, with the
    frontier spiders read once. -/
def extractStepT (x : ExtractGraph n) : Option (List (Gate n) × ExtractGraph n) :=
  let fronts := frontArr x
  let pairs := (List.finRange n) ×ˢ (List.finRange n)
  (List.finRange n).findSome? (fun q => unfuseAtT x fronts q) <|>
  (List.finRange n).findSome? (fun q => wirePhaseAtT x fronts q) <|>
  pairs.findSome? (fun p => uncrossAtT x fronts p.1 p.2) <|>
  pairs.findSome? (fun p => frontEdgeAtT x fronts p.1 p.2) <|>
  gaussPassT x <|>
  (List.finRange n).findSome? (fun q => swapAtT x fronts q)

/-- The first alternative that answers, or the second. -/
lemma orElse_eq_some {α : Type*} {a b : Option α} {v : α} (h : (a <|> b) = some v) :
    a = some v ∨ b = some v := by
  cases a with
  | none => exact Or.inr h
  | some y => exact Or.inl h

/-- **A step on the arrays is a residue step.** What `extractStepT` answers is
    what one of the residue steps, or a `CNOT` sequence, answers on the graph
    the arrays describe. -/
theorem extractStepT_cases {x x' : ExtractGraph n} {gs : List (Gate n)}
    (h : extractStepT x = some (gs, x')) :
    (∃ q, unfuseAt x.g q = some (gs, x'.g)) ∨ (∃ q, wirePhaseAt x.g q = some (gs, x'.g)) ∨
    (∃ c t, uncrossAt x.g c t = some (gs, x'.g)) ∨
    (∃ c t, frontEdgeAt x.g c t = some (gs, x'.g)) ∨ CnotChain x.g gs x'.g := by
  have hf := frontsOf_frontArr x
  dsimp only [extractStepT] at h
  rcases orElse_eq_some h with h | h
  · obtain ⟨q, -, hq⟩ := List.exists_of_findSome?_eq_some h
    exact Or.inl ⟨q, unfuseAtT_eq hf hq⟩
  rcases orElse_eq_some h with h | h
  · obtain ⟨q, -, hq⟩ := List.exists_of_findSome?_eq_some h
    exact Or.inr (Or.inl ⟨q, wirePhaseAtT_eq hf hq⟩)
  rcases orElse_eq_some h with h | h
  · obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
    exact Or.inr (Or.inr (Or.inl ⟨p.1, p.2, uncrossAtT_eq hf hp⟩))
  rcases orElse_eq_some h with h | h
  · obtain ⟨p, -, hp⟩ := List.exists_of_findSome?_eq_some h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p.1, p.2, frontEdgeAtT_eq hf hp⟩)))
  rcases orElse_eq_some h with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (gaussPassT_chain h))))
  · obtain ⟨q, -, hq⟩ := List.exists_of_findSome?_eq_some h
    exact Or.inr (Or.inr (Or.inr (Or.inr (swapAtT_chain hq))))

end ExtractGraph

/-- One step, the first that applies: a frontier spider unfuses; a frontier
    spider's residue resets; a joined pair uncrosses; an edge between frontier
    spiders is removed; an elimination pass emits `CNOT`s; two wires swap. The
    step runs on the arrays of the graph, `ExtractGraph.extractStepT`. -/
def extractStep (g : ResGraph n n) : Option (List (Gate n) × ResGraph n n) :=
  (ExtractGraph.extractStepT (ExtractGraph.ofGraph g)).map fun p => (p.1, p.2.g)

/-! ## The end -/

/-- The interior vertices carrying an edge, as vertex indices. -/
def liveVertices (g : ResGraph n n) : List (Fin (n + n + g.numInterior)) :=
  (List.finRange (n + n + g.numInterior)).filter
    (fun v => decide (n + n ≤ v.val) && !(nbrList g v).isEmpty)

/-- Every wire is `in — f — out` with `f` at residue `0`, the frontier spiders
    are distinct, no other interior vertex carries an edge, and no edge joins
    two boundary vertices: the shape `IsWires` describes. -/
def isTerminal (g : ResGraph n n) : Bool :=
  let fronts := (List.finRange n).map (frontOf g)
  (List.finRange (n + n + g.numInterior)).all (fun v =>
    decide (n + n ≤ v.val) || (nbrList g v).all (fun z => decide (n + n ≤ z.val))) &&
  fronts.all Option.isSome &&
    (List.finRange n).all (fun q =>
      match frontOf g q with
      | some f =>
        residueAt g f == 0 &&
          (nbrList g f).all (fun z => z == outIdx g q || z == inIdx g q) &&
          (nbrList g f).length == 2
      | none => false) &&
    fronts.eraseDups.length == fronts.length &&
    (liveVertices g).all (fun v => fronts.contains (some v))

/-- Set every isolated interior vertex's residue to `0`. An isolated spider at
    residue `r` is the scalar `1 + e^{i r π/4}`, which is `0` only at residue
    `4`; a graph that came from a circuit by sound rewrites cannot carry one, so
    that case answers `none`. -/
def zeroIsolated (g : ResGraph n n) : Option (ResGraph n n) :=
  let isolated := (List.finRange (n + n + g.numInterior)).filter
    (fun v => decide (n + n ≤ v.val) && (nbrList g v).isEmpty)
  if isolated.any (fun v => residueAt g v == 4) then none
  else some ((isolated.map Fin.val).foldl zeroPhaseR g)

namespace ExtractGraph

variable {n : ℕ}

/-! ### The end, on the arrays

One scan of the table sorts the interior vertices into those carrying an edge
and the isolated ones; `zeroListT` resets the residues of the latter and
`isTerminalT` tests the former. -/

/-- Whether `v` has a neighbour, by a scan of its row. -/
def hasNbr (x : ExtractGraph n) (v : Fin (n + n + x.g.numInterior)) : Bool :=
  anyBelow (x.tab.getD v.val #[]) (n + n + x.g.numInterior)

lemma hasNbr_eq (x : ExtractGraph n) (v : Fin (n + n + x.g.numInterior)) :
    hasNbr x v = !(nbrList x.g v).isEmpty := by
  apply Bool.eq_iff_iff.2
  rw [hasNbr, anyBelow_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne, List.isEmpty_iff,
    List.eq_nil_iff_forall_not_mem]
  simp only [mem_nbrList, not_forall, not_not]
  constructor
  · rintro ⟨j, hj, hr⟩
    exact ⟨⟨j, hj⟩, (tab_getD x v ⟨j, hj⟩).symm.trans hr⟩
  · rintro ⟨z, hz⟩
    exact ⟨z.val, z.isLt, (tab_getD x v z).trans hz⟩

/-- The interior vertices carrying an edge, and the isolated ones. -/
def interiorSplit (x : ExtractGraph n) :
    List (Fin (n + n + x.g.numInterior)) × List (Fin (n + n + x.g.numInterior)) :=
  ((List.finRange (n + n + x.g.numInterior)).filter (fun v => decide (n + n ≤ v.val))).partition
    (hasNbr x)

lemma interiorSplit_fst (x : ExtractGraph n) : (interiorSplit x).1 = liveVertices x.g := by
  rw [interiorSplit, List.partition_eq_filter_filter, liveVertices]
  dsimp only
  rw [List.filter_filter]
  exact List.filter_congr fun v _ => by rw [hasNbr_eq, Bool.and_comm]

lemma interiorSplit_snd (x : ExtractGraph n) :
    (interiorSplit x).2 = (List.finRange (n + n + x.g.numInterior)).filter
      (fun v => decide (n + n ≤ v.val) && (nbrList x.g v).isEmpty) := by
  rw [interiorSplit, List.partition_eq_filter_filter]
  dsimp only
  rw [List.filter_filter]
  exact List.filter_congr fun v _ => by
    rw [Function.comp_apply, hasNbr_eq, Bool.not_not, Bool.and_comm]

lemma size_foldl_zeroPhs (l : List ℕ) : ∀ phs : Array (Fin 8),
    (l.foldl (zeroPhs n) phs).size = phs.size := by
  induction l with
  | nil => intro phs; rfl
  | cons v l ih => intro phs; rw [List.foldl_cons, ih, size_zeroPhs]

/-- The residues at the interior vertices of `l` set to `0`, on the arrays:
    the fold of `zeroPhaseT` over `l`, with `x`'s interior count. -/
def zeroListT (x : ExtractGraph n) (l : List ℕ) : ExtractGraph n where
  g := { numInterior := x.g.numInterior
         phase := fun i => (l.foldl (zeroPhs n) x.phs).getD i.val 0
         adj := x.g.adj
         adj_symm := x.g.adj_symm
         adj_irrefl := x.g.adj_irrefl }
  tab := x.tab
  phs := l.foldl (zeroPhs n) x.phs
  adj_eq := x.adj_eq
  phase_eq := fun _ => rfl
  size_tab := x.size_tab
  size_row := x.size_row
  size_phs := by rw [size_foldl_zeroPhs, x.size_phs]

theorem zeroListT_g (l : List ℕ) : ∀ x : ExtractGraph n,
    (zeroListT x l).g = l.foldl zeroPhaseR x.g := by
  induction l with
  | nil => exact fun x => resGraph_mk_eq (fun i => (x.phase_eq i).symm) (fun _ _ => rfl)
  | cons v l ih =>
    intro x
    rw [List.foldl_cons, ← zeroPhaseT_g, ← ih (zeroPhaseT x v)]
    rfl

/-- `isTerminal`, with the live interior vertices given. -/
def isTerminalT (x : ExtractGraph n) (live : List (Fin (n + n + x.g.numInterior))) : Bool :=
  let fronts := (List.finRange n).map (frontOfT x)
  (List.finRange (n + n + x.g.numInterior)).all (fun v =>
    decide (n + n ≤ v.val) || (nbrsT x v).all (fun z => decide (n + n ≤ z.val))) &&
  fronts.all Option.isSome &&
    (List.finRange n).all (fun q =>
      match frontOfT x q with
      | some f =>
        residueAt x.g f == 0 &&
          (nbrsT x f).all (fun z => z == outIdx x.g q || z == inIdx x.g q) &&
          (nbrsT x f).length == 2
      | none => false) &&
    fronts.eraseDups.length == fronts.length &&
    live.all (fun v => fronts.contains (some v))

lemma isTerminalT_eq (x : ExtractGraph n) : isTerminalT x (liveVertices x.g) = isTerminal x.g := by
  simp only [isTerminalT, isTerminal, frontOfT_fun, nbrsT_fun]
  congr 4
  funext q
  cases frontOf x.g q <;> rfl

/-- `isTerminalT_eq` after `zeroListT`, whose live vertices are `x`'s. -/
lemma isTerminalT_zeroListT (x : ExtractGraph n) (l : List ℕ) :
    isTerminalT (zeroListT x l) (liveVertices x.g) = isTerminal (zeroListT x l).g :=
  isTerminalT_eq (zeroListT x l)

/-- The loop, on the arrays: sort the interior vertices, reset the isolated
    residues, stop if the graph is terminal, else peel one step and prepend
    its gates. An isolated spider at residue `4` is the scalar `0`, and ends
    the extraction. -/
def extractLoopT : ℕ → ExtractGraph n → List (Gate n) → Option (List (Gate n))
  | 0, _, _ => none
  | fuel + 1, x, acc =>
    let s := interiorSplit x
    if s.2.any (fun v => residueAt x.g v == 4) then none
    else
      let x' := zeroListT x (s.2.map Fin.val)
      if isTerminalT x' s.1 then some acc
      else
        match extractStepT x' with
        | none => none
        | some (gs, x'') => extractLoopT fuel x'' (gs ++ acc)

end ExtractGraph

/-- The loop: reset the isolated residues, stop if the graph is terminal, else
    peel one step and prepend its gates. An isolated spider at residue `4` is
    the scalar `0`, so `zeroIsolated` answering `none` ends the extraction.
    The loop runs on the arrays of the graph, `ExtractGraph.extractLoopT`;
    `extractLoop_zero` and `extractLoop_succ` are its equations on graphs. -/
def extractLoop (fuel : ℕ) (g : ResGraph n n) (acc : List (Gate n)) : Option (List (Gate n)) :=
  ExtractGraph.extractLoopT fuel (ExtractGraph.ofGraph g) acc

@[simp] lemma extractLoop_zero (g : ResGraph n n) (acc : List (Gate n)) :
    extractLoop 0 g acc = none := rfl

namespace ExtractGraph

variable {n : ℕ}

/-- A loop step on the arrays is the loop step on the graph they describe. -/
theorem extractLoopT_succ (fuel : ℕ) (x : ExtractGraph n) (acc : List (Gate n)) :
    extractLoopT (fuel + 1) x acc =
      match zeroIsolated x.g with
      | none => none
      | some g' =>
        if isTerminal g' then some acc
        else
          match extractStep g' with
          | none => none
          | some (gs, g'') => extractLoop fuel g'' (gs ++ acc) := by
  rw [extractLoopT, zeroIsolated]
  dsimp only
  rw [interiorSplit_fst, interiorSplit_snd]
  split_ifs with hany hterm
  · rfl
  · dsimp only
    rw [← zeroListT_g, ← isTerminalT_zeroListT, ite_eq_left hterm]
  · dsimp only
    rw [← zeroListT_g, ← isTerminalT_zeroListT, ite_eq_right hterm, extractStep, ofGraph_self]
    cases extractStepT (zeroListT x _) with
    | none => rfl
    | some p =>
      obtain ⟨gs, x''⟩ := p
      dsimp only [Option.map]
      rw [extractLoop, ofGraph_self]

end ExtractGraph

/-- The loop's equation: reset the isolated residues, stop if the graph is
    terminal, else peel one step and continue on the graph after it. -/
theorem extractLoop_succ (fuel : ℕ) (g : ResGraph n n) (acc : List (Gate n)) :
    extractLoop (fuel + 1) g acc =
      match zeroIsolated g with
      | none => none
      | some g' =>
        if isTerminal g' then some acc
        else
          match extractStep g' with
          | none => none
          | some (gs, g'') => extractLoop fuel g'' (gs ++ acc) := by
  rw [extractLoop, ExtractGraph.extractLoopT_succ, ExtractGraph.ofGraph_g]

/-- **Extract a circuit from a residue graph by its frontier.** -/
def extractFrontier (fuel : ℕ) (g : ResGraph n n) : Option (Circuit n) :=
  (extractLoop fuel g []).map Circuit.ofList

end CatCrypt.Quantum.ZXGraph
