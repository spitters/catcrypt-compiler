/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGraphStabilizer

/-!
# Residue graphs with decidable comparison

`ZXGraph.phase` lands in `ℝ`, so equality of two `ZXGraph`s is not decidable and
cannot be the comparison an equivalence checker runs. A graph in the Clifford+T
fragment carries no more than a residue per vertex: every interior phase is a
multiple of `π/4`. `ResGraph` records that residue instead of the real, so its
comparison is decidable, and `toZXGraph` sends it back.

The even residues are the Clifford phases `0`, `π/2`, `π`, `-(π/2)`, and the
rewrite rules fire only at those. The odd residues are the `T`-class phases; a
rule shifts them by a Clifford amount, so their parity — and with it the
diagram's T-count — is unchanged by the reduction.

Comparison is sound in the direction a checker needs: graphs that compare equal
have equal denotations. The converse is completeness and is not claimed.

## Main definitions

* `ResGraph` — a graph whose interior phases are residues of `π/4`.
* `phaseOfResidue`, `ResGraph.toZXGraph` — the real phase a residue denotes,
  and the graph it builds.
* `ResGraph.beq` — decidable comparison of two residue graphs.

## Main results

* `toZXGraph_isStabilizer` — a graph whose residues are all Clifford builds a graph in the stabilizer
  fragment.
* `toZXGraph_isPhaseNormal` — such a graph's phases land in the set
  `normalisePhases` targets.
* `expPhase_phaseOfResidue_add` — adding residues multiplies the phase
  exponentials, so `Fin 8` arithmetic is phase arithmetic as `graphDenote`
  reads it.
* `IsLCResidueSite` — the local-complementation site test, decidable because
  it compares residues rather than reals.
* `isLCSite_toZXGraph_of_isLCResidueSite` — a residue site is a site of the
  rule, so the computable search feeds `exists_step_of_lcSite`.
* `findLCSite` — the computable search, with soundness both ways: what it
  returns is a site, and returning nothing means there is none.
* `lcResidue` — local complementation on residues, transcribing
  `localComplementShift` with its phase shift as `+6`.
* `graphDenote_lcResidue` — the residue step denotes what the rule denotes,
  so a step taken on the computable representation is a step of the calculus.
* `graphEquiv_lcResidue`, `graphEquiv_lcResidueNeg` — a step at a residue-`2`
  or residue-`6` site preserves the denotation up to a nonzero scalar,
  composing with the calculus's own soundness for the two `(LC)` orientations.
* `reduce`, `graphEquiv_reduce` — the reduction, and that it preserves the
  denotation up to a nonzero scalar however many steps it takes.
* `lcStep`, `lcBatch` — the step at a vertex when it is a site, and a pass of
  such steps.
* `TabGraph`, `lcTable`, `lcStepT` — the graph as arrays, local
  complementation on the adjacency table, and the step on the arrays;
  `toRes_lcStepT` says it is `lcStep` on the graph the arrays describe.
* `findLCSites` — a set of sites whose closed neighbourhoods are pairwise
  disjoint, so that a pass fires them all.
* `reduceBatch`, `graphEquiv_reduceBatch` — the reduction a pass at a time,
  with one table rebuild per pass, and that it preserves the denotation up to
  a nonzero scalar.
* `scanLC`, `rewindLC`, `reduceOrderedT`, `reduceOrdered` — `reduce`'s site
  order on the arrays: the search resumes at the least vertex of the last
  site's closed neighbourhood.
* `toRes_reduceOrderedT`, `reduceOrdered_eq` — the ordered loop on the arrays
  is `reduce`.
* `beq_sound` — graphs that compare equal denote the same matrix.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

-- The graph transforms keep `numInterior`; unfolding them (and `isInterior`) when
-- implicit arguments are checked lets `Fin g.totalVertices` and
-- `Fin (f g).totalVertices` be identified.
attribute [local implicit_reducible] ZXGraph.isInterior ZXGraph.shiftPhase
  ZXGraph.complementEdgesIn ZXGraph.shiftNeighbourPhases ZXGraph.isolateVertex
  ZXGraph.localComplementShift ZXGraph.localComplementLC ZXGraph.negPhases
  ZXGraph.pivotLC ZXGraph.pivotLCgen

/-! ## The residue representation -/

/-- A graph-like ZX graph whose interior phases are residues of `π/4`. The
    field layout mirrors `ZXGraph`; only `phase` differs.

    The Clifford fragment is the even residues; an odd residue is a `T`-class
    phase, which the rewrite rules carry rather than fire at. -/
structure ResGraph (m n : ℕ) where
  /-- Number of interior vertices. -/
  numInterior : ℕ
  /-- The residue of each interior vertex's phase, in units of `π/4`. -/
  phase : Fin numInterior → Fin 8
  /-- Adjacency between all vertices. -/
  adj : Fin (m + n + numInterior) → Fin (m + n + numInterior) → Bool
  /-- Adjacency is symmetric. -/
  adj_symm : ∀ i j, adj i j = adj j i
  /-- No self-loops. -/
  adj_irrefl : ∀ i, adj i i = false

/-- The phase a residue denotes, as the representative in `(-π, π]`. -/
noncomputable def phaseOfResidue : Fin 8 → ℝ
  | 0 => 0
  | 1 => Real.pi / 4
  | 2 => Real.pi / 2
  | 3 => 3 * Real.pi / 4
  | 4 => Real.pi
  | 5 => -(3 * Real.pi / 4)
  | 6 => -(Real.pi / 2)
  | 7 => -(Real.pi / 4)

/-- The residues the Clifford fragment uses. -/
def IsCliffordResidue (k : Fin 8) : Prop := k.val % 2 = 0

instance (k : Fin 8) : Decidable (IsCliffordResidue k) := by
  unfold IsCliffordResidue; infer_instance

lemma isCliffordPhase_phaseOfResidue {k : Fin 8} (hk : IsCliffordResidue k) :
    IsCliffordPhase (phaseOfResidue k) := by
  fin_cases k
  · exact isCliffordPhase_zero
  · exact absurd hk (by decide)
  · exact isCliffordPhase_pi_div_two
  · exact absurd hk (by decide)
  · exact ⟨2, by show Real.pi = _; push_cast; ring⟩
  · exact absurd hk (by decide)
  · exact isCliffordPhase_neg_pi_div_two
  · exact absurd hk (by decide)

/-- A Clifford residue denotes a phase in the normal set. -/
lemma phaseOfResidue_mem {k : Fin 8} (hk : IsCliffordResidue k) :
    phaseOfResidue k = 0 ∨ phaseOfResidue k = Real.pi / 2 ∨
      phaseOfResidue k = Real.pi ∨ phaseOfResidue k = -(Real.pi / 2) := by
  fin_cases k
  · exact Or.inl rfl
  · exact absurd hk (by decide)
  · exact Or.inr (Or.inl rfl)
  · exact absurd hk (by decide)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd hk (by decide)
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd hk (by decide)

/-- The graph a `ResGraph` describes. -/
noncomputable def ResGraph.toZXGraph (g : ResGraph m n) : ZXGraph m n where
  numInterior := g.numInterior
  phase := fun i => phaseOfResidue (g.phase i)
  adj := g.adj
  adj_symm := g.adj_symm
  adj_irrefl := g.adj_irrefl

attribute [local implicit_reducible] ResGraph.toZXGraph

@[simp] lemma ResGraph.toZXGraph_numInterior (g : ResGraph m n) :
    g.toZXGraph.numInterior = g.numInterior := rfl

@[simp] lemma ResGraph.toZXGraph_phase (g : ResGraph m n) (i : Fin g.numInterior) :
    g.toZXGraph.phase i = phaseOfResidue (g.phase i) := rfl

/-- A graph whose residues are all Clifford builds a graph in the stabilizer
    fragment. -/
theorem toZXGraph_isStabilizer (g : ResGraph m n)
    (hg : ∀ i, IsCliffordResidue (g.phase i)) : IsStabilizer g.toZXGraph :=
  fun i => isCliffordPhase_phaseOfResidue (hg i)

/-- Such a graph's phases are already normal, so the residue representation
    lands in the set `normalisePhases` targets. -/
theorem toZXGraph_isPhaseNormal (g : ResGraph m n)
    (hg : ∀ i, IsCliffordResidue (g.phase i)) : IsPhaseNormal g.toZXGraph :=
  fun i => phaseOfResidue_mem (hg i)

/-! ## Residue arithmetic is phase arithmetic

`graphDenote` reads a phase only through `Complex.exp (I * α)`, and the rewrites
shift a phase by `π/2`, `-(π/2)` or `π`. Under that reading, addition in `Fin 8`
is addition of phases, which is what lets the reduction run on residues while
the odd residues ride along unchanged. -/

/-- The eighth root of unity a residue step multiplies by. -/
noncomputable def zeta8 : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))

lemma zeta8_ne_zero : zeta8 ≠ 0 := Complex.exp_ne_zero _

lemma zeta8_zpow_natCast (j : ℕ) :
    zeta8 ^ (j : ℤ) = Complex.exp (Complex.I * ((j * (Real.pi / 4) : ℝ) : ℂ)) := by
  rw [zpow_natCast, zeta8, ← Complex.exp_natCast_mul]
  push_cast
  ring_nf

lemma zeta8_zpow_eight : zeta8 ^ (8 : ℤ) = 1 := by
  rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, zeta8_zpow_natCast,
    show Complex.I * (((8 : ℕ) * (Real.pi / 4) : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I from by
      push_cast; ring,
    Complex.exp_two_pi_mul_I]

/-- Only the residue of the exponent matters. -/
lemma zeta8_zpow_emod (a : ℤ) : zeta8 ^ (a % 8) = zeta8 ^ a := by
  conv_rhs => rw [show a = 8 * (a / 8) + a % 8 from by omega]
  rw [zpow_add₀ zeta8_ne_zero, zpow_mul, zeta8_zpow_eight, one_zpow, one_mul]

/-- The exponential of a residue's phase is that power of `zeta8`. The
    representative in `(-π, π]` and the one in `[0, 2π)` differ by `2π`, which
    the exponential does not see. -/
lemma expPhase_phaseOfResidue (k : Fin 8) :
    Complex.exp (Complex.I * (phaseOfResidue k : ℝ)) = zeta8 ^ (k.val : ℤ) := by
  have shift : ∀ c : ℂ, Complex.exp (Complex.I * (Real.pi : ℂ) * (c + 2))
      = Complex.exp (Complex.I * (Real.pi : ℂ) * c) := by
    intro c
    rw [mul_add, Complex.exp_add,
      show Complex.I * (Real.pi : ℂ) * 2 = 2 * (Real.pi : ℂ) * Complex.I from by ring,
      Complex.exp_two_pi_mul_I, mul_one]
  fin_cases k <;> rw [zeta8_zpow_natCast] <;> norm_num [phaseOfResidue] <;> ring_nf <;>
    first
      | rfl
      | rw [show ((5 : ℂ) / 4) = -3 / 4 + 2 from by ring, shift]
      | rw [show ((3 : ℂ) / 2) = -1 / 2 + 2 from by ring, shift]
      | rw [show ((7 : ℂ) / 4) = -1 / 4 + 2 from by ring, shift]

/-- Adding residues multiplies the phase exponentials. -/
theorem expPhase_phaseOfResidue_add (k l : Fin 8) :
    Complex.exp (Complex.I * (phaseOfResidue (k + l) : ℝ)) =
      Complex.exp (Complex.I * (phaseOfResidue k : ℝ)) *
        Complex.exp (Complex.I * (phaseOfResidue l : ℝ)) := by
  rw [expPhase_phaseOfResidue, expPhase_phaseOfResidue, expPhase_phaseOfResidue,
    ← zpow_add₀ zeta8_ne_zero,
    show (((k + l).val : ℤ)) = ((k.val : ℤ) + (l.val : ℤ)) % 8 from by
      rw [Fin.val_add]; push_cast; rfl,
    zeta8_zpow_emod]

/-! ## The site search becomes decidable

`IsLCSite` tests the phase by equality of reals, so it is not decidable on a
`ZXGraph`. On a residue graph the same test is equality of residues, because
distinct residues denote distinct reals. The predicate is stated on the residue
graph rather than on its image, since `toZXGraph` is noncomputable and anything
indexed by it would be too. -/

lemma phaseOfResidue_injective : Function.Injective (phaseOfResidue) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  intro a b h
  fin_cases a <;> fin_cases b <;>
    first
      | rfl
      | (exfalso; revert h; simp only [phaseOfResidue]; intro h; linarith)

@[simp] lemma phaseOfResidue_eq_pi_div_two (k : Fin 8) :
    phaseOfResidue k = Real.pi / 2 ↔ k = 2 :=
  ⟨fun h => phaseOfResidue_injective (h.trans (rfl : (Real.pi / 2 : ℝ) = phaseOfResidue 2)),
    fun h => h ▸ rfl⟩

@[simp] lemma phaseOfResidue_eq_neg_pi_div_two (k : Fin 8) :
    phaseOfResidue k = -(Real.pi / 2) ↔ k = 6 :=
  ⟨fun h => phaseOfResidue_injective (h.trans (rfl : (-(Real.pi / 2) : ℝ) = phaseOfResidue 6)),
    fun h => h ▸ rfl⟩

/-- The residue a vertex carries, junk on the boundary. -/
def residueAt (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) : Fin 8 :=
  if h : m + n ≤ v.val then g.phase ⟨v.val - (m + n), by have := v.isLt; omega⟩ else 0

/-- A vertex the local-complementation rule applies at, tested on residues. -/
def IsLCResidueSite (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) : Prop :=
  m + n ≤ v.val ∧ (∀ w, g.adj v w = true → m + n ≤ w.val) ∧
    (∃ w, g.adj v w = true) ∧ (residueAt g v = 2 ∨ residueAt g v = 6)

instance (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) :
    Decidable (IsLCResidueSite g v) := by
  unfold IsLCResidueSite
  infer_instance

/-- The site test as a list traversal. The `∀` and `∃` over vertices decide the
    same thing through `Fintype`, but that rebuilds the whole vertex set for each
    candidate; on the graphs a reduction works over, that is the difference
    between the search running in seconds and in minutes. -/
def isLCSiteB (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) : Bool :=
  decide (m + n ≤ v.val) &&
    (List.finRange (m + n + g.numInterior)).all
      (fun w => !g.adj v w || decide (m + n ≤ w.val)) &&
    (List.finRange (m + n + g.numInterior)).any (fun w => g.adj v w) &&
    (decide (residueAt g v = 2) || decide (residueAt g v = 6))

theorem isLCResidueSite_of_isLCSiteB (g : ResGraph m n)
    (v : Fin (m + n + g.numInterior)) (h : isLCSiteB g v = true) : IsLCResidueSite g v := by
  rw [isLCSiteB] at h
  obtain ⟨h123, h4⟩ := Bool.and_eq_true .. ▸ h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true .. ▸ h123
  obtain ⟨h1, h2⟩ := Bool.and_eq_true .. ▸ h12
  refine ⟨of_decide_eq_true h1, ?_, ?_, ?_⟩
  · intro w hw
    have := (List.all_eq_true.1 h2) w (List.mem_finRange w)
    rw [hw] at this
    simpa using this
  · obtain ⟨w, -, hw⟩ := List.any_eq_true.1 h3
    exact ⟨w, hw⟩
  · rcases Bool.or_eq_true .. ▸ h4 with h | h
    · exact Or.inl (of_decide_eq_true h)
    · exact Or.inr (of_decide_eq_true h)

/-- The residue test is the test `IsLCSite` runs. -/
theorem isLCSite_toZXGraph_of_isLCResidueSite (g : ResGraph m n)
    (v : Fin g.toZXGraph.totalVertices) (hv : IsLCResidueSite g v) :
    IsLCSite g.toZXGraph v := by
  obtain ⟨hint, hnb, hedge, hph⟩ := hv
  refine ⟨hint, fun w hw => hnb w hw, hedge, ?_⟩
  rw [phaseAt, dite_eq_left (show g.toZXGraph.isInterior v from hint),
    ResGraph.toZXGraph_phase, phaseOfResidue_eq_pi_div_two,
    phaseOfResidue_eq_neg_pi_div_two]
  rw [residueAt, dite_eq_left hint] at hph
  exact hph


/-- Search the vertices for a site the rule applies at. -/
def findLCSite (g : ResGraph m n) : Option (Fin (m + n + g.numInterior)) :=
  (List.finRange (m + n + g.numInterior)).find? (fun v => isLCSiteB g v)

/-- What the search returns is a site. -/
theorem isLCResidueSite_of_findLCSite (g : ResGraph m n)
    {v : Fin (m + n + g.numInterior)} (h : findLCSite g = some v) :
    IsLCResidueSite g v := by
  rw [findLCSite] at h
  exact isLCResidueSite_of_isLCSiteB g v (List.find?_some h)

theorem isLCSiteB_of_isLCResidueSite (g : ResGraph m n)
    (v : Fin (m + n + g.numInterior)) (h : IsLCResidueSite g v) : isLCSiteB g v = true := by
  obtain ⟨h1, h2, ⟨w, hw⟩, h4⟩ := h
  rw [isLCSiteB]
  simp only [Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨decide_eq_true h1, ?_⟩, ?_⟩, ?_⟩
  · refine List.all_eq_true.2 fun x _ => ?_
    cases hx : g.adj v x
    · simp
    · simpa using h2 x hx
  · exact List.any_eq_true.2 ⟨w, List.mem_finRange w, hw⟩
  · rcases h4 with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true h)

/-- When the search returns nothing, no vertex is a site. -/
theorem not_isLCResidueSite_of_findLCSite_none (g : ResGraph m n)
    (h : findLCSite g = none) (v : Fin (m + n + g.numInterior)) :
    ¬ IsLCResidueSite g v := by
  have hf := List.find?_eq_none.1 h v (List.mem_finRange v)
  intro hc
  rw [isLCSiteB_of_isLCResidueSite g v hc] at hf
  simp at hf

/-! ## Local complementation on residues

`localComplementShift` complements the edges inside `N(v)`, shifts each interior
neighbour's phase by `δ`, and isolates `v`. Its adjacency does not mention the
phase, so it transcribes directly; the shift by `-(π/2)` is `+3` on residues. -/

/-- The vertex an interior index names. -/
def vertexOfInterior (g : ResGraph m n) (i : Fin g.numInterior) :
    Fin (m + n + g.numInterior) :=
  ⟨m + n + i.val, by have := i.isLt; omega⟩

/-- Local complementation at `v` with a residue shift `d`, on residues. -/
def lcResidueShift (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) (d : Fin 8) :
    ResGraph m n where
  numInterior := g.numInterior
  phase := fun i =>
    if g.adj v (vertexOfInterior g i) then g.phase i + d else g.phase i
  adj := fun i j =>
    if i = v ∨ j = v then false
    else if g.adj v i = true ∧ g.adj v j = true ∧ i ≠ j then !g.adj i j
    else g.adj i j
  adj_symm := by
    intro i j
    by_cases h1 : i = v ∨ j = v
    · rw [ite_eq_left h1, ite_eq_left (show j = v ∨ i = v from Or.symm h1)]
    · rw [ite_eq_right h1, ite_eq_right (show ¬ (j = v ∨ i = v) from fun h => h1 (Or.symm h))]
      by_cases h2 : g.adj v i = true ∧ g.adj v j = true ∧ i ≠ j
      · rw [ite_eq_left h2,
          ite_eq_left (show g.adj v j = true ∧ g.adj v i = true ∧ j ≠ i from
            ⟨h2.2.1, h2.1, h2.2.2.symm⟩), g.adj_symm i j]
      · rw [ite_eq_right h2,
          ite_eq_right (show ¬ (g.adj v j = true ∧ g.adj v i = true ∧ j ≠ i) from
            fun h => h2 ⟨h.2.1, h.1, h.2.2.symm⟩), g.adj_symm i j]
  adj_irrefl := by
    intro i
    split_ifs with h1 h2
    · rfl
    · exact absurd rfl h2.2.2
    · exact g.adj_irrefl i

attribute [local implicit_reducible] lcResidueShift

/-- The `(LC)` rule's shift, at a `π/2` vertex. -/
def lcResidue (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) : ResGraph m n :=
  lcResidueShift g v 6

/-- The mirror shift, at a `-(π/2)` vertex. -/
def lcResidueNeg (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) : ResGraph m n :=
  lcResidueShift g v 2

@[simp] lemma lcResidueShift_numInterior (g : ResGraph m n)
    (v : Fin (m + n + g.numInterior)) (d : Fin 8) :
    (lcResidueShift g v d).numInterior = g.numInterior := rfl

@[simp] lemma lcResidueShift_adj (g : ResGraph m n)
    (v i j : Fin (m + n + g.numInterior)) (d : Fin 8) :
    (lcResidueShift g v d).adj i j =
      if i = v ∨ j = v then false
      else if g.adj v i = true ∧ g.adj v j = true ∧ i ≠ j then !g.adj i j
      else g.adj i j := rfl

lemma mem_neighbours_iff (g : ZXGraph m n) (v w : Fin g.totalVertices) :
    w ∈ g.neighbours v ↔ g.adj v w = true := by
  rw [ZXGraph.neighbours, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The residue step's adjacency is the rule's. Stated at the residue graph's
    own index type, which is what lets the rewrites fire. -/
lemma lcResidueShift_adj_eq (g : ResGraph m n) (v i j : Fin (m + n + g.numInterior))
    (d : Fin 8) (δ : ℝ) :
    (lcResidueShift g v d).adj i j =
      (g.toZXGraph.localComplementShift v δ).adj i j := by
  show (if i = v ∨ j = v then false
      else if g.adj v i = true ∧ g.adj v j = true ∧ i ≠ j then !g.adj i j else g.adj i j) =
    (if i = v ∨ j = v then false
      else if i ∈ g.toZXGraph.neighbours v ∧ j ∈ g.toZXGraph.neighbours v ∧ i ≠ j
        then !g.adj i j else g.adj i j)
  by_cases h1 : i = v ∨ j = v
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : g.adj v i = true ∧ g.adj v j = true ∧ i ≠ j
    · rw [ite_eq_left h2, ite_eq_left (show i ∈ g.toZXGraph.neighbours v ∧
        j ∈ g.toZXGraph.neighbours v ∧ i ≠ j from
        ⟨(mem_neighbours_iff _ _ _).2 h2.1, (mem_neighbours_iff _ _ _).2 h2.2.1, h2.2.2⟩)]
    · rw [ite_eq_right h2, ite_eq_right (show ¬ (i ∈ g.toZXGraph.neighbours v ∧
        j ∈ g.toZXGraph.neighbours v ∧ i ≠ j) from fun hc =>
        h2 ⟨(mem_neighbours_iff _ _ _).1 hc.1, (mem_neighbours_iff _ _ _).1 hc.2.1, hc.2.2⟩)]

/-- The residue step's phase is the rule's, as `graphDenote` reads it. The two
    differ by a multiple of `2π`, which the exponential does not see. -/
lemma expPhase_lcResidueShift (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    (d : Fin 8) (k : Fin g.numInterior) :
    Complex.exp (Complex.I * (phaseOfResidue ((lcResidueShift g v d).phase k) : ℝ)) =
      Complex.exp (Complex.I *
        ((g.toZXGraph.localComplementShift v (phaseOfResidue d)).phase k : ℝ)) := by
  rw [ZXGraph.localComplementShift_phase]
  show Complex.exp (Complex.I *
      ((phaseOfResidue (if g.adj v (vertexOfInterior g k) then g.phase k + d
        else g.phase k)) : ℝ)) =
    Complex.exp (Complex.I *
      ((if g.adj v (vertexOfInterior g k) then phaseOfResidue (g.phase k) + phaseOfResidue d
        else phaseOfResidue (g.phase k)) : ℝ))
  by_cases hn : g.adj v (vertexOfInterior g k)
  · rw [ite_eq_left hn, ite_eq_left hn, expPhase_phaseOfResidue_add]
    push_cast
    rw [mul_add, Complex.exp_add]
  · rw [ite_eq_right hn, ite_eq_right hn]

/-- **The residue step is the rule's step.** A residue shift `d` denotes what
    `localComplementShift` at `phaseOfResidue d` denotes, so a step taken on the
    computable representation is a step of the calculus. -/
theorem graphDenote_lcResidueShift (g : ResGraph m n)
    (v : Fin (m + n + g.numInterior)) (d : Fin 8) :
    graphDenote (lcResidueShift g v d).toZXGraph =
      graphDenote (g.toZXGraph.localComplementShift v (phaseOfResidue d)) :=
  graphDenote_congr_exp _ _ rfl (fun i j => lcResidueShift_adj_eq g v i j d _)
    (fun w hw =>
      expPhase_lcResidueShift g v d (interiorIndex (lcResidueShift g v d).toZXGraph w hw))

/-- **A step at a residue-`2` site preserves the denotation up to a nonzero
    scalar.** `lcResidue` shifts by `-(π/2)`, which is `(LC)` at a `π/2`
    vertex. -/
theorem graphEquiv_lcResidue (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    (hv : IsLCResidueSite g v) (h1 : residueAt g v = 2) :
    ZXGraph.GraphEquiv (graphDenote (lcResidue g v).toZXGraph) (graphDenote g.toZXGraph) := by
  have hint : g.toZXGraph.isInterior v := hv.1
  have hph : g.toZXGraph.phase (interiorIndex g.toZXGraph v hint) = Real.pi / 2 := by
    rw [ResGraph.toZXGraph_phase, phaseOfResidue_eq_pi_div_two]
    rw [residueAt, dite_eq_left hv.1] at h1
    exact h1
  show ZXGraph.GraphEquiv (graphDenote (lcResidueShift g v 6).toZXGraph) _
  rw [graphDenote_lcResidueShift]
  exact localComplementLC_preserves_clifford g.toZXGraph v hint hph (fun w hw => hv.2.1 w hw)

/-- **The mirror: a step at a residue-`6` site.** `lcResidueNeg` shifts by
    `π/2`, which is the rule the calculus applies at a `-(π/2)` vertex. -/
theorem graphEquiv_lcResidueNeg (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    (hv : IsLCResidueSite g v) (h3 : residueAt g v = 6) :
    ZXGraph.GraphEquiv (graphDenote (lcResidueNeg g v).toZXGraph)
      (graphDenote g.toZXGraph) := by
  have hint : g.toZXGraph.isInterior v := hv.1
  have hph : g.toZXGraph.phase (interiorIndex g.toZXGraph v hint) = -(Real.pi / 2) := by
    rw [ResGraph.toZXGraph_phase, phaseOfResidue_eq_neg_pi_div_two]
    rw [residueAt, dite_eq_left hv.1] at h3
    exact h3
  show ZXGraph.GraphEquiv (graphDenote (lcResidueShift g v 2).toZXGraph) _
  rw [graphDenote_lcResidueShift]
  exact localComplementLCneg_preserves_clifford g.toZXGraph v hint hph
    (fun w hw => hv.2.1 w hw)

/-- **Every site admits a sound step.** A site's residue is `1` or `3`, and each
    has its rule, so the reduction never stalls at a site it found. -/
theorem exists_graphEquiv_step (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    (hv : IsLCResidueSite g v) :
    ∃ g' : ResGraph m n,
      ZXGraph.GraphEquiv (graphDenote g'.toZXGraph) (graphDenote g.toZXGraph) := by
  rcases hv.2.2.2 with h | h
  · exact ⟨lcResidue g v, graphEquiv_lcResidue g v hv h⟩
  · exact ⟨lcResidueNeg g v, graphEquiv_lcResidueNeg g v hv h⟩

/-! ## Materialising the adjacency

A rewrite builds its adjacency as a function of the previous graph's, so after
`k` rewrites a single lookup re-enters the chain; `pivotResidue` reads the
adjacency five times per query, and one lookup after `k` pivots costs `5 ^ k`.
`tabulate` reads the adjacency out of an array instead, and `tabulate_eq` says
the graph is unchanged, so a reduction that tabulates between steps is equal to
the one that does not and inherits its soundness. -/

/-- The adjacency as a nested array, indexed by vertex. -/
def adjTable (g : ResGraph m n) : Array (Array Bool) :=
  Array.ofFn (n := m + n + g.numInterior) fun i =>
    Array.ofFn (n := m + n + g.numInterior) fun j => g.adj i j

/-- Reading an adjacency table. Out of range is `false`, which the bounds rule
    out. -/
def adjOfTable {N : ℕ} (t : Array (Array Bool)) (i j : Fin N) : Bool :=
  (t.getD i.val #[]).getD j.val false

theorem adjOfTable_adjTable (g : ResGraph m n)
    (i j : Fin (m + n + g.numInterior)) :
    adjOfTable (N := m + n + g.numInterior) (adjTable g) i j = g.adj i j := by
  simp [adjOfTable, adjTable, Array.getD_eq_getD_getElem?]

/-- The graph with its adjacency read from a table. -/
def tabulate (g : ResGraph m n) : ResGraph m n where
  numInterior := g.numInterior
  phase := g.phase
  adj := adjOfTable (N := m + n + g.numInterior) (adjTable g)
  adj_symm := by
    intro i j
    rw [adjOfTable_adjTable, adjOfTable_adjTable]; exact g.adj_symm i j
  adj_irrefl := by
    intro i; rw [adjOfTable_adjTable]; exact g.adj_irrefl i

/-- **Tabulating changes nothing.** -/
theorem tabulate_eq (g : ResGraph m n) : tabulate g = g := by
  obtain ⟨N, ph, adj, hs, hi⟩ := g
  show ResGraph.mk N ph (adjOfTable _) _ _ = _
  congr 1
  funext i j
  exact adjOfTable_adjTable (ResGraph.mk N ph adj hs hi) i j

/-! ## The reduction -/

/-- One step at a site: the rule its residue calls for. -/
def stepAt (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) : ResGraph m n :=
  if residueAt g v = 2 then lcResidue g v else lcResidueNeg g v

theorem graphEquiv_stepAt (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    (hv : IsLCResidueSite g v) :
    ZXGraph.GraphEquiv (graphDenote (stepAt g v).toZXGraph) (graphDenote g.toZXGraph) := by
  rw [stepAt]
  split_ifs with h
  · exact graphEquiv_lcResidue g v hv h
  · refine graphEquiv_lcResidueNeg g v hv ?_
    rcases hv.2.2.2 with h1 | h3
    · exact absurd h1 h
    · exact h3

/-- **The reduction.** Fire an available site until none is left or the fuel runs
    out. Both stopping conditions are honest: exhaustion means
    `findLCSite` found nothing, and running out of fuel returns what it has. -/
def reduce : ℕ → ResGraph m n → ResGraph m n
  | 0, g => g
  | k + 1, g =>
    match findLCSite g with
    | none => g
    | some v => reduce k (tabulate (stepAt g v))

/-- **The reduction preserves the denotation up to a nonzero scalar**, however
    many steps it takes. -/
theorem graphEquiv_reduce (k : ℕ) (g : ResGraph m n) :
    ZXGraph.GraphEquiv (graphDenote (reduce k g).toZXGraph) (graphDenote g.toZXGraph) := by
  induction k generalizing g with
  | zero => exact GraphEquiv.refl _
  | succ k ih =>
    rw [reduce]
    cases hf : findLCSite g with
    | none => exact GraphEquiv.refl _
    | some v =>
      show GraphEquiv (graphDenote (reduce k (tabulate (stepAt g v))).toZXGraph) _
      rw [tabulate_eq]
      exact GraphEquiv.trans (ih (stepAt g v))
        (graphEquiv_stepAt g v (isLCResidueSite_of_findLCSite g hf))

/-! ## The batched reduction

`reduce` rebuilds the `V × V` adjacency table after every step. A step at `u`
changes the table only in the rows of `u` and of its neighbours, and a pass of
steps whose closed neighbourhoods are pairwise disjoint touches each row at
most once, so a whole pass costs at most one rebuild. `TabGraph` carries the
adjacency and the residues as arrays, `lcTable` rewrites the touched rows, and
`TabGraph.lcStep` is the step on that representation; `TabGraph.toRes_lcStep`
says it is `lcStep` on the graph the arrays describe.

Each step re-runs the site test on the graph in front of it and fires only
where the test passes, so a pass is a sequence of steps at sites whatever list
of vertices it is given; the greedy `findLCSites` only decides which sites fire
in the same pass. -/

/-- The step at vertex `u` when `u` is a site, and the graph itself otherwise.
    The vertex is a natural number, so that the argument type does not mention
    the graph. -/
def lcStep (g : ResGraph m n) (u : ℕ) : ResGraph m n :=
  if h : u < m + n + g.numInterior then
    if isLCSiteB g ⟨u, h⟩ then stepAt g ⟨u, h⟩ else g
  else g

/-- **A step preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_lcStep (g : ResGraph m n) (u : ℕ) :
    GraphEquiv (graphDenote (lcStep g u).toZXGraph) (graphDenote g.toZXGraph) := by
  rw [lcStep]
  split_ifs with h hs
  · exact graphEquiv_stepAt g ⟨u, h⟩ (isLCResidueSite_of_isLCSiteB g ⟨u, h⟩ hs)
  · exact GraphEquiv.refl _
  · exact GraphEquiv.refl _

/-- The steps at each vertex of a list, in order. -/
def lcBatch (g : ResGraph m n) (us : List ℕ) : ResGraph m n :=
  us.foldl lcStep g

/-- **A pass preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_lcBatch (g : ResGraph m n) (us : List ℕ) :
    GraphEquiv (graphDenote (lcBatch g us).toZXGraph) (graphDenote g.toZXGraph) := by
  induction us generalizing g with
  | nil => exact GraphEquiv.refl _
  | cons u rest ih =>
    show GraphEquiv (graphDenote (lcBatch (lcStep g u) rest).toZXGraph) _
    exact GraphEquiv.trans (ih (lcStep g u)) (graphEquiv_lcStep g u)

/-- Reading an array built by `Array.ofFn` at an index of its range. -/
lemma getD_ofFn {α : Type} {k : ℕ} (f : Fin k → α) (i : Fin k) (d : α) :
    (Array.ofFn f).getD i.val d = f i := by
  simp [Array.getD_eq_getD_getElem?]

/-- A residue graph whose adjacency and residues are read from arrays. -/
structure TabGraph (m n : ℕ) where
  /-- Number of interior vertices. -/
  numInterior : ℕ
  /-- The residue of each interior vertex's phase, by interior index. -/
  phases : Array (Fin 8)
  /-- The adjacency, by vertex. -/
  table : Array (Array Bool)
  /-- The table reads symmetrically. -/
  symm : ∀ i j : Fin (m + n + numInterior), adjOfTable table i j = adjOfTable table j i
  /-- The table reads no self-loops. -/
  irrefl : ∀ i : Fin (m + n + numInterior), adjOfTable table i i = false

/-- The residue graph the arrays describe. -/
def TabGraph.toRes (t : TabGraph m n) : ResGraph m n where
  numInterior := t.numInterior
  phase := fun i => t.phases.getD i.val 0
  adj := adjOfTable t.table
  adj_symm := t.symm
  adj_irrefl := t.irrefl

/-- The arrays of a residue graph. -/
def ResGraph.toTab (g : ResGraph m n) : TabGraph m n where
  numInterior := g.numInterior
  phases := Array.ofFn g.phase
  table := adjTable g
  symm := fun i j => by rw [adjOfTable_adjTable, adjOfTable_adjTable]; exact g.adj_symm i j
  irrefl := fun i => by rw [adjOfTable_adjTable]; exact g.adj_irrefl i

/-- **Building the arrays changes nothing.** -/
theorem toRes_toTab (g : ResGraph m n) : g.toTab.toRes = g := by
  obtain ⟨N, ph, adj, hs, hi⟩ := g
  show ResGraph.mk N _ _ _ _ = _
  congr 1
  · funext i; exact getD_ofFn ph i 0
  · funext i j; exact adjOfTable_adjTable (ResGraph.mk N ph adj hs hi) i j

/-- Local complementation at `u` on an adjacency table of `N` rows: row `u` is
    cleared, the row of each neighbour of `u` is rebuilt, and every other row
    is kept. -/
def lcTable (t : Array (Array Bool)) (N u : ℕ) : Array (Array Bool) :=
  let row := t.getD u #[]
  Array.ofFn (n := N) fun i =>
    if i.val = u then Array.replicate N false
    else if row.getD i.val false then
      Array.ofFn (n := N) fun j =>
        if j.val = u then false
        else if row.getD j.val false = true ∧ i ≠ j then !(t.getD i.val #[]).getD j.val false
        else (t.getD i.val #[]).getD j.val false
    else t.getD i.val #[]

/-- The rewritten table reads as `lcResidueShift`'s adjacency. -/
theorem adjOfTable_lcTable {N : ℕ} (t : Array (Array Bool))
    (hs : ∀ i j : Fin N, adjOfTable t i j = adjOfTable t j i) (u i j : Fin N) :
    adjOfTable (lcTable t N u.val) i j =
      if i = u ∨ j = u then false
      else if adjOfTable t u i = true ∧ adjOfTable t u j = true ∧ i ≠ j then !adjOfTable t i j
      else adjOfTable t i j := by
  have hrow : ∀ a : Fin N, (t.getD u.val #[]).getD a.val false = adjOfTable t u a :=
    fun a => rfl
  show ((lcTable t N u.val).getD i.val #[]).getD j.val false = _
  rw [lcTable, getD_ofFn]
  simp only [hrow]
  by_cases hiu : i = u
  · subst hiu
    rw [ite_eq_left rfl, ite_eq_left (Or.inl rfl)]
    simp
  · rw [ite_eq_right (fun h => hiu (Fin.ext h))]
    by_cases hju : j = u
    · subst hju
      rw [ite_eq_left (Or.inr rfl)]
      split_ifs with hn
      · rw [getD_ofFn, ite_eq_left rfl]
      · show adjOfTable t i j = false
        rw [hs]
        simpa using hn
    · rw [ite_eq_right (show ¬ (i = u ∨ j = u) from fun h => h.elim hiu hju)]
      by_cases hn : adjOfTable t u i = true
      · rw [ite_eq_left hn, getD_ofFn, ite_eq_right (fun h => hju (Fin.ext h))]
        by_cases hc : adjOfTable t u j = true ∧ i ≠ j
        · rw [ite_eq_left hc, ite_eq_left (show adjOfTable t u i = true ∧ adjOfTable t u j = true ∧ i ≠ j
            from ⟨hn, hc.1, hc.2⟩)]
          rfl
        · rw [ite_eq_right hc, ite_eq_right (show ¬ (adjOfTable t u i = true ∧ adjOfTable t u j = true ∧
            i ≠ j) from fun h => hc ⟨h.2.1, h.2.2⟩)]
          rfl
      · rw [ite_eq_right hn, ite_eq_right (show ¬ (adjOfTable t u i = true ∧ adjOfTable t u j = true ∧
          i ≠ j) from fun h => hn h.1)]
        rfl

/-- Local complementation at `u` with residue shift `d`, on the arrays. -/
def lcShiftT (t : TabGraph m n) (u : Fin (m + n + t.numInterior)) (d : Fin 8) :
    TabGraph m n where
  numInterior := t.numInterior
  phases := Array.ofFn (n := t.numInterior) fun i =>
    if adjOfTable t.table u (vertexOfInterior t.toRes i) then t.phases.getD i.val 0 + d
    else t.phases.getD i.val 0
  table := lcTable t.table (m + n + t.numInterior) u.val
  symm := fun i j => by
    rw [adjOfTable_lcTable t.table t.symm, adjOfTable_lcTable t.table t.symm]
    exact (lcResidueShift t.toRes u d).adj_symm i j
  irrefl := fun i => by
    rw [adjOfTable_lcTable t.table t.symm]
    exact (lcResidueShift t.toRes u d).adj_irrefl i

/-- **The array step is the residue step.** -/
theorem toRes_lcShiftT (t : TabGraph m n) (u : Fin (m + n + t.numInterior))
    (d : Fin 8) : (lcShiftT t u d).toRes = lcResidueShift t.toRes u d := by
  show ResGraph.mk t.numInterior _ _ _ _ = ResGraph.mk t.numInterior _ _ _ _
  congr 1
  · funext i; exact getD_ofFn _ i 0
  · funext i j; exact adjOfTable_lcTable t.table t.symm u i j

/-- The step at vertex `u` on the arrays: `lcStep` on the graph they describe. -/
def lcStepT (t : TabGraph m n) (u : ℕ) : TabGraph m n :=
  if h : u < m + n + t.numInterior then
    if isLCSiteB t.toRes ⟨u, h⟩ then
      if residueAt t.toRes ⟨u, h⟩ = 2 then lcShiftT t ⟨u, h⟩ 6 else lcShiftT t ⟨u, h⟩ 2
    else t
  else t

theorem toRes_lcStepT (t : TabGraph m n) (u : ℕ) :
    (lcStepT t u).toRes = lcStep t.toRes u := by
  rw [lcStepT, lcStep]
  show _ = if h : u < m + n + t.numInterior then
      if isLCSiteB t.toRes ⟨u, h⟩ then stepAt t.toRes ⟨u, h⟩ else t.toRes
    else t.toRes
  split_ifs with h hs hr
  · rw [stepAt, ite_eq_left hr]; exact toRes_lcShiftT t ⟨u, h⟩ 6
  · rw [stepAt, ite_eq_right hr]; exact toRes_lcShiftT t ⟨u, h⟩ 2
  · rfl
  · rfl

/-- **A pass on the arrays is the pass on the graph they describe.** -/
theorem toRes_foldl_lcStepT (t : TabGraph m n) (us : List ℕ) :
    (us.foldl lcStepT t).toRes = lcBatch t.toRes us := by
  induction us generalizing t with
  | nil => rfl
  | cons u rest ih =>
    show (rest.foldl lcStepT (lcStepT t u)).toRes = lcBatch (lcStep t.toRes u) rest
    rw [ih, toRes_lcStepT]

/-- The neighbours of `u`. -/
def neighbourList (g : ResGraph m n) (u : Fin (m + n + g.numInterior)) :
    List (Fin (m + n + g.numInterior)) :=
  (List.finRange (m + n + g.numInterior)).filter (fun w => g.adj u w)

/-- Whether some vertex of a list is marked. -/
def anyClaimed {N : ℕ} (claimed : Array Bool) (vs : List (Fin N)) : Bool :=
  vs.any (fun w => claimed.getD w.val false)

/-- Mark every vertex of a list. -/
def claimAll {N : ℕ} (claimed : Array Bool) (vs : List (Fin N)) : Array Bool :=
  vs.foldl (fun c w => c.setIfInBounds w.val true) claimed

/-- Scan the candidate vertices, keeping a site when neither it nor any of its
    neighbours is marked, and marking it and its neighbours when it is kept. -/
def findLCSitesFrom (g : ResGraph m n) :
    List (Fin (m + n + g.numInterior)) → Array Bool → List ℕ
  | [], _ => []
  | u :: rest, claimed =>
    if claimed.getD u.val false then findLCSitesFrom g rest claimed
    else if isLCSiteB g u then
      let nb := neighbourList g u
      if anyClaimed claimed nb then findLCSitesFrom g rest claimed
      else u.val :: findLCSitesFrom g rest (claimAll (claimed.setIfInBounds u.val true) nb)
    else findLCSitesFrom g rest claimed

/-- A set of sites whose closed neighbourhoods are pairwise disjoint, taken
    greedily in vertex order. -/
def findLCSites (g : ResGraph m n) : List ℕ :=
  findLCSitesFrom g (List.finRange (m + n + g.numInterior))
    (Array.replicate (m + n + g.numInterior) false)

/-- **Fire the rule a pass at a time until no site is left**, or the fuel runs
    out, on the arrays. The fuel counts passes. -/
def reduceBatchT : ℕ → TabGraph m n → TabGraph m n
  | 0, t => t
  | k + 1, t =>
    match findLCSites t.toRes with
    | [] => t
    | us => reduceBatchT k (us.foldl lcStepT t)

/-- **The batched loop on the arrays preserves the denotation up to a nonzero
    scalar.** -/
theorem graphEquiv_reduceBatchT (k : ℕ) (t : TabGraph m n) :
    GraphEquiv (graphDenote (reduceBatchT k t).toRes.toZXGraph)
      (graphDenote t.toRes.toZXGraph) := by
  induction k generalizing t with
  | zero => exact GraphEquiv.refl _
  | succ k ih =>
    rw [reduceBatchT]
    cases hf : findLCSites t.toRes with
    | nil => exact GraphEquiv.refl _
    | cons u us =>
      show GraphEquiv (graphDenote
        (reduceBatchT k ((u :: us).foldl lcStepT t)).toRes.toZXGraph) _
      refine GraphEquiv.trans (ih _) ?_
      rw [toRes_foldl_lcStepT]
      exact graphEquiv_lcBatch t.toRes (u :: us)

/-- **Fire the rule a pass at a time until no site is left**, or the fuel runs
    out. The fuel counts passes, not steps. -/
def reduceBatch (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  (reduceBatchT k g.toTab).toRes

/-- **The batched loop preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_reduceBatch (k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (reduceBatch k g).toZXGraph) (graphDenote g.toZXGraph) := by
  have h := graphEquiv_reduceBatchT k g.toTab
  rw [toRes_toTab] at h
  exact h

/-! ## The one-site order on the arrays

The rules are confluent only up to the order the sites fire in, and the graph
`reduce` reaches — the lowest site first, every time — is the one the
downstream counts are pinned to. `reduceOrderedT` fires the same sites in the
same order on `TabGraph`: a step at `u` changes whether a vertex is a site only
inside `N[u]`, so the next search starts at the least vertex of `N[u]` rather
than at `0`, and no site below that point can have appeared.
`toRes_reduceOrderedT` says the two loops agree. -/

/-- The site test at a natural-number index, `false` out of range. -/
def siteAtNat (g : ResGraph m n) (w : ℕ) : Bool :=
  if h : w < m + n + g.numInterior then isLCSiteB g ⟨w, h⟩ else false

/-- No vertex below `p` is a site. -/
def NoSiteBelow (g : ResGraph m n) (p : ℕ) : Prop := ∀ w, w < p → siteAtNat g w = false

/-- The first site at or above `p`. -/
def scanLC (g : ResGraph m n) (p : ℕ) : Option (Fin (m + n + g.numInterior)) :=
  ((List.finRange (m + n + g.numInterior)).drop p).find? (fun v => isLCSiteB g v)

/-- When nothing below `p` is a site, the scan from `p` is the search. -/
theorem scanLC_eq_findLCSite (g : ResGraph m n) (p : ℕ) (h : NoSiteBelow g p) :
    scanLC g p = findLCSite g := by
  rw [scanLC, findLCSite]
  conv_rhs => rw [← List.take_append_drop p (List.finRange (m + n + g.numInterior))]
  rw [List.find?_append]
  have hnone : ((List.finRange (m + n + g.numInterior)).take p).find?
      (fun v => isLCSiteB g v) = none := by
    rw [List.find?_eq_none]
    intro v hv
    obtain ⟨i, hi, hiv⟩ := List.mem_take_iff_getElem.1 hv
    have hi' : i < p ∧ i < m + n + g.numInterior := by simpa using hi
    have := h i hi'.1
    rw [siteAtNat, dite_eq_left hi'.2] at this
    rw [List.getElem_finRange] at hiv
    subst hiv
    simpa using this
  rw [hnone, Option.none_or]

/-- Nothing below what the search returns is a site. -/
theorem isLCSiteB_eq_false_of_lt_findLCSite (g : ResGraph m n)
    {u : Fin (m + n + g.numInterior)} (h : findLCSite g = some u)
    (w : Fin (m + n + g.numInterior)) (hw : w.val < u.val) : isLCSiteB g w = false := by
  rw [findLCSite, List.find?_eq_some_iff_getElem] at h
  obtain ⟨-, i, hi, hiu, hb⟩ := h
  rw [List.getElem_finRange] at hiu
  have hwi : w.val < i := by rw [← hiu] at hw; simpa using hw
  have := hb w.val (by simpa using hwi)
  rw [List.getElem_finRange] at this
  simpa using this

lemma foldl_min_le_init (l : List ℕ) (a : ℕ) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact (ih (min a x)).trans (Nat.min_le_left a x)

lemma foldl_min_le_of_mem {l : List ℕ} {x : ℕ} (a : ℕ) (hx : x ∈ l) : l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => exact absurd hx (List.not_mem_nil)
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (foldl_min_le_init l (min a x)).trans (Nat.min_le_right a x)
    · exact ih (min a y) hx

lemma mem_neighbourList (g : ResGraph m n) (u w : Fin (m + n + g.numInterior)) :
    w ∈ neighbourList g u ↔ g.adj u w = true := by
  rw [neighbourList, List.mem_filter]
  exact ⟨fun h => of_decide_eq_true (by simpa using h.2),
    fun h => ⟨List.mem_finRange w, by simpa using h⟩⟩

/-- The least vertex of the closed neighbourhood of `u`. -/
def rewindLC (g : ResGraph m n) (u : Fin (m + n + g.numInterior)) : ℕ :=
  ((neighbourList g u).map Fin.val).foldl min u.val

lemma rewindLC_le (g : ResGraph m n) (u : Fin (m + n + g.numInterior)) :
    rewindLC g u ≤ u.val :=
  foldl_min_le_init _ _

/-- A vertex below the rewind point is neither `u` nor a neighbour of `u`. -/
lemma not_adj_of_lt_rewindLC (g : ResGraph m n) (u w : Fin (m + n + g.numInterior))
    (hw : w.val < rewindLC g u) : w ≠ u ∧ g.adj u w = false := by
  refine ⟨fun h => ?_, ?_⟩
  · subst h; exact absurd (rewindLC_le g w) (Nat.not_le.2 hw)
  · cases hadj : g.adj u w
    · rfl
    · have hmem : w.val ∈ (neighbourList g u).map Fin.val :=
        List.mem_map.2 ⟨w, (mem_neighbourList g u w).2 hadj, rfl⟩
      exact absurd (foldl_min_le_of_mem u.val hmem) (Nat.not_le.2 hw)

/-- A step at `u` does not change whether a vertex outside `N[u]` is a site. -/
lemma isLCSiteB_lcResidueShift_of_not_adj (g : ResGraph m n)
    (u w : Fin (m + n + g.numInterior)) (d : Fin 8) (hwu : w ≠ u) (hadj : g.adj u w = false) :
    isLCSiteB (lcResidueShift g u d) w = isLCSiteB g w := by
  have hrow : ∀ z : Fin (m + n + g.numInterior), (lcResidueShift g u d).adj w z = g.adj w z := by
    intro z
    rw [lcResidueShift_adj]
    by_cases hz : z = u
    · subst hz; rw [ite_eq_left (Or.inr rfl), g.adj_symm, hadj]
    · rw [ite_eq_right (not_or.2 ⟨hwu, hz⟩),
        ite_eq_right (fun h => by rw [hadj] at h; exact Bool.false_ne_true h.1)]
  have hres : residueAt (lcResidueShift g u d) w = residueAt g w := by
    rw [residueAt, residueAt]
    split_ifs with h
    · show (if g.adj u (vertexOfInterior g ⟨w.val - (m + n), _⟩) then _ else _) = _
      have hv : vertexOfInterior g ⟨w.val - (m + n), by have := w.isLt; omega⟩ = w :=
        Fin.ext (by show m + n + (w.val - (m + n)) = w.val; omega)
      rw [hv, hadj]
      rfl
    · rfl
  show (decide (m + n ≤ w.val) &&
      (List.finRange (m + n + g.numInterior)).all
        (fun z => !(lcResidueShift g u d).adj w z || decide (m + n ≤ z.val)) &&
      (List.finRange (m + n + g.numInterior)).any (fun z => (lcResidueShift g u d).adj w z) &&
      (decide (residueAt (lcResidueShift g u d) w = 2) ||
        decide (residueAt (lcResidueShift g u d) w = 6))) = isLCSiteB g w
  simp only [isLCSiteB, hrow, hres]

/-- The step at a site does not change whether a vertex outside its closed
    neighbourhood is a site. -/
lemma siteAtNat_stepAt (g : ResGraph m n) (u : Fin (m + n + g.numInterior)) (w : ℕ)
    (hw : ∀ h : w < m + n + g.numInterior, (⟨w, h⟩ : Fin _) ≠ u ∧ g.adj u ⟨w, h⟩ = false) :
    siteAtNat (stepAt g u) w = siteAtNat g w := by
  rw [stepAt]
  split_ifs
  · show (if h : w < m + n + g.numInterior then isLCSiteB (lcResidueShift g u 6) ⟨w, h⟩
      else false) = _
    rw [siteAtNat]
    split_ifs with h
    · exact isLCSiteB_lcResidueShift_of_not_adj g u ⟨w, h⟩ 6 (hw h).1 (hw h).2
    · rfl
  · show (if h : w < m + n + g.numInterior then isLCSiteB (lcResidueShift g u 2) ⟨w, h⟩
      else false) = _
    rw [siteAtNat]
    split_ifs with h
    · exact isLCSiteB_lcResidueShift_of_not_adj g u ⟨w, h⟩ 2 (hw h).1 (hw h).2
    · rfl

/-- **`reduce`'s order on the arrays.** Fire the lowest site, then search again
    from the least vertex of its closed neighbourhood. The fuel counts steps. -/
def reduceOrderedT : ℕ → ℕ → TabGraph m n → TabGraph m n
  | 0, _, t => t
  | k + 1, p, t =>
    match scanLC t.toRes p with
    | none => t
    | some u => reduceOrderedT k (rewindLC t.toRes u) (lcStepT t u.val)

/-- **The ordered loop on the arrays is `reduce`.** -/
theorem toRes_reduceOrderedT (k : ℕ) : ∀ (p : ℕ) (t : TabGraph m n), NoSiteBelow t.toRes p →
    (reduceOrderedT k p t).toRes = reduce k t.toRes := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro p t hp
    rw [reduceOrderedT, reduce, scanLC_eq_findLCSite _ _ hp]
    cases hf : findLCSite t.toRes with
    | none => rfl
    | some u =>
      have hsite : isLCSiteB t.toRes u = true := by
        rw [findLCSite] at hf; exact List.find?_some hf
      have hstep : (lcStepT t u.val).toRes = stepAt t.toRes u := by
        rw [toRes_lcStepT, lcStep, dite_eq_left u.isLt]
        simp only [Fin.eta, hsite, ite_true]
      show (reduceOrderedT k (rewindLC t.toRes u) (lcStepT t u.val)).toRes =
        reduce k (tabulate (stepAt t.toRes u))
      rw [tabulate_eq, ih _ _ ?_, hstep]
      intro w hw
      rw [hstep, siteAtNat_stepAt t.toRes u w (fun h => not_adj_of_lt_rewindLC _ u ⟨w, h⟩ hw),
        siteAtNat]
      split_ifs with h
      · exact isLCSiteB_eq_false_of_lt_findLCSite _ hf ⟨w, h⟩
          (lt_of_lt_of_le hw (rewindLC_le _ u))
      · rfl

/-- **`reduce` on the arrays.** -/
def reduceOrdered (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  (reduceOrderedT k 0 g.toTab).toRes

/-- **The ordered loop is `reduce`.** -/
theorem reduceOrdered_eq (k : ℕ) (g : ResGraph m n) : reduceOrdered k g = reduce k g := by
  rw [reduceOrdered, toRes_reduceOrderedT k 0 _ (fun w hw => absurd hw (Nat.not_lt_zero _)),
    toRes_toTab]

/-! ## Comparison -/

/-- Two stabilizer graphs compare equal when they have the same interior count
    and, under that identification, the same adjacency and the same residues. -/
def ResGraph.beq (g h : ResGraph m n) : Bool :=
  if e : h.numInterior = g.numInterior then
    (decide (∀ i j : Fin (m + n + g.numInterior),
        g.adj i j = h.adj (Fin.cast (by omega) i) (Fin.cast (by omega) j)) &&
      decide (∀ i : Fin g.numInterior, g.phase i = h.phase (Fin.cast e.symm i)))
  else false

/-- **Graphs that compare equal denote the same matrix.** The converse is
    completeness and is not claimed. -/
theorem beq_sound (g h : ResGraph m n) (hb : g.beq h = true) :
    graphDenote g.toZXGraph = graphDenote h.toZXGraph := by
  rw [ResGraph.beq] at hb
  split_ifs at hb with e
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hb
    obtain ⟨hadj, hphase⟩ := hb
    refine graphDenote_congr_shared g.toZXGraph h.toZXGraph e (fun i j => hadj i j)
      (fun v hv => ?_)
    exact congrArg phaseOfResidue (hphase (interiorIndex g.toZXGraph v hv))

end CatCrypt.Quantum.ZXGraph
