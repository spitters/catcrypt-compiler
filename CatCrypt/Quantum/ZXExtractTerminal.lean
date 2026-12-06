/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXExtract
public import CatCrypt.Quantum.ZXWires

/-!
# The extractor's terminal test

`isTerminal` is the Boolean test the frontier extractor stops at, and
`IsWires` is the shape `graphDenote_wires` reads the identity off. This file
connects the two and shows that `zeroIsolated` preserves the denotation up to
a nonzero scalar.

`isTerminal` tests the adjacency and the residues of the frontier spiders, not
the residues of the isolated interior vertices. An isolated spider at residue
`r` is the scalar `1 + e^{i r π/4}`, which is `0` at residue `4`. So a
terminal graph is `IsWires` when its isolated residues are `0`
(`isTerminal_isWires`), and denotes the identity up to a nonzero scalar when
none of them is `4` (`graphDenote_of_isTerminal`), which is the test
`zeroIsolated` runs before resetting them.

## Main results

* `preWires_of_isTerminal` — the shape `isTerminal` tests, as a `Prop`.
* `isTerminal_isWires` — a terminal graph whose isolated residues are `0` is
  `IsWires`, with the frontier map `frontOf`.
* `graphEquiv_zeroIsolated` — `zeroIsolated` preserves the denotation up to a
  nonzero scalar.
* `graphDenote_of_isTerminal` — a terminal graph with no isolated residue `4`
  denotes the identity up to a nonzero scalar.
* `graphDenote_of_zeroIsolated_isTerminal` — the graph `zeroIsolated` returns,
  when terminal, denotes the identity up to a nonzero scalar.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

variable {n : ℕ}

/-! ## Residues and phases -/

/-- The exponential of a residue's phase is `-1` only at residue `4`. -/
lemma expPhase_phaseOfResidue_ne_neg_one {k : Fin 8} (hk : k ≠ 4) :
    Complex.exp (Complex.I * (phaseOfResidue k : ℝ)) ≠ -1 := by
  intro h
  have h4 : zeta8 ^ 4 = -1 := by
    have e := expPhase_phaseOfResidue 4
    rw [show ((4 : Fin 8).val : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast] at e
    rw [← e]
    show Complex.exp (Complex.I * (Real.pi : ℂ)) = -1
    rw [mul_comm, Complex.exp_pi_mul_I]
  rw [expPhase_phaseOfResidue, zpow_natCast] at h
  have h1 : zeta8 ^ (k.val + 4) = 1 := by rw [pow_add, h, h4]; ring
  rw [← zpow_natCast, zeta8_zpow_natCast, Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have hm' := congrArg Complex.im hm
  simp at hm'
  have hR : ((k.val : ℝ) + 4) * Real.pi = 8 * (m : ℝ) * Real.pi := by linarith
  have hR' : (k.val : ℝ) + 4 = 8 * (m : ℝ) := mul_right_cancel₀ Real.pi_ne_zero hR
  have hZ : (k.val : ℤ) + 4 = 8 * m := by exact_mod_cast hR'
  have hlt := k.isLt
  have hne : k.val ≠ 4 := fun e => hk (Fin.ext e)
  omega

/-! ## The wire ends and the neighbour list, on residue graphs -/

lemma outV_toZXGraph (g : ResGraph n n) (q : Fin n) : outV g.toZXGraph q = outIdx g q := rfl

lemma inV_toZXGraph (g : ResGraph n n) (q : Fin n) : inV g.toZXGraph q = inIdx g q := rfl

lemma nbrList_eq_nil_iff (g : ResGraph n n) (v : Fin (n + n + g.numInterior)) :
    nbrList g v = [] ↔ ∀ z, g.adj v z = false := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp only [mem_nbrList, Bool.not_eq_true]

/-- What `frontOf` returning `f` says: `f` is the only neighbour of wire `q`'s
    output, and it is interior. -/
lemma frontOf_eq_some {g : ResGraph n n} {q : Fin n} {f : Fin (n + n + g.numInterior)}
    (h : frontOf g q = some f) : nbrList g (outIdx g q) = [f] ∧ n + n ≤ f.val := by
  rcases hl : nbrList g (outIdx g q) with _ | ⟨a, _ | ⟨b, l⟩⟩ <;>
    simp only [frontOf, hl] at h <;> (try cases h)
  split_ifs at h with ha
  cases h
  exact ⟨rfl, ha⟩

/-- Wire `q`'s output is joined to its frontier spider and nothing else. -/
lemma adj_outIdx_iff {g : ResGraph n n} {q : Fin n} {f : Fin (n + n + g.numInterior)}
    (h : frontOf g q = some f) (z : Fin (n + n + g.numInterior)) :
    g.adj (outIdx g q) z = true ↔ z = f := by
  rw [← mem_nbrList, (frontOf_eq_some h).1, List.mem_singleton]

lemma mem_liveVertices (g : ResGraph n n) (v : Fin (n + n + g.numInterior)) :
    v ∈ liveVertices g ↔ n + n ≤ v.val ∧ ∃ z, g.adj v z = true := by
  rw [liveVertices, List.mem_filter]
  simp [List.eq_nil_iff_forall_not_mem, mem_nbrList]

/-! ## The shape `isTerminal` tests -/

/-- The shape `isTerminal` tests, as a `Prop` on the residue graph: `f q` is an
    interior spider at residue `0` whose neighbours are exactly wire `q`'s two
    ends, every other interior vertex is isolated, and no edge joins two
    boundary vertices. `IsWires` adds that the isolated residues are `0`. -/
structure PreWires (g : ResGraph n n) (f : Fin n → Fin (n + n + g.numInterior)) : Prop where
  interior : ∀ q, n + n ≤ (f q).val
  residue_zero : ∀ q, residueAt g (f q) = 0
  nbrs : ∀ q z, g.adj (f q) z = true ↔ (z = outIdx g q ∨ z = inIdx g q)
  rest_isolated : ∀ v, n + n ≤ v.val → (∀ q, v ≠ f q) → ∀ z, g.adj v z = false
  boundary : ∀ u z, ¬ n + n ≤ u.val → ¬ n + n ≤ z.val → g.adj u z = false

/-- The clauses of `isTerminal`, decoded. -/
lemma isTerminal_decode (g : ResGraph n n) (h : isTerminal g = true) :
    (∀ v : Fin (n + n + g.numInterior),
        n + n ≤ v.val ∨ ∀ z, g.adj v z = true → n + n ≤ z.val) ∧
    (∀ q, (frontOf g q).isSome = true) ∧
    (∀ q f, frontOf g q = some f → residueAt g f = 0 ∧
      (∀ z, g.adj f z = true → z = outIdx g q ∨ z = inIdx g q) ∧ (nbrList g f).length = 2) ∧
    (∀ v : Fin (n + n + g.numInterior), n + n ≤ v.val → (∃ z, g.adj v z = true) →
      ∃ q, frontOf g q = some v) := by
  simp only [isTerminal, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨⟨hA, hB⟩, hC⟩, -⟩, hE⟩ := h
  refine ⟨fun v => ?_, fun q => ?_, fun q f hf => ?_, fun v hv hz => ?_⟩
  · rcases Bool.or_eq_true_iff.1 (hA v) with h1 | h1
    · exact Or.inl (of_decide_eq_true h1)
    · exact Or.inr fun z hz => of_decide_eq_true (List.all_eq_true.1 h1 z ((mem_nbrList g v z).2 hz))
  · exact hB (frontOf g q) (List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩)
  · have hq := hC q
    rw [hf] at hq
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hq
    obtain ⟨⟨hr, hn⟩, hl⟩ := hq
    exact ⟨hr, fun z hz => hn z ((mem_nbrList g f z).2 hz), hl⟩
  · have hv' := hE v ((mem_liveVertices g v).2 ⟨hv, hz⟩)
    simp only [List.contains_iff_mem, List.mem_map, List.mem_finRange, true_and] at hv'
    exact hv'

/-- A terminal graph has the shape `PreWires`, with the frontier map `frontOf`. -/
theorem preWires_of_isTerminal (g : ResGraph n n) (h : isTerminal g = true) :
    ∃ f : Fin n → Fin (n + n + g.numInterior), PreWires g f := by
  obtain ⟨hA, hB, hC, hE⟩ := isTerminal_decode g h
  refine ⟨fun q => (frontOf g q).get (hB q), ?_⟩
  have hf : ∀ q, frontOf g q = some ((frontOf g q).get (hB q)) :=
    fun q => (Option.some_get (hB q)).symm
  refine ⟨fun q => (frontOf_eq_some (hf q)).2, fun q => (hC q _ (hf q)).1, fun q z => ?_,
    fun v hv hne z => ?_, fun u z hu hz => ?_⟩
  · obtain ⟨-, hsub, hlen⟩ := hC q _ (hf q)
    have hperm : List.Perm (nbrList g ((frontOf g q).get (hB q))) [outIdx g q, inIdx g q] := by
      refine ((nodup_nbrList g _).subperm ?_).perm_of_length_le (by simp [hlen])
      intro z hz
      rcases hsub z ((mem_nbrList g _ z).1 hz) with rfl | rfl <;> simp
    rw [← mem_nbrList, hperm.mem_iff, List.mem_cons, List.mem_singleton]
  · by_cases hz : g.adj v z = true
    · obtain ⟨q, hq⟩ := hE v hv ⟨z, hz⟩
      exact absurd (Option.some.inj ((Option.some_get (hB q)).trans hq)).symm (hne q)
    · simpa using hz
  · by_cases hadj : g.adj u z = true
    · rcases hA u with h1 | h1
      · exact absurd h1 hu
      · exact absurd (h1 z hadj) hz
    · simpa using hadj

/-- `PreWires` with zero isolated residues is `IsWires`. -/
theorem isWires_of_preWires (g : ResGraph n n) (f : Fin n → Fin (n + n + g.numInterior))
    (hp : PreWires g f)
    (hiso : ∀ v, n + n ≤ v.val → (∀ z, g.adj v z = false) → residueAt g v = 0) :
    IsWires g.toZXGraph f where
  interior q := hp.interior q
  phase_zero q := by
    show phaseOfResidue (g.phase (interiorIndex g.toZXGraph (f q) (hp.interior q))) = 0
    rw [← residueAt_eq_phase g (hp.interior q), hp.residue_zero q]
    rfl
  injective := by
    intro q r hqr
    have h1 : g.adj (f q) (outIdx g r) = true := by
      rw [hqr]; exact (hp.nbrs r _).2 (Or.inl rfl)
    rcases (hp.nbrs q _).1 h1 with h | h
    · exact (outV_injective g.toZXGraph h).symm
    · exact absurd h (outV_ne_inV g.toZXGraph r q)
  nbrs q z := hp.nbrs q z
  rest_isolated v hv hne z := hp.rest_isolated v hv hne z
  rest_phase v hv hne := by
    show phaseOfResidue (g.phase (interiorIndex g.toZXGraph v hv)) = 0
    rw [← residueAt_eq_phase g hv, hiso v hv (hp.rest_isolated v hv hne)]
    rfl
  boundary u z hu hz := hp.boundary u z hu hz

/-- A terminal graph whose isolated interior residues are `0` is `IsWires`,
    with the frontier map `frontOf`. -/
theorem isTerminal_isWires (g : ResGraph n n) (h : isTerminal g = true)
    (hiso : ∀ v, n + n ≤ v.val → (∀ z, g.adj v z = false) → residueAt g v = 0) :
    ∃ f : Fin n → Fin g.toZXGraph.totalVertices, IsWires g.toZXGraph f := by
  obtain ⟨f, hp⟩ := preWires_of_isTerminal g h
  exact ⟨f, isWires_of_preWires g f hp hiso⟩

/-! ## Resetting the isolated residues -/

/-- The residue graph with the residue of every interior vertex whose index is
    in `l` set to `0`: the fold of `zeroPhaseR` over `l`, in closed form. -/
def zeroListR (g : ResGraph n n) (l : List ℕ) : ResGraph n n where
  numInterior := g.numInterior
  phase := fun i => if n + n + i.val ∈ l then 0 else g.phase i
  adj := g.adj
  adj_symm := g.adj_symm
  adj_irrefl := g.adj_irrefl

lemma foldl_zeroPhaseR_eq_zeroListR (l : List ℕ) : ∀ g : ResGraph n n,
    l.foldl zeroPhaseR g = zeroListR g l := by
  induction l with
  | nil =>
    intro g
    obtain ⟨N, ph, adj, hs, hi⟩ := g
    show ResGraph.mk N ph adj hs hi
      = ResGraph.mk N (fun i => if n + n + i.val ∈ ([] : List ℕ) then 0 else ph i) adj hs hi
    congr 1
  | cons v l ih =>
    intro g
    rw [List.foldl_cons, ih]
    obtain ⟨N, ph, adj, hs, hi⟩ := g
    show ResGraph.mk N
        (fun i => if n + n + i.val ∈ l then 0 else if n + n + i.val = v then 0 else ph i) adj hs hi
      = ResGraph.mk N (fun i => if n + n + i.val ∈ v :: l then 0 else ph i) adj hs hi
    congr 1
    funext i
    by_cases h1 : n + n + i.val ∈ l
    · rw [ite_eq_left h1, ite_eq_left (List.mem_cons_of_mem _ h1)]
    · rw [ite_eq_right h1]
      by_cases h2 : n + n + i.val = v
      · rw [ite_eq_left h2, ite_eq_left (List.mem_cons.2 (Or.inl h2))]
      · rw [ite_eq_right h2, ite_eq_right (fun hm => (List.mem_cons.1 hm).elim h2 h1)]

lemma residueAt_zeroPhaseR (g : ResGraph n n) (v : ℕ) (w : Fin (n + n + g.numInterior)) :
    residueAt (zeroPhaseR g v) w = if w.val = v then 0 else residueAt g w := by
  by_cases hw : n + n ≤ w.val
  · simp only [residueAt, dite_eq_left hw]
    show (if n + n + (w.val - (n + n)) = v then (0 : Fin 8) else g.phase ⟨w.val - (n + n), _⟩) = _
    by_cases hv : w.val = v
    · rw [ite_eq_left (by omega), ite_eq_left hv]
    · rw [ite_eq_right (by omega), ite_eq_right hv]
  · simp only [residueAt, dite_eq_right hw]
    split_ifs <;> rfl

lemma residueAt_zeroListR (g : ResGraph n n) (l : List ℕ) (w : Fin (n + n + g.numInterior)) :
    residueAt (zeroListR g l) w = if w.val ∈ l then 0 else residueAt g w := by
  by_cases hw : n + n ≤ w.val
  · simp only [residueAt, dite_eq_left hw]
    show (if n + n + (w.val - (n + n)) ∈ l then (0 : Fin 8) else g.phase ⟨w.val - (n + n), _⟩) = _
    by_cases hv : w.val ∈ l
    · rw [ite_eq_left (by rwa [show n + n + (w.val - (n + n)) = w.val by omega]), ite_eq_left hv]
    · rw [ite_eq_right (by rwa [show n + n + (w.val - (n + n)) = w.val by omega]), ite_eq_right hv]
  · simp only [residueAt, dite_eq_right hw]
    split_ifs <;> rfl

/-- Resetting an isolated interior residue other than `4` changes the
    denotation by a nonzero scalar. -/
lemma graphEquiv_zeroPhaseR (g : ResGraph n n) (v : Fin (n + n + g.numInterior))
    (hv : n + n ≤ v.val) (hiso : ∀ z, g.adj v z = false) (h4 : residueAt g v ≠ 4) :
    GraphEquiv (graphDenote g.toZXGraph) (graphDenote (zeroPhaseR g v.val).toZXGraph) := by
  have hph : Complex.exp (Complex.I * g.toZXGraph.phase (interiorIndex g.toZXGraph v hv)) ≠ -1 := by
    show Complex.exp (Complex.I *
      (phaseOfResidue (g.phase (interiorIndex g.toZXGraph v hv)) : ℝ)) ≠ -1
    rw [← residueAt_eq_phase g hv]
    exact expPhase_phaseOfResidue_ne_neg_one h4
  obtain ⟨k, hk, hkeq⟩ := graphEquiv_zeroPhase g.toZXGraph v hv hiso hph
  refine ⟨k, hk, ?_⟩
  rw [hkeq]
  refine congrArg (fun M => k • M)
    (graphDenote_congr_shared _ _ rfl (fun i j => rfl) (fun w hw => ?_))
  show (if n + n + (interiorIndex g.toZXGraph w hw).val = v.val then (0 : ℝ)
      else phaseOfResidue (g.phase (interiorIndex g.toZXGraph w hw)))
    = phaseOfResidue (if n + n + (interiorIndex g.toZXGraph w hw).val = v.val then 0
      else g.phase (interiorIndex g.toZXGraph w hw))
  split_ifs <;> rfl

/-- Resetting a list of isolated interior residues, none of them `4`, changes
    the denotation by a nonzero scalar. -/
lemma graphEquiv_foldl_zeroPhaseR (l : List ℕ) : ∀ g : ResGraph n n,
    (∀ v ∈ l, ∃ w : Fin (n + n + g.numInterior), w.val = v ∧ n + n ≤ w.val ∧
      (∀ z, g.adj w z = false) ∧ residueAt g w ≠ 4) →
    GraphEquiv (graphDenote g.toZXGraph) (graphDenote (l.foldl zeroPhaseR g).toZXGraph) := by
  induction l with
  | nil => intro g _; exact GraphEquiv.refl _
  | cons v l ih =>
    intro g hl
    obtain ⟨w, hwv, hint, hiso, h4⟩ := hl v (List.mem_cons_self ..)
    subst hwv
    rw [List.foldl_cons]
    refine GraphEquiv.trans (graphEquiv_zeroPhaseR g w hint hiso h4) (ih (zeroPhaseR g w.val) ?_)
    intro u hu
    obtain ⟨w', hw'u, hint', hiso', h4'⟩ := hl u (List.mem_cons_of_mem _ hu)
    refine ⟨w', hw'u, hint', hiso', ?_⟩
    rw [residueAt_zeroPhaseR]
    split_ifs
    · decide
    · exact h4'

/-- The isolated interior vertices, the list `zeroIsolated` resets. -/
def isolatedList (g : ResGraph n n) : List (Fin (n + n + g.numInterior)) :=
  (List.finRange (n + n + g.numInterior)).filter
    (fun v => decide (n + n ≤ v.val) && (nbrList g v).isEmpty)

lemma mem_isolatedList (g : ResGraph n n) (v : Fin (n + n + g.numInterior)) :
    v ∈ isolatedList g ↔ n + n ≤ v.val ∧ ∀ z, g.adj v z = false := by
  rw [isolatedList, List.mem_filter, ← nbrList_eq_nil_iff]
  simp

/-- What `zeroIsolated` returning `g'` says: no isolated interior residue is
    `4`, and `g'` is `g` with the isolated interior residues reset. -/
lemma zeroIsolated_eq_some {g g' : ResGraph n n} (h : zeroIsolated g = some g') :
    (∀ v ∈ isolatedList g, residueAt g v ≠ 4) ∧
      g' = ((isolatedList g).map Fin.val).foldl zeroPhaseR g := by
  simp only [zeroIsolated] at h
  split_ifs at h with hany
  refine ⟨fun v hv h4 => hany ?_, (Option.some.inj h).symm⟩
  exact List.any_eq_true.2 ⟨v, hv, by rw [h4]; rfl⟩

/-- When no isolated interior residue is `4`, `zeroIsolated` answers. -/
lemma zeroIsolated_eq_some_of_ne_four (g : ResGraph n n)
    (h4 : ∀ v, n + n ≤ v.val → (∀ z, g.adj v z = false) → residueAt g v ≠ 4) :
    zeroIsolated g = some (((isolatedList g).map Fin.val).foldl zeroPhaseR g) := by
  simp only [zeroIsolated]
  rw [ite_eq_right]
  · rfl
  · intro hany
    obtain ⟨v, hv, hv4⟩ := List.any_eq_true.1 hany
    obtain ⟨hint, hiso⟩ := (mem_isolatedList g v).1 hv
    exact h4 v hint hiso (beq_iff_eq.1 hv4)

/-- **`zeroIsolated` preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_zeroIsolated (g g' : ResGraph n n) (h : zeroIsolated g = some g') :
    GraphEquiv (graphDenote g.toZXGraph) (graphDenote g'.toZXGraph) := by
  obtain ⟨h4, rfl⟩ := zeroIsolated_eq_some h
  refine graphEquiv_foldl_zeroPhaseR _ g fun v hv => ?_
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
  obtain ⟨hint, hiso⟩ := (mem_isolatedList g w).1 hw
  exact ⟨w, rfl, hint, hiso, h4 w hw⟩

/-- Resetting residues at vertices other than the frontier spiders keeps the
    shape `PreWires`. -/
lemma preWires_zeroListR (g : ResGraph n n) (f : Fin n → Fin (n + n + g.numInterior))
    (hp : PreWires g f) (l : List ℕ) (hl : ∀ q, (f q).val ∉ l) :
    PreWires (zeroListR g l) f where
  interior := hp.interior
  residue_zero q := by
    rw [residueAt_zeroListR, ite_eq_right (hl q)]
    exact hp.residue_zero q
  nbrs := hp.nbrs
  rest_isolated := hp.rest_isolated
  boundary := hp.boundary

/-- A frontier spider is not isolated, so it is not in `isolatedList`. -/
lemma preWires_val_not_mem_isolatedList (g : ResGraph n n)
    (f : Fin n → Fin (n + n + g.numInterior)) (hp : PreWires g f) (q : Fin n) :
    (f q).val ∉ (isolatedList g).map Fin.val := by
  intro hq
  obtain ⟨w, hw, hwq⟩ := List.mem_map.1 hq
  rw [Fin.ext hwq] at hw
  have hiso := ((mem_isolatedList g (f q)).1 hw).2 (outIdx g q)
  rw [(hp.nbrs q _).2 (Or.inl rfl)] at hiso
  exact Bool.noConfusion hiso

/-- After `zeroIsolated`, every isolated interior residue is `0`. -/
lemma residueAt_zeroListR_isolated (g : ResGraph n n) (v : Fin (n + n + g.numInterior))
    (hv : n + n ≤ v.val) (hiso : ∀ z, g.adj v z = false) :
    residueAt (zeroListR g ((isolatedList g).map Fin.val)) v = 0 := by
  rw [residueAt_zeroListR, ite_eq_left]
  exact List.mem_map_of_mem ((mem_isolatedList g v).2 ⟨hv, hiso⟩)

/-- **A terminal graph with no isolated residue `4` denotes the identity up to
    a nonzero scalar.** -/
theorem graphDenote_of_isTerminal (g : ResGraph n n) (h : isTerminal g = true)
    (h4 : ∀ v, n + n ≤ v.val → (∀ z, g.adj v z = false) → residueAt g v ≠ 4) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph = k • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  obtain ⟨f, hp⟩ := preWires_of_isTerminal g h
  obtain ⟨c, hc, hceq⟩ := graphEquiv_zeroIsolated g _ (zeroIsolated_eq_some_of_ne_four g h4)
  rw [foldl_zeroPhaseR_eq_zeroListR] at hceq
  have hw : IsWires (zeroListR g ((isolatedList g).map Fin.val)).toZXGraph f :=
    isWires_of_preWires (zeroListR g ((isolatedList g).map Fin.val)) f
      (preWires_zeroListR g f hp _ (preWires_val_not_mem_isolatedList g f hp))
      (fun v hv hiso => residueAt_zeroListR_isolated g v hv hiso)
  obtain ⟨k, hk, hkeq⟩ := graphDenote_wires _ f hw hw.boundary
  exact ⟨c * k, mul_ne_zero hc hk, by rw [hceq, hkeq, smul_smul]⟩

/-- A terminal graph on which `zeroIsolated` answers denotes the identity up to
    a nonzero scalar. -/
theorem graphDenote_of_isTerminal_zeroIsolated (g g' : ResGraph n n) (h : isTerminal g = true)
    (hz : zeroIsolated g = some g') :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g.toZXGraph = k • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :=
  graphDenote_of_isTerminal g h fun v hv hiso =>
    (zeroIsolated_eq_some hz).1 v ((mem_isolatedList g v).2 ⟨hv, hiso⟩)

/-- The graph `zeroIsolated` returns, when terminal, denotes the identity up to
    a nonzero scalar: its isolated interior residues are all `0`. -/
theorem graphDenote_of_zeroIsolated_isTerminal (g g' : ResGraph n n)
    (hz : zeroIsolated g = some g') (h : isTerminal g' = true) :
    ∃ k : ℂ, k ≠ 0 ∧ graphDenote g'.toZXGraph = k • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  obtain ⟨-, rfl⟩ := zeroIsolated_eq_some hz
  rw [foldl_zeroPhaseR_eq_zeroListR] at h ⊢
  obtain ⟨f, hp⟩ := preWires_of_isTerminal _ h
  have hw : IsWires (zeroListR g ((isolatedList g).map Fin.val)).toZXGraph f :=
    isWires_of_preWires (zeroListR g ((isolatedList g).map Fin.val)) f hp
      (fun v hv hiso => residueAt_zeroListR_isolated g v hv hiso)
  exact graphDenote_wires _ f hw hw.boundary

end CatCrypt.Quantum.ZXGraph
