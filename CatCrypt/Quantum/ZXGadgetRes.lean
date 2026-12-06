/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXGadget
public import CatCrypt.Quantum.ZXIdFuseRes
public import CatCrypt.Quantum.ZXPivotResidue
public import CatCrypt.Quantum.ZXFront
public meta import CatCrypt.Quantum.ZXGadget
public meta import CatCrypt.Quantum.ZXIdFuseRes
public meta import CatCrypt.Quantum.ZXPivotResidue
public meta import CatCrypt.Quantum.ZXFront

/-!
# Phase gadgets on residues

`ZXGadget` states the gadget rules over real phases, where a phase is a real and
the site tests are undecidable. On residues the same rules compute: a phase is a
member of `Fin 8`, gadget fusion adds two residues, and every side condition is
a Boolean test on the adjacency.

## Main definitions

* `gadgetizeR` — unfuse a vertex's residue onto a leg through a phase-`0` hub.
* `gadgetFuseR`, `gadgetFuseSiteB` — merge two gadgets on a shared hub
  neighbourhood, and the Boolean test for the merge's side conditions.
* `findGadgetFuseSite`, `gadgetFuseStep`, `gadgetFuseBatch` — the search for a
  pair of gadgets with the same hub neighbourhood, the guarded step, and a pass
  of such steps.
* `pivotGadgetStep`, `findPivotGadgetSites` — gadgetize a non-Clifford vertex
  and pivot on the edge to its Pauli neighbour, and the search for such edges.
* `boundarySplitR`, `pivotBoundaryStep`, `findPivotBoundarySites` — subdivide an
  edge with a boundary endpoint and pivot behind it.
* `gadgetLoop` — the three searches fired a pass at a time.
* `reduceGadgets` — the Clifford reduction, then `gadgetLoop`, then the identity
  rule that contracts each remaining one-neighbour gadget back to a phase.

## Main results

* `graphDenote_gadgetizeR` — gadgetizing on residues leaves the denotation
  unchanged.
* `tCount_gadgetizeR` — and leaves the T-count unchanged.
* `gadgetFuseSiteB_spec` — the Boolean test yields `IsGadgetFuseSite`.
* `graphEquiv_gadgetFuseR`, `tCount_gadgetFuseR_le` — fusion preserves the
  denotation up to a nonzero scalar and does not raise the T-count.
* `graphEquiv_gadgetLoop`, `tCount_gadgetLoop_le` — and so does the loop.
* `graphEquiv_reduceGadgets`, `tCount_reduceGadgets_le` — and so does the whole
  reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

variable {m n : ℕ}

/-! ## Gadgetizing on residues -/

/-- Adjacency of `gadgetizeR g v` at natural-number indices: the edges `{v, w}`
    and `{w, ℓ}` with `w = m + n + g.numInterior` and `ℓ = w + 1`, and the old
    adjacency elsewhere. -/
def gadgetAdjNatR (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) (a b : ℕ) : Bool :=
  if ((a = m + n + g.numInterior ∧ b = m + n + g.numInterior + 1) ∨
        (a = m + n + g.numInterior ∧ b = v.val)) ∨
      ((b = m + n + g.numInterior ∧ a = m + n + g.numInterior + 1) ∨
        (b = m + n + g.numInterior ∧ a = v.val)) then
    true
  else sAdjNat g a b

/-- **Unfuse the residue of `v` onto a gadget.** `v` goes to residue `0`; a hub
    of index `m + n + g.numInterior` at residue `0` is joined to `v`, and a leg
    of index `m + n + g.numInterior + 1` carrying `v`'s residue is joined to the
    hub. -/
def gadgetizeR (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) : ResGraph m n where
  numInterior := g.numInterior + 2
  phase := fun i =>
    if h : i.val < g.numInterior then (if m + n + i.val = v.val then 0 else g.phase ⟨i.val, h⟩)
    else if i.val = g.numInterior then 0 else residueAt g v
  adj := fun i j => gadgetAdjNatR g v i.val j.val
  adj_symm := fun i j => gadgetAdjNat_symm g.toZXGraph v i.val j.val
  adj_irrefl := fun i => gadgetAdjNat_irrefl g.toZXGraph v i.val

-- Unfolding the residue-graph transforms (and `toZXGraph`, `isInterior`) when
-- implicit arguments are checked lets the residue index type and the real
-- graph's `Fin … .totalVertices` be identified.
attribute [local implicit_reducible] ResGraph.toZXGraph ZXGraph.isInterior gadgetize
  gadgetizeR

@[simp] lemma gadgetizeR_numInterior (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) :
    (gadgetizeR g v).numInterior = g.numInterior + 2 := rfl

/-- **The residue gadgetization is the rule's gadgetization.** The fresh
    vertices carry residue `0`, which denotes phase `0`, and the leg carries the
    residue `v` carried, so the two graphs are equal outright. -/
theorem toZXGraph_gadgetizeR (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    (hv : g.toZXGraph.isInterior v) :
    (gadgetizeR g v).toZXGraph = gadgetize g.toZXGraph v hv := by
  have hres : residueAt g v = g.phase (interiorIndex g.toZXGraph v hv) := residueAt_eq_phase g hv
  show (⟨g.numInterior + 2, fun i => phaseOfResidue ((gadgetizeR g v).phase i), _, _, _⟩ :
      ZXGraph m n) = ⟨g.numInterior + 2, _, _, _, _⟩
  congr 1
  funext i
  show phaseOfResidue (if h : i.val < g.numInterior then
        (if m + n + i.val = v.val then 0 else g.phase ⟨i.val, h⟩)
      else if i.val = g.numInterior then 0 else residueAt g v)
    = if h : i.val < g.numInterior then
        (if m + n + i.val = v.val then 0 else phaseOfResidue (g.phase ⟨i.val, h⟩))
      else if i.val = g.numInterior then 0
      else phaseOfResidue (g.phase (interiorIndex g.toZXGraph v hv))
  rw [← hres]
  split_ifs <;> rfl

/-- **Gadgetizing on residues preserves the denotation exactly.** -/
theorem graphDenote_gadgetizeR (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    (hv : g.toZXGraph.isInterior v) :
    graphDenote (gadgetizeR g v).toZXGraph = graphDenote g.toZXGraph := by
  rw [toZXGraph_gadgetizeR g v hv, graphDenote_gadgetize]

/-- **Gadgetizing on residues preserves the denotation up to a nonzero
    scalar.** -/
theorem graphEquiv_gadgetizeR (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    (hv : g.toZXGraph.isInterior v) :
    GraphEquiv (graphDenote (gadgetizeR g v).toZXGraph) (graphDenote g.toZXGraph) := by
  rw [graphDenote_gadgetizeR g v hv]

/-! ### The T-count of a gadgetized graph

The gadget moves `v`'s residue to the leg and leaves `v` and the hub at `0`, so
the number of odd residues is unchanged. -/

lemma tAt_gadgetizeR_lt (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    {i : ℕ} (hi : i < g.numInterior) :
    tAt (gadgetizeR g v) i = if m + n + i = v.val then false else tAt g i := by
  have hi2 : i < g.numInterior + 2 := by omega
  have hph : (gadgetizeR g v).phase ⟨i, hi2⟩ =
      if m + n + i = v.val then 0 else g.phase ⟨i, hi⟩ := by
    show (if h : i < g.numInterior then (if m + n + i = v.val then 0 else g.phase ⟨i, h⟩)
      else _) = _
    rw [dite_eq_left hi]
  have hstep : (!decide (IsCliffordResidue ((gadgetizeR g v).phase ⟨i, hi2⟩)))
      = !decide (IsCliffordResidue (if m + n + i = v.val then 0 else g.phase ⟨i, hi⟩)) :=
    congrArg (fun r => !decide (IsCliffordResidue r)) hph
  rw [tAt]
  simp only [gadgetizeR_numInterior]
  rw [dite_eq_left hi2]
  refine hstep.trans ?_
  rw [tAt, dite_eq_left hi]
  split_ifs
  · decide
  · rfl

lemma tAt_gadgetizeR_hub (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) :
    tAt (gadgetizeR g v) g.numInterior = false := by
  have hlt : g.numInterior < g.numInterior + 2 := by omega
  have hph : (gadgetizeR g v).phase ⟨g.numInterior, hlt⟩ = 0 := by
    show (if h : g.numInterior < g.numInterior then _
      else if g.numInterior = g.numInterior then (0 : Fin 8) else residueAt g v) = _
    rw [dite_eq_right (lt_irrefl _), ite_eq_left rfl]
  have hstep : (!decide (IsCliffordResidue ((gadgetizeR g v).phase ⟨g.numInterior, hlt⟩)))
      = !decide (IsCliffordResidue (0 : Fin 8)) :=
    congrArg (fun r => !decide (IsCliffordResidue r)) hph
  rw [tAt]
  simp only [gadgetizeR_numInterior]
  rw [dite_eq_left hlt]
  refine hstep.trans ?_
  decide

lemma tAt_gadgetizeR_leg (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    (hv : m + n ≤ v.val) :
    tAt (gadgetizeR g v) (g.numInterior + 1) = tAt g (v.val - (m + n)) := by
  have hlt : g.numInterior + 1 < g.numInterior + 2 := by omega
  have hph : (gadgetizeR g v).phase ⟨g.numInterior + 1, hlt⟩ = residueAt g v := by
    show (if h : g.numInterior + 1 < g.numInterior then _
      else if g.numInterior + 1 = g.numInterior then (0 : Fin 8) else residueAt g v) = _
    rw [dite_eq_right (by omega), ite_eq_right (by omega)]
  have hstep : (!decide (IsCliffordResidue ((gadgetizeR g v).phase ⟨g.numInterior + 1, hlt⟩)))
      = !decide (IsCliffordResidue (residueAt g v)) :=
    congrArg (fun r => !decide (IsCliffordResidue r)) hph
  rw [tAt]
  simp only [gadgetizeR_numInterior]
  rw [dite_eq_left hlt]
  exact hstep.trans (tAt_of_interior g hv).symm

/-- **Gadgetizing leaves the T-count where it was.** -/
theorem tCount_gadgetizeR (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    (hv : m + n ≤ v.val) : tCount (gadgetizeR g v) = tCount g := by
  have hivlt : v.val - (m + n) < g.numInterior := interiorIdx_lt g hv
  have hiv : v.val - (m + n) ∈ Finset.range g.numInterior := Finset.mem_range.mpr hivlt
  have hzero : tAt (gadgetizeR g v) (v.val - (m + n)) = false := by
    rw [tAt_gadgetizeR_lt g v hivlt,
      ite_eq_left (show m + n + (v.val - (m + n)) = v.val from by omega)]
  have hother : ∀ j ∈ (Finset.range g.numInterior).erase (v.val - (m + n)),
      (if tAt (gadgetizeR g v) j then 1 else 0) = (if tAt g j then (1 : ℕ) else 0) := by
    intro j hj
    rw [tAt_gadgetizeR_lt g v (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)),
      ite_eq_right (show ¬ (m + n + j = v.val) from fun hh =>
        Finset.ne_of_mem_erase hj (by omega))]
  rw [tCount_eq_sum, tCount_eq_sum]
  simp only [gadgetizeR_numInterior]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, tAt_gadgetizeR_hub,
    tAt_gadgetizeR_leg g v hv, ← Finset.add_sum_erase _ _ hiv, ← Finset.add_sum_erase _ _ hiv,
    hzero, Finset.sum_congr rfl hother]
  cases tAt g (v.val - (m + n)) <;> simp
  omega

/-! ## Fusing two gadgets on residues -/

/-- The adjacency after the fusion: `w₂` and `ℓ₂` isolated, every other pair
    unchanged. -/
def gadgetFuseAdjR (g : ResGraph m n) (w₂ ℓ₂ i j : Fin (m + n + g.numInterior)) : Bool :=
  if i = w₂ ∨ j = w₂ ∨ i = ℓ₂ ∨ j = ℓ₂ then false else g.adj i j

/-- **Fuse two gadgets, on residues.** The leg `ℓ₁` carries the sum of the two
    leg residues; the hub `w₂` and the leg `ℓ₂` are isolated at residue `0`. -/
def gadgetFuseR (g : ResGraph m n) (ℓ₁ w₂ ℓ₂ : Fin (m + n + g.numInterior)) : ResGraph m n where
  numInterior := g.numInterior
  phase := fun i =>
    if m + n + i.val = ℓ₁.val then residueAt g ℓ₁ + residueAt g ℓ₂
    else if m + n + i.val = w₂.val ∨ m + n + i.val = ℓ₂.val then 0
    else g.phase i
  adj := gadgetFuseAdjR g w₂ ℓ₂
  adj_symm := gadgetFuseAdj_symm g.toZXGraph w₂ ℓ₂
  adj_irrefl := gadgetFuseAdj_irrefl g.toZXGraph w₂ ℓ₂

attribute [local implicit_reducible] gadgetFuseR

@[simp] lemma gadgetFuseR_numInterior (g : ResGraph m n)
    (ℓ₁ w₂ ℓ₂ : Fin (m + n + g.numInterior)) :
    (gadgetFuseR g ℓ₁ w₂ ℓ₂).numInterior = g.numInterior := rfl

/-- The two descriptions of the fused graph have the same denotation: the fused
    leg's residue is the sum of the two, which denotes the sum of the two
    phases modulo `2π`. -/
theorem graphDenote_gadgetFuseR (g : ResGraph m n) (ℓ₁ w₂ ℓ₂ : Fin (m + n + g.numInterior))
    (hℓ₁ : g.toZXGraph.isInterior ℓ₁) (hℓ₂ : g.toZXGraph.isInterior ℓ₂) :
    graphDenote (gadgetFuseR g ℓ₁ w₂ ℓ₂).toZXGraph
      = graphDenote (gadgetFuse g.toZXGraph ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂) := by
  have key : ∀ i : Fin g.numInterior,
      Complex.exp (Complex.I *
          ((phaseOfResidue
            (if m + n + i.val = ℓ₁.val then residueAt g ℓ₁ + residueAt g ℓ₂
              else if m + n + i.val = w₂.val ∨ m + n + i.val = ℓ₂.val then 0
              else g.phase i) : ℝ) : ℂ))
        = Complex.exp (Complex.I *
          ((if m + n + i.val = ℓ₁.val then
              phaseOfResidue (g.phase (interiorIndex g.toZXGraph ℓ₁ hℓ₁))
                + phaseOfResidue (g.phase (interiorIndex g.toZXGraph ℓ₂ hℓ₂))
            else if m + n + i.val = w₂.val ∨ m + n + i.val = ℓ₂.val then 0
            else phaseOfResidue (g.phase i) : ℝ) : ℂ)) := by
    intro i
    by_cases hva : m + n + i.val = ℓ₁.val
    · rw [ite_eq_left hva, ite_eq_left hva, residueAt_eq_phase g hℓ₁, residueAt_eq_phase g hℓ₂,
        expPhase_phaseOfResidue_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    · rw [ite_eq_right hva, ite_eq_right hva]
      by_cases hvu : m + n + i.val = w₂.val ∨ m + n + i.val = ℓ₂.val
      · rw [ite_eq_left hvu, ite_eq_left hvu]
        norm_num [phaseOfResidue]
      · rw [ite_eq_right hvu, ite_eq_right hvu]
  exact graphDenote_congr_exp _ _ rfl (fun i j => rfl) (fun v hv => key _)

/-! ### The site test -/

/-- The Boolean test for the fusion's side conditions: two interior hubs at
    residue `0`, each with an interior leg of degree one, the four vertices
    distinct where the rule requires it, and the two hubs adjacent to the same
    vertices apart from their legs. -/
def gadgetFuseSiteB (g : ResGraph m n) (w₁ ℓ₁ w₂ ℓ₂ : Fin (m + n + g.numInterior)) : Bool :=
  decide (m + n ≤ w₁.val) && decide (m + n ≤ w₂.val) &&
    decide (m + n ≤ ℓ₁.val) && decide (m + n ≤ ℓ₂.val) &&
    decide (residueAt g w₁ = 0) && decide (residueAt g w₂ = 0) &&
    decide (nbrList g ℓ₁ = [w₁]) && decide (nbrList g ℓ₂ = [w₂]) &&
    decide (w₁ ≠ w₂) && decide (ℓ₁ ≠ ℓ₂) && decide (w₁ ≠ ℓ₂) && decide (w₂ ≠ ℓ₁) &&
    (List.finRange (m + n + g.numInterior)).all
      (fun z => decide (z = ℓ₁) || decide (z = ℓ₂) || decide (g.adj w₁ z = g.adj w₂ z))

/-- **What the test certifies is a fusion site**, together with the second
    hub's residue, which the T-count argument reads. -/
theorem gadgetFuseSiteB_spec (g : ResGraph m n) (w₁ ℓ₁ w₂ ℓ₂ : Fin (m + n + g.numInterior))
    (h : gadgetFuseSiteB g w₁ ℓ₁ w₂ ℓ₂ = true) :
    IsGadgetFuseSite g.toZXGraph w₁ ℓ₁ w₂ ℓ₂ ∧ residueAt g w₂ = 0 := by
  rw [gadgetFuseSiteB] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨h, hall⟩ := h
  obtain ⟨h, hw₂ℓ₁⟩ := h
  obtain ⟨h, hw₁ℓ₂⟩ := h
  obtain ⟨h, hℓne⟩ := h
  obtain ⟨h, hwne⟩ := h
  obtain ⟨h, hl₂⟩ := h
  obtain ⟨h, hl₁⟩ := h
  obtain ⟨h, hr₂⟩ := h
  obtain ⟨h, hr₁⟩ := h
  obtain ⟨h, hi₄⟩ := h
  obtain ⟨h, hi₃⟩ := h
  obtain ⟨hi₁, hi₂⟩ := h
  have hleg : ∀ (ℓ w : Fin (m + n + g.numInterior)), nbrList g ℓ = [w] →
      ∀ z, (g.adj ℓ z = true ↔ z = w) := by
    intro ℓ w hl z
    rw [← mem_nbrList g ℓ z, hl]
    simp
  have hph : ∀ (w : Fin (m + n + g.numInterior)) (hw : g.toZXGraph.isInterior w),
      residueAt g w = 0 → g.toZXGraph.phase (interiorIndex g.toZXGraph w hw) = 0 := by
    intro w hw hr
    show phaseOfResidue (g.phase (interiorIndex g.toZXGraph w hw)) = 0
    rw [← residueAt_eq_phase g hw, hr]
    rfl
  refine ⟨?_, hr₂⟩
  exact
    { interior_w₁ := hi₁
      interior_w₂ := hi₂
      interior_ℓ₁ := hi₃
      interior_ℓ₂ := hi₄
      phase_w₁ := hph w₁ hi₁ hr₁
      phase_w₂ := hph w₂ hi₂ hr₂
      leg₁ := hleg ℓ₁ w₁ hl₁
      leg₂ := hleg ℓ₂ w₂ hl₂
      hub_ne := hwne
      leg_ne := hℓne
      w₁_ne_ℓ₂ := hw₁ℓ₂
      w₂_ne_ℓ₁ := hw₂ℓ₁
      nbrs := fun z hz₁ hz₂ =>
        (hall z (List.mem_finRange z)).elim
          (fun hh => hh.elim (fun h₁ => absurd h₁ hz₁) (fun h₂ => absurd h₂ hz₂)) id }

/-- **Gadget fusion on residues preserves the denotation up to a nonzero
    scalar.** -/
theorem graphEquiv_gadgetFuseR (g : ResGraph m n) {w₁ ℓ₁ w₂ ℓ₂ : Fin (m + n + g.numInterior)}
    (hs : IsGadgetFuseSite g.toZXGraph w₁ ℓ₁ w₂ ℓ₂) :
    GraphEquiv (graphDenote (gadgetFuseR g ℓ₁ w₂ ℓ₂).toZXGraph) (graphDenote g.toZXGraph) := by
  rw [graphDenote_gadgetFuseR g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂]
  exact hs.graphEquiv_gadgetFuse

/-! ### The T-count of a fusion

The surviving leg carries the sum of the two leg residues, and parity is
additive, so two non-Clifford legs become one Clifford leg and the count drops
by two. -/

lemma tAt_gadgetFuseR_of_ne (g : ResGraph m n) (ℓ₁ w₂ ℓ₂ : Fin (m + n + g.numInterior))
    (hw₂ : m + n ≤ w₂.val) (hpw₂ : residueAt g w₂ = 0) {i : ℕ} (hi : i < g.numInterior)
    (hi₁ : m + n + i ≠ ℓ₁.val) (hi₂ : m + n + i ≠ ℓ₂.val) :
    tAt (gadgetFuseR g ℓ₁ w₂ ℓ₂) i = tAt g i := by
  have hph : (gadgetFuseR g ℓ₁ w₂ ℓ₂).phase ⟨i, hi⟩ = g.phase ⟨i, hi⟩ := by
    show (if m + n + i = ℓ₁.val then residueAt g ℓ₁ + residueAt g ℓ₂
      else if m + n + i = w₂.val ∨ m + n + i = ℓ₂.val then 0 else g.phase ⟨i, hi⟩) = _
    rw [ite_eq_right hi₁]
    by_cases hiw : m + n + i = w₂.val
    · rw [ite_eq_left (Or.inl hiw)]
      have hidx : (⟨i, hi⟩ : Fin g.numInterior)
          = ⟨w₂.val - (m + n), interiorIdx_lt g hw₂⟩ := by
        apply Fin.ext; simp only; omega
      rw [hidx, ← show residueAt g w₂ = g.phase ⟨w₂.val - (m + n), interiorIdx_lt g hw₂⟩ from by
        rw [residueAt, dite_eq_left hw₂], hpw₂]
    · rw [ite_eq_right (show ¬ (m + n + i = w₂.val ∨ m + n + i = ℓ₂.val) from by
        rintro (hh | hh) <;> omega)]
  rw [tAt, tAt]
  simp only [gadgetFuseR_numInterior]
  rw [dite_eq_left hi, dite_eq_left hi]
  exact congrArg (fun r => !decide (IsCliffordResidue r)) hph

/-- **The fusion does not raise the T-count.** -/
theorem tCount_gadgetFuseR_le (g : ResGraph m n) (ℓ₁ w₂ ℓ₂ : Fin (m + n + g.numInterior))
    (hℓ₁ : m + n ≤ ℓ₁.val) (hw₂ : m + n ≤ w₂.val) (hℓ₂ : m + n ≤ ℓ₂.val)
    (hpw₂ : residueAt g w₂ = 0) (hne : ℓ₁ ≠ ℓ₂) :
    tCount (gadgetFuseR g ℓ₁ w₂ ℓ₂) ≤ tCount g := by
  set i₁ := ℓ₁.val - (m + n) with hi₁def
  set i₂ := ℓ₂.val - (m + n) with hi₂def
  have h₁lt : i₁ < g.numInterior := interiorIdx_lt g hℓ₁
  have h₂lt : i₂ < g.numInterior := interiorIdx_lt g hℓ₂
  have hne' : i₁ ≠ i₂ := fun hh => hne (Fin.ext (by omega))
  have h₁mem : i₁ ∈ Finset.range g.numInterior := Finset.mem_range.mpr h₁lt
  have h₂mem : i₂ ∈ (Finset.range g.numInterior).erase i₁ :=
    Finset.mem_erase.mpr ⟨fun hh => hne' hh.symm, Finset.mem_range.mpr h₂lt⟩
  have hA : tAt (gadgetFuseR g ℓ₁ w₂ ℓ₂) i₁ = xor (tAt g i₁) (tAt g i₂) := by
    have hph : (gadgetFuseR g ℓ₁ w₂ ℓ₂).phase ⟨i₁, h₁lt⟩ = residueAt g ℓ₁ + residueAt g ℓ₂ := by
      show (if m + n + i₁ = ℓ₁.val then residueAt g ℓ₁ + residueAt g ℓ₂ else _) = _
      rw [ite_eq_left (show m + n + i₁ = ℓ₁.val from by omega)]
    rw [tAt]
    simp only [gadgetFuseR_numInterior]
    rw [dite_eq_left h₁lt]
    refine (congrArg (fun r => !decide (IsCliffordResidue r)) hph).trans ?_
    rw [isCliffordResidue_add_xor, tAt_of_interior g hℓ₁, tAt_of_interior g hℓ₂]
  have hB : tAt (gadgetFuseR g ℓ₁ w₂ ℓ₂) i₂ = false := by
    have hph : (gadgetFuseR g ℓ₁ w₂ ℓ₂).phase ⟨i₂, h₂lt⟩ = 0 := by
      show (if m + n + i₂ = ℓ₁.val then residueAt g ℓ₁ + residueAt g ℓ₂
        else if m + n + i₂ = w₂.val ∨ m + n + i₂ = ℓ₂.val then 0 else _) = _
      rw [ite_eq_right (show ¬ (m + n + i₂ = ℓ₁.val) from by intro hh; exact hne' (by omega)),
        ite_eq_left (show m + n + i₂ = w₂.val ∨ m + n + i₂ = ℓ₂.val from Or.inr (by omega))]
    rw [tAt]
    simp only [gadgetFuseR_numInterior]
    rw [dite_eq_left h₂lt]
    refine (congrArg (fun r => !decide (IsCliffordResidue r)) hph).trans ?_
    decide
  rw [tCount_eq_sum, tCount_eq_sum]
  simp only [gadgetFuseR_numInterior]
  rw [← Finset.add_sum_erase _ _ h₁mem, ← Finset.add_sum_erase _ _ h₁mem,
    ← Finset.add_sum_erase _ _ h₂mem, ← Finset.add_sum_erase _ _ h₂mem,
    Finset.sum_congr rfl (fun j hj => by
      rw [tAt_gadgetFuseR_of_ne g ℓ₁ w₂ ℓ₂ hw₂ hpw₂
        (Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)))
        (show m + n + j ≠ ℓ₁.val from fun hh =>
          Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj) (by omega))
        (show m + n + j ≠ ℓ₂.val from fun hh =>
          Finset.ne_of_mem_erase hj (by omega))]),
    hA, hB]
  cases tAt g i₁ <;> cases tAt g i₂ <;> simp
  omega

/-! ## Reading a graph into tables

`tabulate` reads the adjacency into an array and keeps the phase as it stands.
A rewrite's phase is a closure over the graph beneath it, and `pivotResidue`'s
phase reads that graph's adjacency twice, so a stack of rewrites costs a descent
per phase query even after tabulating. `flattenR` reads both into arrays. -/

/-- The residues as an array, indexed by interior vertex. -/
def phaseTable (g : ResGraph m n) : Array (Fin 8) := Array.ofFn g.phase

/-- The graph with its residues read from a table and its adjacency from
    `adjTable`. -/
def flattenR (g : ResGraph m n) : ResGraph m n where
  numInterior := g.numInterior
  phase := fun i => (phaseTable g).getD i.val 0
  adj := adjOfTable (N := m + n + g.numInterior) (adjTable g)
  adj_symm := by
    intro i j
    rw [adjOfTable_adjTable, adjOfTable_adjTable]
    exact g.adj_symm i j
  adj_irrefl := by
    intro i
    rw [adjOfTable_adjTable]
    exact g.adj_irrefl i

/-- **Flattening changes nothing.** -/
theorem flattenR_eq (g : ResGraph m n) : flattenR g = g := by
  obtain ⟨N, ph, adj, hs, hi⟩ := g
  show ResGraph.mk N _ (adjOfTable _) _ _ = _
  congr 1
  · funext i
    exact getD_ofFn ph i 0
  · funext i j
    exact adjOfTable_adjTable (ResGraph.mk N ph adj hs hi) i j

@[simp] lemma tCount_flattenR (g : ResGraph m n) : tCount (flattenR g) = tCount g := by
  rw [flattenR_eq]

/-! ## The guarded steps

Each step re-runs its own site test against the graph in front of it and fires
only where that test passes, so soundness is per step and a whole pass can run
untabulated. -/

/-- Fuse the gadgets `(w₁, ℓ₁)` and `(w₂, ℓ₂)` when the test passes there. The
    vertices are natural numbers, so that the argument type does not mention the
    graph. -/
def gadgetFuseStep (g : ResGraph m n) (q : (ℕ × ℕ) × (ℕ × ℕ)) : ResGraph m n :=
  if h : q.1.1 < m + n + g.numInterior ∧ q.1.2 < m + n + g.numInterior ∧
      q.2.1 < m + n + g.numInterior ∧ q.2.2 < m + n + g.numInterior then
    if gadgetFuseSiteB g ⟨q.1.1, h.1⟩ ⟨q.1.2, h.2.1⟩ ⟨q.2.1, h.2.2.1⟩ ⟨q.2.2, h.2.2.2⟩ then
      gadgetFuseR g ⟨q.1.2, h.2.1⟩ ⟨q.2.1, h.2.2.1⟩ ⟨q.2.2, h.2.2.2⟩
    else g
  else g

/-- **A fusion step preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_gadgetFuseStep (g : ResGraph m n) (q : (ℕ × ℕ) × (ℕ × ℕ)) :
    GraphEquiv (graphDenote (gadgetFuseStep g q).toZXGraph) (graphDenote g.toZXGraph) := by
  rw [gadgetFuseStep]
  split_ifs with h hs
  · exact graphEquiv_gadgetFuseR g (gadgetFuseSiteB_spec g _ _ _ _ hs).1
  · exact GraphEquiv.refl _
  · exact GraphEquiv.refl _

/-- **A fusion step does not raise the T-count.** -/
theorem tCount_gadgetFuseStep_le (g : ResGraph m n) (q : (ℕ × ℕ) × (ℕ × ℕ)) :
    tCount (gadgetFuseStep g q) ≤ tCount g := by
  rw [gadgetFuseStep]
  split_ifs with h hs
  · obtain ⟨hsite, hres⟩ := gadgetFuseSiteB_spec g _ _ _ _ hs
    exact tCount_gadgetFuseR_le g _ _ _ hsite.interior_ℓ₁ hsite.interior_w₂
      hsite.interior_ℓ₂ hres hsite.leg_ne
  · exact le_rfl
  · exact le_rfl

/-- Fuse at each entry of a list, in order, rebuilding the adjacency table after
    each. A rewrite is a closure over the graph beneath it, so an untabulated
    stack multiplies the cost of every adjacency query; a table rebuild is one
    quadratic pass and flattens the stack. -/
def gadgetFuseBatch (g : ResGraph m n) (qs : List ((ℕ × ℕ) × (ℕ × ℕ))) : ResGraph m n :=
  qs.foldl (fun h q => flattenR (gadgetFuseStep h q)) g

/-- **A fusion pass preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_gadgetFuseBatch (g : ResGraph m n) (qs : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    GraphEquiv (graphDenote (gadgetFuseBatch g qs).toZXGraph) (graphDenote g.toZXGraph) := by
  induction qs generalizing g with
  | nil => exact GraphEquiv.refl _
  | cons q rest ih =>
    show GraphEquiv
      (graphDenote (gadgetFuseBatch (flattenR (gadgetFuseStep g q)) rest).toZXGraph) _
    rw [flattenR_eq]
    exact GraphEquiv.trans (ih (gadgetFuseStep g q)) (graphEquiv_gadgetFuseStep g q)

/-- **A fusion pass does not raise the T-count.** -/
theorem tCount_gadgetFuseBatch_le (g : ResGraph m n) (qs : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    tCount (gadgetFuseBatch g qs) ≤ tCount g := by
  induction qs generalizing g with
  | nil => exact le_rfl
  | cons q rest ih =>
    show tCount (gadgetFuseBatch (flattenR (gadgetFuseStep g q)) rest) ≤ tCount g
    rw [flattenR_eq]
    exact le_trans (ih (gadgetFuseStep g q)) (tCount_gadgetFuseStep_le g q)

/-- An old vertex at the gadgetized index type. -/
def gadgetCastR (g : ResGraph m n) (v w : Fin (m + n + g.numInterior)) :
    Fin (m + n + (gadgetizeR g v).numInterior) :=
  ⟨w.val, by have := w.isLt; show w.val < m + n + (g.numInterior + 2); omega⟩

/-- Gadgetize the vertex `p.2` and pivot on the edge from `p.1` to it, when the
    pivot's site test passes on the gadgetized graph. -/
def pivotGadgetStep (g : ResGraph m n) (p : ℕ × ℕ) : ResGraph m n :=
  if h : p.1 < m + n + g.numInterior ∧ p.2 < m + n + g.numInterior ∧ m + n ≤ p.2 then
    if isPivotSiteB (gadgetizeR g ⟨p.2, h.2.1⟩)
        (gadgetCastR g ⟨p.2, h.2.1⟩ ⟨p.1, h.1⟩) (gadgetCastR g ⟨p.2, h.2.1⟩ ⟨p.2, h.2.1⟩) then
      pivotResidue (gadgetizeR g ⟨p.2, h.2.1⟩)
        (gadgetCastR g ⟨p.2, h.2.1⟩ ⟨p.1, h.1⟩) (gadgetCastR g ⟨p.2, h.2.1⟩ ⟨p.2, h.2.1⟩)
    else g
  else g

/-- **A pivot-gadget step preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_pivotGadgetStep (g : ResGraph m n) (p : ℕ × ℕ) :
    GraphEquiv (graphDenote (pivotGadgetStep g p).toZXGraph) (graphDenote g.toZXGraph) := by
  rw [pivotGadgetStep]
  split_ifs with h hs
  · exact GraphEquiv.trans
      (graphEquiv_pivotResidue _ _ _ (isPivotResidueSite_of_isPivotSiteB _ _ _ hs))
      (graphEquiv_gadgetizeR g ⟨p.2, h.2.1⟩ h.2.2)
  · exact GraphEquiv.refl _
  · exact GraphEquiv.refl _

/-- **A pivot-gadget step leaves the T-count where it was.** -/
theorem tCount_pivotGadgetStep_le (g : ResGraph m n) (p : ℕ × ℕ) :
    tCount (pivotGadgetStep g p) ≤ tCount g := by
  rw [pivotGadgetStep]
  split_ifs with h hs
  · exact le_of_eq ((tCount_pivotResidue _ _ _).trans (tCount_gadgetizeR g ⟨p.2, h.2.1⟩ h.2.2))
  · exact le_rfl
  · exact le_rfl

/-- Pivot-gadget at each pair of a list, in order, rebuilding the adjacency
    table after each. -/
def pivotGadgetBatch (g : ResGraph m n) (ps : List (ℕ × ℕ)) : ResGraph m n :=
  ps.foldl (fun h p => flattenR (pivotGadgetStep h p)) g

/-- **A pivot-gadget pass preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_pivotGadgetBatch (g : ResGraph m n) (ps : List (ℕ × ℕ)) :
    GraphEquiv (graphDenote (pivotGadgetBatch g ps).toZXGraph) (graphDenote g.toZXGraph) := by
  induction ps generalizing g with
  | nil => exact GraphEquiv.refl _
  | cons p rest ih =>
    show GraphEquiv
      (graphDenote (pivotGadgetBatch (flattenR (pivotGadgetStep g p)) rest).toZXGraph) _
    rw [flattenR_eq]
    exact GraphEquiv.trans (ih (pivotGadgetStep g p)) (graphEquiv_pivotGadgetStep g p)

/-- **A pivot-gadget pass does not raise the T-count.** -/
theorem tCount_pivotGadgetBatch_le (g : ResGraph m n) (ps : List (ℕ × ℕ)) :
    tCount (pivotGadgetBatch g ps) ≤ tCount g := by
  induction ps generalizing g with
  | nil => exact le_rfl
  | cons p rest ih =>
    show tCount (pivotGadgetBatch (flattenR (pivotGadgetStep g p)) rest) ≤ tCount g
    rw [flattenR_eq]
    exact le_trans (ih (pivotGadgetStep g p)) (tCount_pivotGadgetStep_le g p)

/-! ## Splitting an edge at the boundary, on residues -/

/-- **Split an edge with two residue-`0` vertices.** This is `extendResidue`;
    the name records its use, at an edge from a boundary vertex `b` to the
    interior vertex `v`. -/
def boundarySplitR (g : ResGraph m n) (b v : Fin (m + n + g.numInterior)) : ResGraph m n :=
  extendResidue g b v

/-- **Splitting an edge preserves the denotation exactly.** -/
theorem graphDenote_boundarySplitR (g : ResGraph m n) (b v : Fin (m + n + g.numInterior))
    (hbv : g.adj b v = true) :
    graphDenote (boundarySplitR g b v).toZXGraph = graphDenote g.toZXGraph := by
  rw [boundarySplitR, toZXGraph_extendResidue]
  exact ZXGraph.graphDenote_extendEdge g.toZXGraph b v hbv

@[simp] lemma tCount_boundarySplitR (g : ResGraph m n) (b v : Fin (m + n + g.numInterior)) :
    tCount (boundarySplitR g b v) = tCount g :=
  tCount_extendResidue g b v

/-- The second fresh vertex of a split, of index `m + n + g.numInterior + 1`. -/
def splitSnd (g : ResGraph m n) (b v : Fin (m + n + g.numInterior)) :
    Fin (m + n + (boundarySplitR g b v).numInterior) :=
  ⟨m + n + g.numInterior + 1, by
    show m + n + g.numInterior + 1 < m + n + (g.numInterior + 2); omega⟩

/-- An old vertex at the split index type. -/
def splitCast (g : ResGraph m n) (b v w : Fin (m + n + g.numInterior)) :
    Fin (m + n + (boundarySplitR g b v).numInterior) :=
  ⟨w.val, by have := w.isLt; show w.val < m + n + (g.numInterior + 2); omega⟩

/-- Split the edge `p` and pivot on the edge from the second fresh vertex to
    `p.2`, when the pivot's site test passes on the split graph. -/
def pivotBoundaryStep (g : ResGraph m n) (p : ℕ × ℕ) : ResGraph m n :=
  if h : p.1 < m + n + g.numInterior ∧ p.2 < m + n + g.numInterior then
    if _hadj : g.adj ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ = true then
      if isPivotSiteB (boundarySplitR g ⟨p.1, h.1⟩ ⟨p.2, h.2⟩)
          (splitSnd g ⟨p.1, h.1⟩ ⟨p.2, h.2⟩)
          (splitCast g ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ ⟨p.2, h.2⟩) then
        pivotResidue (boundarySplitR g ⟨p.1, h.1⟩ ⟨p.2, h.2⟩)
          (splitSnd g ⟨p.1, h.1⟩ ⟨p.2, h.2⟩)
          (splitCast g ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ ⟨p.2, h.2⟩)
      else g
    else g
  else g

/-- **A pivot-boundary step preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_pivotBoundaryStep (g : ResGraph m n) (p : ℕ × ℕ) :
    GraphEquiv (graphDenote (pivotBoundaryStep g p).toZXGraph) (graphDenote g.toZXGraph) := by
  rw [pivotBoundaryStep]
  split_ifs with h hadj hs
  · refine GraphEquiv.trans
      (graphEquiv_pivotResidue _ _ _ (isPivotResidueSite_of_isPivotSiteB _ _ _ hs)) ?_
    rw [graphDenote_boundarySplitR g ⟨p.1, h.1⟩ ⟨p.2, h.2⟩ hadj]
  · exact GraphEquiv.refl _
  · exact GraphEquiv.refl _
  · exact GraphEquiv.refl _

/-- **A pivot-boundary step leaves the T-count where it was.** -/
theorem tCount_pivotBoundaryStep_le (g : ResGraph m n) (p : ℕ × ℕ) :
    tCount (pivotBoundaryStep g p) ≤ tCount g := by
  rw [pivotBoundaryStep]
  split_ifs with h _ hs
  · exact le_of_eq ((tCount_pivotResidue _ _ _).trans (tCount_boundarySplitR g _ _))
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

/-- Pivot behind each edge of a list, in order, rebuilding the adjacency table
    after each. -/
def pivotBoundaryBatch (g : ResGraph m n) (ps : List (ℕ × ℕ)) : ResGraph m n :=
  ps.foldl (fun h p => flattenR (pivotBoundaryStep h p)) g

/-- **A pivot-boundary pass preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_pivotBoundaryBatch (g : ResGraph m n) (ps : List (ℕ × ℕ)) :
    GraphEquiv (graphDenote (pivotBoundaryBatch g ps).toZXGraph) (graphDenote g.toZXGraph) := by
  induction ps generalizing g with
  | nil => exact GraphEquiv.refl _
  | cons p rest ih =>
    show GraphEquiv
      (graphDenote (pivotBoundaryBatch (flattenR (pivotBoundaryStep g p)) rest).toZXGraph) _
    rw [flattenR_eq]
    exact GraphEquiv.trans (ih (pivotBoundaryStep g p)) (graphEquiv_pivotBoundaryStep g p)

/-- **A pivot-boundary pass does not raise the T-count.** -/
theorem tCount_pivotBoundaryBatch_le (g : ResGraph m n) (ps : List (ℕ × ℕ)) :
    tCount (pivotBoundaryBatch g ps) ≤ tCount g := by
  induction ps generalizing g with
  | nil => exact le_rfl
  | cons p rest ih =>
    show tCount (pivotBoundaryBatch (flattenR (pivotBoundaryStep g p)) rest) ≤ tCount g
    rw [flattenR_eq]
    exact le_trans (ih (pivotBoundaryStep g p)) (tCount_pivotBoundaryStep_le g p)

/-! ## Finding the sites -/

/-- Each leg of degree one whose neighbour is an interior residue-`0` hub,
    paired with that hub's neighbourhood apart from the leg. Two gadgets fuse
    exactly when these lists agree, and `nbrList` reads the vertices in index
    order, so the lists compare directly. -/
def gadgetKeys (g : ResGraph m n) : List ((ℕ × ℕ) × List ℕ) :=
  (List.finRange (m + n + g.numInterior)).filterMap fun ℓ =>
    if m + n ≤ ℓ.val then
      match nbrList g ℓ with
      | [w] =>
        if m + n ≤ w.val ∧ residueAt g w = 0 then
          some ((w.val, ℓ.val), ((nbrList g w).filter (fun z => decide (z ≠ ℓ))).map Fin.val)
        else none
      | _ => none
    else none

/-- Scan the gadgets, pairing each with a later gadget on the same hub
    neighbourhood and claiming the four vertices of a kept pair. -/
def findGadgetFuseSitesFrom :
    List ((ℕ × ℕ) × List ℕ) → List ℕ → List ((ℕ × ℕ) × (ℕ × ℕ))
  | [], _ => []
  | p :: rest, claimed =>
    if claimed.contains p.1.1 || claimed.contains p.1.2 then
      findGadgetFuseSitesFrom rest claimed
    else
      match rest.find? (fun r => decide (r.2 = p.2) &&
          !claimed.contains r.1.1 && !claimed.contains r.1.2) with
      | none => findGadgetFuseSitesFrom rest claimed
      | some r =>
        (p.1, r.1) :: findGadgetFuseSitesFrom rest
          (p.1.1 :: p.1.2 :: r.1.1 :: r.1.2 :: claimed)

/-- The pairs of gadgets to fuse in one pass, no two sharing a vertex. -/
def findGadgetFuseSites (g : ResGraph m n) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  findGadgetFuseSitesFrom (gadgetKeys g) []

/-- The neighbours of a vertex, at natural-number indices. -/
def nbrNat (g : ResGraph m n) (a : ℕ) : List ℕ :=
  (List.range (m + n + g.numInterior)).filter (fun b => sAdjNat g a b)

/-- The edges from an interior residue-`0` vertex all of whose neighbours are
    interior to an interior non-Clifford vertex, with neither endpoint part of a
    gadget: a leg has degree one, and a hub has a neighbour of degree one, so
    both endpoints are required to have degree at least two and `u` is required
    to have no neighbour of degree one. Without those the rule gadgetizes the
    legs it has just made, and the graph grows without bound. -/
def pivotGadgetCandidates (g : ResGraph m n) : List (ℕ × ℕ) :=
  (List.finRange (m + n + g.numInterior)).flatMap fun u =>
    if m + n ≤ u.val ∧ residueAt g u = 0 ∧
        (nbrList g u).all (fun z => decide (m + n ≤ z.val) &&
          decide (2 ≤ (nbrList g z).length)) then
      ((nbrList g u).filter
        (fun v => decide (m + n ≤ v.val) && !decide (IsCliffordResidue (residueAt g v)) &&
          decide (2 ≤ (nbrList g v).length))).map
          (fun v => (u.val, v.val))
    else []

/-- Scan the candidate edges, keeping one whose two endpoints and their
    neighbourhoods are unclaimed and claiming all of them. -/
def findPivotGadgetSitesFrom (g : ResGraph m n) : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | p :: rest, claimed =>
    if claimed.contains p.1 || claimed.contains p.2 ||
        (nbrNat g p.1 ++ nbrNat g p.2).any (fun z => claimed.contains z) then
      findPivotGadgetSitesFrom g rest claimed
    else
      p :: findPivotGadgetSitesFrom g rest
        (p.1 :: p.2 :: (nbrNat g p.1 ++ nbrNat g p.2 ++ claimed))

/-- The pivot-gadget edges to fire in one pass, with pairwise disjoint touched
    vertex sets. -/
def findPivotGadgetSites (g : ResGraph m n) : List (ℕ × ℕ) :=
  findPivotGadgetSitesFrom g (pivotGadgetCandidates g) []

/-- The edges to split and pivot behind: every edge with a boundary endpoint. -/
def findPivotBoundarySites (g : ResGraph m n) : List (ℕ × ℕ) := boundaryEdges g

/-! ## The driver -/

/-- The fusion sites of `g`, fused. -/
def gadgetFusePass (g : ResGraph m n) : ResGraph m n :=
  gadgetFuseBatch g (findGadgetFuseSites g)

/-- The pivot-gadget sites of `g`, fired. -/
def pivotGadgetPass (g : ResGraph m n) : ResGraph m n :=
  pivotGadgetBatch g (findPivotGadgetSites g)

/-- The boundary edges of `g`, split and pivoted behind. -/
def pivotBoundaryPass (g : ResGraph m n) : ResGraph m n :=
  pivotBoundaryBatch g (findPivotBoundarySites g)

/-- Local complementation, the pivot and the identity rule, each a pass at a
    time. Unlike `reduceFusedBatch` this does not subdivide the boundary, so it
    adds no vertices and can run inside a loop. -/
def cliffordPass (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  reduceFuseBatch k (flattenR (reducePivotBatch k (reduceBatch k g)))

/-- **The Clifford pass preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_cliffordPass (k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (cliffordPass k g).toZXGraph) (graphDenote g.toZXGraph) := by
  unfold cliffordPass
  rw [flattenR_eq]
  exact GraphEquiv.trans (graphEquiv_reduceFuseBatch k _)
    (GraphEquiv.trans (graphEquiv_reducePivotBatch k _) (graphEquiv_reduceBatch k g))

/-- **The Clifford pass does not raise the T-count.** -/
theorem tCount_cliffordPass_le (k : ℕ) (g : ResGraph m n) :
    tCount (cliffordPass k g) ≤ tCount g := by
  show tCount (reduceFuseBatch k (flattenR (reducePivotBatch k (reduceBatch k g)))) ≤ tCount g
  refine (tCount_reduceFuseBatch_le k _).trans ?_
  rw [tCount_flattenR, tCount_reducePivotBatch, tCount_reduceBatch]

/-- One pass: fusion sites, then pivot-gadget sites, then the Clifford rules on
    what those leave, tabulated once. -/
def gadgetPass (k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  cliffordPass k (flattenR (pivotGadgetPass (gadgetFusePass g)))

/-- **A pass preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_gadgetPass (k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (gadgetPass k g).toZXGraph) (graphDenote g.toZXGraph) := by
  show GraphEquiv (graphDenote (cliffordPass k
    (flattenR (pivotGadgetPass (gadgetFusePass g)))).toZXGraph) _
  rw [flattenR_eq]
  exact GraphEquiv.trans (graphEquiv_cliffordPass k _)
    (GraphEquiv.trans (graphEquiv_pivotGadgetBatch _ _) (graphEquiv_gadgetFuseBatch g _))

/-- **A pass does not raise the T-count.** -/
theorem tCount_gadgetPass_le (k : ℕ) (g : ResGraph m n) :
    tCount (gadgetPass k g) ≤ tCount g := by
  show tCount (cliffordPass k (flattenR (pivotGadgetPass (gadgetFusePass g)))) ≤ tCount g
  refine (tCount_cliffordPass_le k _).trans ?_
  rw [tCount_flattenR]
  exact (tCount_pivotGadgetBatch_le _ _).trans (tCount_gadgetFuseBatch_le g _)

/-- **Fire the gadget rules a pass at a time** until neither search finds a
    site, or the pass budget runs out. `c` is the fuel each pass gives the
    Clifford rules; `k` counts passes. -/
def gadgetLoop (c : ℕ) : ℕ → ResGraph m n → ResGraph m n
  | 0, g => g
  | k + 1, g =>
    match findGadgetFuseSites g, findPivotGadgetSites g with
    | [], [] => g
    | _, _ => gadgetLoop c k (flattenR (gadgetPass c g))

/-- **The loop preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_gadgetLoop (c k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (gadgetLoop c k g).toZXGraph) (graphDenote g.toZXGraph) := by
  induction k generalizing g with
  | zero => exact GraphEquiv.refl _
  | succ k ih =>
    rw [gadgetLoop]
    split
    · exact GraphEquiv.refl _
    · rw [flattenR_eq]
      exact GraphEquiv.trans (ih (gadgetPass c g)) (graphEquiv_gadgetPass c g)

/-- **The loop does not raise the T-count.** -/
theorem tCount_gadgetLoop_le (c k : ℕ) (g : ResGraph m n) :
    tCount (gadgetLoop c k g) ≤ tCount g := by
  induction k generalizing g with
  | zero => exact le_rfl
  | succ k ih =>
    rw [gadgetLoop]
    split
    · exact le_rfl
    · exact (ih _).trans ((tCount_flattenR _).le.trans (tCount_gadgetPass_le c g))

/-- **The Clifford rules, the gadget rules, then the identity rule.** The last
    step is `reduceFuseBatch`: a gadget whose hub has a single neighbour is a
    phase on that neighbour, and the rewrite that contracts it is identity
    removal fired at the hub, so what the loop leaves is handed on as an
    ordinary graph. -/
def reduceGadgets (c k : ℕ) (g : ResGraph m n) : ResGraph m n :=
  reduceFuseBatch c (flattenR (gadgetLoop c k
    (flattenR (pivotBoundaryPass (reduceFusedBatch c g)))))

/-- **The whole reduction preserves the denotation up to a nonzero scalar.** -/
theorem graphEquiv_reduceGadgets (c k : ℕ) (g : ResGraph m n) :
    GraphEquiv (graphDenote (reduceGadgets c k g).toZXGraph) (graphDenote g.toZXGraph) := by
  show GraphEquiv (graphDenote (reduceFuseBatch c (flattenR (gadgetLoop c k
    (flattenR (pivotBoundaryPass (reduceFusedBatch c g)))))).toZXGraph) _
  rw [flattenR_eq, flattenR_eq]
  exact GraphEquiv.trans (graphEquiv_reduceFuseBatch c _)
    (GraphEquiv.trans (graphEquiv_gadgetLoop c k _)
      (GraphEquiv.trans (graphEquiv_pivotBoundaryBatch _ _) (graphEquiv_reduceFusedBatch c g)))

/-- **The whole reduction does not raise the T-count.** -/
theorem tCount_reduceGadgets_le (c k : ℕ) (g : ResGraph m n) :
    tCount (reduceGadgets c k g) ≤ tCount g := by
  show tCount (reduceFuseBatch c (flattenR (gadgetLoop c k
    (flattenR (pivotBoundaryPass (reduceFusedBatch c g)))))) ≤ tCount g
  refine (tCount_reduceFuseBatch_le c _).trans ?_
  rw [tCount_flattenR]
  refine (tCount_gadgetLoop_le c k _).trans ?_
  rw [tCount_flattenR]
  exact (tCount_pivotBoundaryBatch_le _ _).trans (tCount_reduceFusedBatch_le c g)

/-! ## The bound the gadget rules certify

`zxTCountBound` runs `reduceFusedBatch` alone. The rows below are what
`reduceGadgets` leaves on the two smallest Nam benchmarks. -/

/-- The T-count of the diagram `reduceGadgets` leaves, when the front accepts
    the circuit. -/
def gadgetTCountBound {q : ℕ} (fuel passes : ℕ)
    (c : CatCrypt.Quantum.QCircuit.Circuit q) : Option ℕ :=
  (Builder.circuitToResGraph c).map (fun s => tCount (reduceGadgets fuel passes s))

/-- **What the bound certifies.** The circuit's graph equals, up to a nonzero
    scalar, a residue graph whose non-Clifford spider count is the bound. -/
theorem gadgetTCountBound_spec {q : ℕ} (fuel passes : ℕ)
    (c : CatCrypt.Quantum.QCircuit.Circuit q) {k : ℕ}
    (h : gadgetTCountBound fuel passes c = some k) :
    ∃ s : ResGraph q q, tCount (reduceGadgets fuel passes s) = k ∧
      GraphEquiv (graphDenote (reduceGadgets fuel passes s).toZXGraph)
        (graphDenote (Builder.circuitToGraph c)) := by
  rw [gadgetTCountBound, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨s, rfl, ?_⟩
  rw [← Builder.graphDenote_circuitToResGraph c s hs]
  exact graphEquiv_reduceGadgets fuel passes s

/-! What the rules reach on the benchmark circuits is measured by
`zx-timing --gadget` (`Benchmark/ZXTiming.lean`), where `reduceGadgets` is compiled
rather than interpreted. -/


end CatCrypt.Quantum.ZXGraph
