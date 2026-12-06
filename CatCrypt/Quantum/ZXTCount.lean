/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXPivotResidue

/-!
# The reduction does not change a diagram's T-count

A residue is Clifford when it is even. Both rewrite rules shift a phase by a
Clifford amount — local complementation by `±π/2`, the pivot by `π` — so a
residue's parity survives every step, and so does the number of vertices whose
residue is odd. That count is the diagram's T-count.

The statement is what makes the Clifford fragment safe to run on a Clifford+T
circuit: the reduction rearranges the Clifford structure and leaves the `T`s
where they are, rather than trading one for the other.

The count is indexed by natural numbers rather than by `Fin numInterior`, since
boundary extension changes the interior count and a `Fin`-indexed count would
have to be transported across that change at every step.

## Main definitions

* `tCount` — the number of interior vertices with an odd residue.

## Main results

* `tCount_reduce`, `tCount_reducePivot`, `tCount_reduceBatch`,
  `tCount_reducePivotBatch`, `tCount_reduceFull` — every reduction leaves the
  T-count where it was.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

variable {m n : ℕ}

/-- Whether the interior vertex numbered `i` carries an odd residue, `false`
    outside the interior range. -/
def tAt (g : ResGraph m n) (i : ℕ) : Bool :=
  if h : i < g.numInterior then !decide (IsCliffordResidue (g.phase ⟨i, h⟩)) else false

/-- The number of interior vertices whose residue is not Clifford. -/
def tCount (g : ResGraph m n) : ℕ := (List.range g.numInterior).countP (tAt g)

/-- Adding a Clifford residue does not change a residue's parity. -/
lemma isCliffordResidue_add_iff {k d : Fin 8} (hd : IsCliffordResidue d) :
    IsCliffordResidue (k + d) ↔ IsCliffordResidue k := by
  rw [IsCliffordResidue] at hd ⊢
  rw [IsCliffordResidue, Fin.val_add]
  have := k.isLt
  have := d.isLt
  omega

/-- Graphs with the same interior count whose residues agree in parity have the
    same T-count. -/
lemma tCount_congr {g h : ResGraph m n} (he : h.numInterior = g.numInterior)
    (hp : ∀ i, tAt h i = tAt g i) : tCount h = tCount g := by
  rw [tCount, tCount, he]
  exact List.countP_congr (fun i _ => by rw [hp i])

@[simp] lemma tCount_tabulate (g : ResGraph m n) : tCount (tabulate g) = tCount g := by
  rw [tabulate_eq]

/-! ## The local-complementation step -/

lemma tCount_lcResidueShift (g : ResGraph m n) (v : Fin (m + n + g.numInterior))
    {d : Fin 8} (hd : IsCliffordResidue d) :
    tCount (lcResidueShift g v d) = tCount g :=
  tCount_congr rfl (fun i => by
    show (if h : i < g.numInterior then
        !decide (IsCliffordResidue (if g.adj v (vertexOfInterior g ⟨i, h⟩)
          then g.phase ⟨i, h⟩ + d else g.phase ⟨i, h⟩)) else false) = tAt g i
    rw [tAt]
    split_ifs with h hadj
    · rw [decide_eq_decide.2 (isCliffordResidue_add_iff hd)]
    · rfl
    · rfl)

@[simp] lemma tCount_lcResidue (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) :
    tCount (lcResidue g v) = tCount g :=
  tCount_lcResidueShift g v (by decide)

@[simp] lemma tCount_lcResidueNeg (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) :
    tCount (lcResidueNeg g v) = tCount g :=
  tCount_lcResidueShift g v (by decide)

@[simp] lemma tCount_stepAt (g : ResGraph m n) (v : Fin (m + n + g.numInterior)) :
    tCount (stepAt g v) = tCount g := by
  rw [stepAt]; split_ifs <;> simp

theorem tCount_reduce (k : ℕ) (g : ResGraph m n) : tCount (reduce k g) = tCount g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [reduce]
    cases hf : findLCSite g with
    | none => rfl
    | some v =>
      show tCount (reduce k (tabulate (stepAt g v))) = _
      rw [ih, tCount_tabulate, tCount_stepAt]

@[simp] lemma tCount_lcStep (g : ResGraph m n) (u : ℕ) : tCount (lcStep g u) = tCount g := by
  rw [lcStep]; split_ifs <;> simp

lemma tCount_lcBatch (g : ResGraph m n) (us : List ℕ) : tCount (lcBatch g us) = tCount g := by
  induction us generalizing g with
  | nil => rfl
  | cons u rest ih =>
    show tCount (lcBatch (lcStep g u) rest) = _
    rw [ih, tCount_lcStep]

lemma tCount_reduceBatchT (k : ℕ) (t : TabGraph m n) :
    tCount (reduceBatchT k t).toRes = tCount t.toRes := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [reduceBatchT]
    cases hf : findLCSites t.toRes with
    | nil => rfl
    | cons u us =>
      show tCount (reduceBatchT k ((u :: us).foldl lcStepT t)).toRes = _
      rw [ih, toRes_foldl_lcStepT, tCount_lcBatch]

theorem tCount_reduceBatch (k : ℕ) (g : ResGraph m n) :
    tCount (reduceBatch k g) = tCount g := by
  rw [reduceBatch, tCount_reduceBatchT, toRes_toTab]

/-! ## The pivot step -/

@[simp] lemma tCount_pivotResidue (g : ResGraph m n)
    (u v : Fin (m + n + g.numInterior)) : tCount (pivotResidue g u v) = tCount g :=
  tCount_congr rfl (fun i => by
    show (if h : i < g.numInterior then
        !decide (IsCliffordResidue (if g.adj u (vertexOfInterior g ⟨i, h⟩) = true ∧
          g.adj v (vertexOfInterior g ⟨i, h⟩) = true
          then g.phase ⟨i, h⟩ + 4 else g.phase ⟨i, h⟩)) else false) = tAt g i
    rw [tAt]
    split_ifs with h hadj
    · rw [decide_eq_decide.2 (isCliffordResidue_add_iff (d := 4) (by decide))]
    · rfl
    · rfl)

theorem tCount_reducePivot (k : ℕ) (g : ResGraph m n) :
    tCount (reducePivot k g) = tCount g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [reducePivot]
    cases hf : findPivotSite g with
    | none => rfl
    | some p =>
      show tCount (reducePivot k (tabulate (pivotResidue g p.1 p.2))) = _
      rw [ih, tCount_tabulate, tCount_pivotResidue]

@[simp] lemma tCount_pivotStep (g : ResGraph m n) (p : ℕ × ℕ) :
    tCount (pivotStep g p) = tCount g := by
  rw [pivotStep]; split_ifs <;> simp

lemma tCount_pivotBatch (g : ResGraph m n) (ps : List (ℕ × ℕ)) :
    tCount (pivotBatch g ps) = tCount g := by
  induction ps generalizing g with
  | nil => rfl
  | cons p rest ih =>
    show tCount (pivotBatch (pivotStep g p) rest) = _
    rw [ih, tCount_pivotStep]

lemma tCount_reducePivotBatchT (k : ℕ) (t : TabGraph m n) :
    tCount (reducePivotBatchT k t).toRes = tCount t.toRes := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [reducePivotBatchT]
    cases hf : findPivotSites t.toRes with
    | nil => rfl
    | cons p ps =>
      show tCount (reducePivotBatchT k ((p :: ps).foldl pivotStepT t)).toRes = _
      rw [ih, toRes_foldl_pivotStepT, tCount_pivotBatch]

theorem tCount_reducePivotBatch (k : ℕ) (g : ResGraph m n) :
    tCount (reducePivotBatch k g) = tCount g := by
  rw [reducePivotBatch, tCount_reducePivotBatchT, toRes_toTab]

/-! ## Boundary extension

Subdivision adds two vertices of residue `0`, which is Clifford, so it adds
nothing to the count. -/

@[simp] lemma tCount_extendResidue (g : ResGraph m n)
    (x y : Fin (m + n + g.numInterior)) : tCount (extendResidue g x y) = tCount g := by
  have hstep : ∀ i, tAt (extendResidue g x y) i = tAt g i := by
    intro i
    show (if h : i < g.numInterior + 2 then
        !decide (IsCliffordResidue
          (if h' : i < g.numInterior then g.phase ⟨i, h'⟩ else 0)) else false) = tAt g i
    rw [tAt]
    split_ifs with h h1 h2 <;>
      first
        | rfl
        | (exfalso; omega)
  have hc : (List.range (g.numInterior + 2)).countP (tAt (extendResidue g x y))
      = (List.range (g.numInterior + 2)).countP (tAt g) :=
    List.countP_congr (fun i _ => by rw [hstep i])
  have h1 : tAt g g.numInterior = false := by rw [tAt, dite_eq_right (by omega)]
  have h2 : tAt g (g.numInterior + 1) = false := by rw [tAt, dite_eq_right (by omega)]
  show (List.range (g.numInterior + 2)).countP (tAt (extendResidue g x y)) = _
  rw [hc, show g.numInterior + 2 = g.numInterior + 1 + 1 from rfl, List.range_succ,
    List.countP_append, List.range_succ, List.countP_append]
  simp [h1, h2, tCount]

@[simp] lemma tCount_extendResidueNat (g : ResGraph m n) (a b : ℕ) :
    tCount (extendResidueNat g a b) = tCount g := by
  rw [extendResidueNat]
  split_ifs <;> simp

@[simp] lemma tCount_insulateResidue (g : ResGraph m n) (l : List (ℕ × ℕ)) :
    tCount (insulateResidue g l) = tCount g := by
  induction l generalizing g with
  | nil => rfl
  | cons p rest ih => rw [insulateResidue, ih, tCount_extendResidueNat]

/-- **The combined reduction leaves the T-count where it was.** -/
theorem tCount_reduceFull (k : ℕ) (g : ResGraph m n) :
    tCount (reduceFull k g) = tCount g := by
  rw [reduceFull_eq, tCount_reducePivot, tCount_tabulate, tCount_reduce, tCount_tabulate,
    tCount_insulateResidue]

end CatCrypt.Quantum.ZXGraph
