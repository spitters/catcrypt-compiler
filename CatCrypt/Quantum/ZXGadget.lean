/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXUnfuse
public import CatCrypt.Quantum.ZXUncross

/-!
# Phase gadgets

A non-Clifford spider blocks the pivot at every edge it lies on. Duncan,
Kissinger, Perdrix and van de Wetering (§4) move its phase out of the way: the
spider keeps its neighbourhood at phase `0`, and the phase sits on a *leg*, a
degree-one spider joined through a phase-`0` *hub* to the original vertex.
Pivoting proceeds past the hub, and two legs whose hubs have the same
neighbourhood add their phases — which is where non-Clifford phases disappear.

The three rewrites are stated on `ZXGraph m n` against `graphDenote`.

* `gadgetize g v hv` unfuses the phase `α` of the interior vertex `v` into a
  gadget: `v` goes to phase `0`, a hub `w` at phase `0` is appended with the
  edge `v — w`, and a leg `ℓ` at phase `α` with the edge `w — ℓ`. Summing the
  two fresh bits contracts the path to the original weight,
  `∑_{b_w, b_ℓ} H(b_v, b_w) H(b_w, b_ℓ) e^{iα b_ℓ} = e^{iα b_v}`, so the
  denotation is unchanged exactly (`graphDenote_gadgetize`).
* `gadgetFuse g w₁ ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂` merges two gadgets whose hubs have the
  same neighbourhood: `ℓ₁` carries both phases, `w₂` and `ℓ₂` are isolated at
  phase `0`. A gadget on the hub neighbourhood `N` contributes
  `2 s^{|N|+1} e^{iα · parity(b_N)}` with `s = 1/√2` once its hub and leg bits
  are summed, so two gadgets give the fused one times `2 s^{|N|+1}`, and the
  isolated pair gives `4` (`graphDenote_gadgetFuse`, `graphEquiv_gadgetFuse`).
* `boundarySplit g b v` is `extendEdge`: the edge `b — v` becomes the path
  `b — s₁ — s₂ — v` through two phase-`0` spiders, which lets the pivot and
  local complementation fire next to a boundary vertex
  (`graphDenote_boundarySplit`).

## Conventions

Inputs are `[0, m)`, outputs `[m, m + n)`, interior `[m + n, …)`. Appended
vertices take the next indices, as in `addIsolated` and `extendEdge`: the hub
is `g.totalVertices` and the leg `g.totalVertices + 1`. Vertices are isolated
rather than deleted, so a fusion keeps the index type.

## Main definitions

* `gadgetize`: unfuse an interior vertex's phase onto a leg through a hub.
* `gadgetFuse`, `IsGadgetFuseSite`: merge two gadgets on a shared hub
  neighbourhood, and the conditions under which that is sound.
* `boundarySplit`: two phase-`0` spiders inserted on an edge.

## Main results

* `graphDenote_gadgetize`: gadgetizing leaves the denotation unchanged.
* `IsGadgetFuseSite.graphDenote_gadgetFuse`: the fused graph's denotation
  scaled by `2 s^{|N|+1}` equals the original's scaled by `4`.
* `IsGadgetFuseSite.graphEquiv_gadgetFuse`: the same as `GraphEquiv`.
* `graphDenote_boundarySplit`: splitting an edge leaves the denotation
  unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram

variable {m n : ℕ}

noncomputable section

/-! ## Unfusing a phase into a gadget -/

/-- Adjacency of `gadgetize g v` at natural-number indices: the edges
    `{v, w}` and `{w, ℓ}` with `w = g.totalVertices` and `ℓ = g.totalVertices + 1`,
    and the old adjacency elsewhere. -/
def gadgetAdjNat (g : ZXGraph m n) (v : Fin g.totalVertices) (a b : ℕ) : Bool :=
  if ((a = g.totalVertices ∧ b = g.totalVertices + 1) ∨ (a = g.totalVertices ∧ b = v.val)) ∨
      ((b = g.totalVertices ∧ a = g.totalVertices + 1) ∨ (b = g.totalVertices ∧ a = v.val)) then
    true
  else g.adjNat a b

lemma gadgetAdjNat_symm (g : ZXGraph m n) (v : Fin g.totalVertices) (a b : ℕ) :
    gadgetAdjNat g v a b = gadgetAdjNat g v b a := by
  unfold gadgetAdjNat
  simp only [or_comm, and_comm]
  rw [g.adjNat_symm a b]

lemma gadgetAdjNat_irrefl (g : ZXGraph m n) (v : Fin g.totalVertices) (a : ℕ) :
    gadgetAdjNat g v a a = false := by
  have hv := v.isLt
  rw [gadgetAdjNat, ite_eq_right (by omega)]
  exact g.adjNat_irrefl a

/-- **Unfuse the phase of `v` into a gadget.** `v` goes to phase `0`; a hub
    `w` (index `g.totalVertices`) at phase `0` is joined to `v`, and a leg `ℓ`
    (index `g.totalVertices + 1`) carrying `v`'s phase is joined to `w`. -/
noncomputable def gadgetize (g : ZXGraph m n) (v : Fin g.totalVertices) (hv : g.isInterior v) :
    ZXGraph m n where
  numInterior := g.numInterior + 2
  phase := fun i =>
    if h : i.val < g.numInterior then (if m + n + i.val = v.val then 0 else g.phase ⟨i.val, h⟩)
    else if i.val = g.numInterior then 0 else g.phase (interiorIndex g v hv)
  adj := fun i j => gadgetAdjNat g v i.val j.val
  adj_symm := fun i j => gadgetAdjNat_symm g v i.val j.val
  adj_irrefl := fun i => gadgetAdjNat_irrefl g v i.val

section Gadgetize

variable (g : ZXGraph m n) (v : Fin g.totalVertices) (hv : g.isInterior v)

@[simp] lemma gadgetize_numInterior : (gadgetize g v hv).numInterior = g.numInterior + 2 := rfl

@[simp] lemma gadgetize_totalVertices :
    (gadgetize g v hv).totalVertices = g.totalVertices + 2 := rfl

lemma gadgetize_le : g.totalVertices ≤ (gadgetize g v hv).totalVertices := by
  rw [gadgetize_totalVertices]; omega

/-- An old vertex, at the extended index type. -/
def gadgetCast (w : Fin g.totalVertices) : Fin (gadgetize g v hv).totalVertices :=
  Fin.castLE (gadgetize_le g v hv) w

@[simp] lemma gadgetCast_val (w : Fin g.totalVertices) : (gadgetCast g v hv w).val = w.val := rfl

/-- The hub, of index `g.totalVertices`. -/
def gadgetHub : Fin (gadgetize g v hv).totalVertices :=
  ⟨g.totalVertices, by rw [gadgetize_totalVertices]; omega⟩

/-- The leg, of index `g.totalVertices + 1`. -/
def gadgetLeg : Fin (gadgetize g v hv).totalVertices :=
  ⟨g.totalVertices + 1, by rw [gadgetize_totalVertices]; omega⟩

@[simp] lemma gadgetHub_val : (gadgetHub g v hv).val = g.totalVertices := rfl

@[simp] lemma gadgetLeg_val : (gadgetLeg g v hv).val = g.totalVertices + 1 := rfl

/-- Old pairs keep their adjacency. -/
lemma gadgetize_adj_cast (i j : Fin g.totalVertices) :
    (gadgetize g v hv).adj (gadgetCast g v hv i) (gadgetCast g v hv j) = g.adj i j := by
  have hi := i.isLt
  have hj := j.isLt
  show gadgetAdjNat g v i.val j.val = _
  rw [gadgetAdjNat, ite_eq_right (by omega), ZXGraph.adjNat_mk]

/-- The hub is adjacent exactly to `v` among the old vertices. -/
@[simp] lemma gadgetize_adj_hub_cast (j : Fin g.totalVertices) :
    (gadgetize g v hv).adj (gadgetHub g v hv) (gadgetCast g v hv j) = decide (j = v) := by
  have hv' := v.isLt
  have hj := j.isLt
  show gadgetAdjNat g v g.totalVertices j.val = _
  by_cases h : j = v
  · subst h
    rw [gadgetAdjNat, ite_eq_left (by omega)]
    simp
  · have hjv : j.val ≠ v.val := fun hh => h (Fin.ext hh)
    rw [gadgetAdjNat, ite_eq_right (by omega), g.adjNat_of_not_lt (by omega)]
    simp [h]

/-- The leg is adjacent to no old vertex. -/
@[simp] lemma gadgetize_adj_leg_cast (j : Fin g.totalVertices) :
    (gadgetize g v hv).adj (gadgetLeg g v hv) (gadgetCast g v hv j) = false := by
  have hv' := v.isLt
  have hj := j.isLt
  show gadgetAdjNat g v (g.totalVertices + 1) j.val = _
  rw [gadgetAdjNat, ite_eq_right (by omega), g.adjNat_of_not_lt (by omega)]

/-- The hub and the leg are adjacent. -/
@[simp] lemma gadgetize_adj_hub_leg :
    (gadgetize g v hv).adj (gadgetHub g v hv) (gadgetLeg g v hv) = true := by
  show gadgetAdjNat g v g.totalVertices (g.totalVertices + 1) = _
  rw [gadgetAdjNat, ite_eq_left (by omega)]

lemma gadgetize_phase (i : Fin (gadgetize g v hv).numInterior) :
    (gadgetize g v hv).phase i =
      if h : i.val < g.numInterior then
        (if m + n + i.val = v.val then 0 else g.phase ⟨i.val, h⟩)
      else if i.val = g.numInterior then 0 else g.phase (interiorIndex g v hv) := rfl

/-! ### Transfer along the extension -/

variable (b : Fin g.totalVertices → Fin 2) (c₁ c₂ : Fin 2)

/-- The assignment on the gadgetized graph given by an old assignment and the
    bits `c₁` of the hub and `c₂` of the leg. -/
def gadgetAssign : Fin (gadgetize g v hv).totalVertices → Fin 2 := snocPair b c₁ c₂

@[simp] lemma gadgetAssign_cast (w : Fin g.totalVertices) :
    gadgetAssign g v hv b c₁ c₂ (gadgetCast g v hv w) = b w :=
  snocPair_of_lt b c₁ c₂ _ _ rfl

@[simp] lemma gadgetAssign_hub : gadgetAssign g v hv b c₁ c₂ (gadgetHub g v hv) = c₁ :=
  snocPair_fst b c₁ c₂ _ rfl

@[simp] lemma gadgetAssign_leg : gadgetAssign g v hv b c₁ c₂ (gadgetLeg g v hv) = c₂ :=
  snocPair_snd b c₁ c₂ _ rfl

/-- Summation over the extended assignments splits into the old assignment and
    the two fresh bits. -/
lemma sum_gadgetAssign (Φ : (Fin (gadgetize g v hv).totalVertices → Fin 2) → ℂ) :
    (∑ b' : Fin (gadgetize g v hv).totalVertices → Fin 2, Φ b') =
      ∑ b : Fin g.totalVertices → Fin 2, ∑ c₂ : Fin 2, ∑ c₁ : Fin 2,
        Φ (gadgetAssign g v hv b c₁ c₂) := by
  have h1 : (∑ c₂ : Fin 2, ∑ c₁ : Fin 2, ∑ b : Fin g.totalVertices → Fin 2,
        Φ (gadgetAssign g v hv b c₁ c₂))
      = ∑ b : Fin g.totalVertices → Fin 2, ∑ c₂ : Fin 2, ∑ c₁ : Fin 2,
        Φ (gadgetAssign g v hv b c₁ c₂) := by
    rw [Finset.sum_congr rfl (fun c₂ (_ : c₂ ∈ (Finset.univ : Finset (Fin 2))) =>
      Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))
        (t := (Finset.univ : Finset (Fin g.totalVertices → Fin 2)))
        (f := fun c₁ b => Φ (gadgetAssign g v hv b c₁ c₂)))]
    exact Finset.sum_comm
  exact (sum_snoc_two (T := g.totalVertices) Φ).trans h1

/-- A product over the extended vertex set splits off the hub and the leg. -/
lemma prod_gadgetVertices {M : Type*} [CommMonoid M]
    (f : Fin (gadgetize g v hv).totalVertices → M) :
    (∏ w, f w) = (∏ w : Fin g.totalVertices, f (gadgetCast g v hv w)) *
      f (gadgetHub g v hv) * f (gadgetLeg g v hv) :=
  prod_univ_add_two (T := g.totalVertices) f

/-- Boundary pinning is unaffected: the pinned vertices keep their indices. -/
lemma compatible_gadgetize (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    compatible (gadgetize g v hv) i j (gadgetAssign g v hv b c₁ c₂) ↔ compatible g i j b := by
  have hin : ∀ k : Fin m,
      snocPair b c₁ c₂ ⟨k.val, by
          have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
        = b ⟨k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ :=
    fun _ => snocPair_of_lt b c₁ c₂ _ _ rfl
  have hout : ∀ k : Fin n,
      snocPair b c₁ c₂ ⟨m + k.val, by
          have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩
        = b ⟨m + k.val, by have := k.isLt; simp only [ZXGraph.totalVertices]; omega⟩ :=
    fun _ => snocPair_of_lt b c₁ c₂ _ _ rfl
  unfold compatible
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (hin k).symm.trans (h1 k), fun k => (hout k).symm.trans (h2 k)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun k => (hin k).trans (h1 k), fun k => (hout k).trans (h2 k)⟩

/-- The phase factor of an interior vertex at a bit. -/
noncomputable def phaseFactor (α : ℝ) (x : Fin 2) : ℂ :=
  if x = 1 then Complex.exp (Complex.I * (α : ℂ)) else 1

/-- Old vertices other than `v` keep their weights; `v` weighs `1`. -/
lemma vertexWeight_gadgetize_cast (w : Fin g.totalVertices) :
    vertexWeight (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂) (gadgetCast g v hv w)
      = if w = v then 1 else vertexWeight g b w := by
  have hw : w.val < m + n + g.numInterior := w.isLt
  have hvv : v.val ≥ m + n := hv
  simp only [vertexWeight, gadgetCast_val, gadgetAssign_cast]
  by_cases h : w.val ≥ m + n
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [gadgetize_phase]
    have hlt : w.val - (m + n) < g.numInterior := by omega
    rw [dite_eq_left hlt]
    by_cases hwv : w = v
    · have heq : m + n + (w.val - (m + n)) = v.val := by rw [hwv]; omega
      rw [ite_eq_left hwv, ite_eq_left heq]
      simp
    · have hne : ¬ (m + n + (w.val - (m + n)) = v.val) :=
        fun hh => hwv (Fin.ext (by omega))
      rw [ite_eq_right hwv, ite_eq_right hne]
  · rw [dite_eq_right h, dite_eq_right h, ite_self]

/-- The hub carries phase `0`, hence weight `1`. -/
lemma vertexWeight_gadgetize_hub :
    vertexWeight (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂) (gadgetHub g v hv) = 1 := by
  unfold vertexWeight
  have h1 : (gadgetHub g v hv).val ≥ m + n := by
    simp only [gadgetHub_val, ZXGraph.totalVertices]; omega
  rw [dite_eq_left h1]
  simp only [gadgetize_phase]
  have h2 : ¬ ((gadgetHub g v hv).val - (m + n) < g.numInterior) := by
    simp only [gadgetHub_val, ZXGraph.totalVertices]; omega
  have h3 : (gadgetHub g v hv).val - (m + n) = g.numInterior := by
    simp only [gadgetHub_val, ZXGraph.totalVertices]; omega
  rw [dite_eq_right h2, ite_eq_left h3]
  split <;> simp

/-- The leg carries `v`'s phase. -/
lemma vertexWeight_gadgetize_leg :
    vertexWeight (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂) (gadgetLeg g v hv)
      = phaseFactor (g.phase (interiorIndex g v hv)) c₂ := by
  simp only [vertexWeight, gadgetLeg_val, gadgetAssign_leg]
  have h1 : g.totalVertices + 1 ≥ m + n := by simp only [ZXGraph.totalVertices]; omega
  rw [dite_eq_left h1]
  simp only [gadgetize_phase]
  have h2 : ¬ (g.totalVertices + 1 - (m + n) < g.numInterior) := by
    simp only [ZXGraph.totalVertices]; omega
  have h3 : ¬ (g.totalVertices + 1 - (m + n) = g.numInterior) := by
    simp only [ZXGraph.totalVertices]; omega
  rw [dite_eq_right h2, ite_eq_right h3]
  rfl

/-- The vertex product: the old vertices without `v`, times the leg's factor. -/
lemma vertexProd_gadgetize :
    (∏ w : Fin (gadgetize g v hv).totalVertices,
        vertexWeight (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂) w)
      = (∏ w : Fin g.totalVertices, if w = v then 1 else vertexWeight g b w) *
          phaseFactor (g.phase (interiorIndex g v hv)) c₂ := by
  rw [prod_gadgetVertices g v hv
      (vertexWeight (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂)),
    vertexWeight_gadgetize_hub, vertexWeight_gadgetize_leg, mul_one]
  congr 1
  exact Finset.prod_congr rfl fun w _ => vertexWeight_gadgetize_cast g v hv b c₁ c₂ w

/-- Old pairs keep their edge factors. -/
lemma edgeFactor_gadgetize_cast (i j : Fin g.totalVertices) :
    edgeFactor (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂)
        (gadgetCast g v hv i, gadgetCast g v hv j)
      = edgeFactor g b (i, j) := by
  rw [edgeFactor, edgeFactor]
  simp only [gadgetCast_val, gadgetize_adj_cast, gadgetAssign_cast]

/-- `v` is joined to the hub. -/
lemma edgeFactor_gadgetize_cast_hub (i : Fin g.totalVertices) :
    edgeFactor (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂)
        (gadgetCast g v hv i, gadgetHub g v hv)
      = if i = v then hadamardMatrix (b i) c₁ else 1 := by
  rw [edgeFactor, (gadgetize g v hv).adj_symm (gadgetCast g v hv i) (gadgetHub g v hv)]
  simp only [gadgetCast_val, gadgetHub_val, gadgetize_adj_hub_cast, gadgetAssign_cast,
    gadgetAssign_hub]
  by_cases h : i = v
  · rw [ite_eq_left ⟨i.isLt, by simp [h]⟩, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨-, h2⟩
    exact h (of_decide_eq_true h2)

/-- No old vertex is joined to the leg. -/
lemma edgeFactor_gadgetize_cast_leg (i : Fin g.totalVertices) :
    edgeFactor (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂)
        (gadgetCast g v hv i, gadgetLeg g v hv) = 1 := by
  rw [edgeFactor, (gadgetize g v hv).adj_symm (gadgetCast g v hv i) (gadgetLeg g v hv)]
  simp only [gadgetize_adj_leg_cast]
  rw [ite_eq_right (fun h => Bool.false_ne_true h.2)]

/-- The hub is joined to the leg. -/
lemma edgeFactor_gadgetize_hub_leg :
    edgeFactor (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂)
        (gadgetHub g v hv, gadgetLeg g v hv) = hadamardMatrix c₁ c₂ := by
  rw [edgeFactor, ite_eq_left]
  · simp
  · exact ⟨by simp, by simp only [gadgetize_adj_hub_leg]⟩

/-- The edge product: the old pairs, times the two gadget edges. -/
lemma edgeProd_gadgetize :
    (∏ p : Fin (gadgetize g v hv).totalVertices × Fin (gadgetize g v hv).totalVertices,
        edgeFactor (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂) p)
      = (∏ p : Fin g.totalVertices × Fin g.totalVertices, edgeFactor g b p)
        * (hadamardMatrix (b v) c₁ * hadamardMatrix c₁ c₂) := by
  have hrow : ∀ i : Fin g.totalVertices,
      (∏ j : Fin (gadgetize g v hv).totalVertices,
          edgeFactor (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂) (gadgetCast g v hv i, j))
        = (∏ j : Fin g.totalVertices, edgeFactor g b (i, j))
          * (if i = v then hadamardMatrix (b i) c₁ else 1) := by
    intro i
    rw [prod_gadgetVertices g v hv (fun j => edgeFactor (gadgetize g v hv)
        (gadgetAssign g v hv b c₁ c₂) (gadgetCast g v hv i, j)),
      edgeFactor_gadgetize_cast_hub, edgeFactor_gadgetize_cast_leg, mul_one]
    congr 1
    exact Finset.prod_congr rfl fun j _ => edgeFactor_gadgetize_cast g v hv b c₁ c₂ i j
  have hhub : (∏ j : Fin (gadgetize g v hv).totalVertices,
      edgeFactor (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂) (gadgetHub g v hv, j))
        = hadamardMatrix c₁ c₂ := by
    rw [prod_gadgetVertices g v hv (fun j => edgeFactor (gadgetize g v hv)
        (gadgetAssign g v hv b c₁ c₂) (gadgetHub g v hv, j)),
      Finset.prod_eq_one (fun j _ => edgeFactor_of_not_lt _ _
        (by have := j.isLt; simp only [gadgetHub_val, gadgetCast_val]; omega)),
      edgeFactor_of_not_lt _ _ (by simp),
      edgeFactor_gadgetize_hub_leg]
    ring
  have hleg : (∏ j : Fin (gadgetize g v hv).totalVertices,
      edgeFactor (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂) (gadgetLeg g v hv, j)) = 1 := by
    rw [prod_gadgetVertices g v hv (fun j => edgeFactor (gadgetize g v hv)
        (gadgetAssign g v hv b c₁ c₂) (gadgetLeg g v hv, j)),
      Finset.prod_eq_one (fun j _ => edgeFactor_of_not_lt _ _
        (by have := j.isLt; simp only [gadgetLeg_val, gadgetCast_val]; omega)),
      edgeFactor_of_not_lt _ _ (by simp),
      edgeFactor_of_not_lt _ _ (by simp)]
    ring
  rw [Fintype.prod_prod_type, prod_gadgetVertices g v hv
      (fun i => ∏ j : Fin (gadgetize g v hv).totalVertices,
        edgeFactor (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂) (i, j)),
    hhub, hleg, Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) => hrow i),
    Finset.prod_mul_distrib, Finset.prod_ite_eq', Fintype.prod_prod_type]
  simp only [Finset.mem_univ, ite_true]
  ring

/-- Summing the hub and leg bits contracts the gadget to `v`'s phase factor:
    `∑_{c₂} ∑_{c₁} H(x, c₁) H(c₁, c₂) e^{iα c₂} = e^{iα x}`. -/
lemma sum_gadget_kernel (α : ℝ) (x : Fin 2) :
    (∑ c₂ : Fin 2, ∑ c₁ : Fin 2, hadamardMatrix x c₁ * hadamardMatrix c₁ c₂ * phaseFactor α c₂)
      = phaseFactor α x := by
  have h : ∀ c₂ : Fin 2, (∑ c₁ : Fin 2, hadamardMatrix x c₁ * hadamardMatrix c₁ c₂
      * phaseFactor α c₂) = (if x = c₂ then 1 else 0) * phaseFactor α c₂ := by
    intro c₂
    rw [← Builder.sum_hadamard_mul_hadamard' x c₂, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun c₂ _ => h c₂)]
  simp

/-- The weight of `v` is its phase factor, and the vertex product without `v`
    times that factor is the whole vertex product. -/
lemma vertexProd_erase_mul_phaseFactor :
    (∏ w : Fin g.totalVertices, if w = v then 1 else vertexWeight g b w)
        * phaseFactor (g.phase (interiorIndex g v hv)) (b v)
      = ∏ w : Fin g.totalVertices, vertexWeight g b w := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v), ite_eq_left rfl, one_mul,
    ← Finset.mul_prod_erase Finset.univ (fun w => vertexWeight g b w) (Finset.mem_univ v),
    vertexWeight_interior g b hv,
    Finset.prod_congr rfl (fun w hw => ite_eq_right (Finset.ne_of_mem_erase hw))]
  rw [phaseFactor, mul_comm]

/-- Summing the two fresh bits leaves the assignment weight unchanged. -/
lemma assignWeight_gadgetize :
    (∑ c₂ : Fin 2, ∑ c₁ : Fin 2,
        assignWeight (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂)) = assignWeight g b := by
  have hfac : ∀ c₁ c₂ : Fin 2,
      assignWeight (gadgetize g v hv) (gadgetAssign g v hv b c₁ c₂)
        = ((∏ w : Fin g.totalVertices, if w = v then 1 else vertexWeight g b w) *
            ∏ p : Fin g.totalVertices × Fin g.totalVertices, edgeFactor g b p)
          * (hadamardMatrix (b v) c₁ * hadamardMatrix c₁ c₂ *
              phaseFactor (g.phase (interiorIndex g v hv)) c₂) := by
    intro c₁ c₂
    rw [assignWeight, vertexProd_gadgetize, edgeProd_gadgetize]
    ring
  rw [Finset.sum_congr rfl (fun c₂ (_ : c₂ ∈ (Finset.univ : Finset (Fin 2))) =>
    Finset.sum_congr rfl (fun c₁ (_ : c₁ ∈ (Finset.univ : Finset (Fin 2))) => hfac c₁ c₂))]
  simp only [← Finset.mul_sum]
  rw [sum_gadget_kernel, assignWeight, ← vertexProd_erase_mul_phaseFactor g v hv b]
  ring

end Gadgetize

/-- **Gadgetizing preserves the denotation exactly.** -/
theorem graphDenote_gadgetize (g : ZXGraph m n) (v : Fin g.totalVertices)
    (hv : g.isInterior v) : graphDenote (gadgetize g v hv) = graphDenote g := by
  ext i j
  simp only [graphDenote, Matrix.of_apply]
  rw [sum_gadgetAssign g v hv]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcompat : ∀ c₁ c₂ : Fin 2,
      (if compatible (gadgetize g v hv) i j (gadgetAssign g v hv b c₁ c₂) then (1 : ℂ) else 0)
        = if compatible g i j b then (1 : ℂ) else 0 :=
    fun c₁ c₂ => if_congr (compatible_gadgetize g v hv b c₁ c₂ i j) rfl rfl
  simp only [hcompat, ← Finset.mul_sum]
  rw [assignWeight_gadgetize g v hv b]

/-! ## Fusing two gadgets

The fusion isolates one gadget and moves its phase onto the other leg. Its
denotation proof separates each assignment's weight into the part away from the
four gadget vertices and the factors at them, then sums the four bits out one
at a time (`sum_resum_bit`): each leg bit against its phase and its edge to the
hub, each hub bit against its edges into the shared neighbourhood. What is
left of a gadget is `hubSum`, a function of the parity of the neighbourhood
bits, and `hubSum_mul` is the identity two gadgets satisfy. -/

/-- The adjacency after the fusion: `w₂` and `ℓ₂` isolated, every other pair
    unchanged. -/
def gadgetFuseAdj (g : ZXGraph m n) (w₂ ℓ₂ : Fin g.totalVertices)
    (i j : Fin g.totalVertices) : Bool :=
  if i = w₂ ∨ j = w₂ ∨ i = ℓ₂ ∨ j = ℓ₂ then false else g.adj i j

lemma gadgetFuseAdj_symm (g : ZXGraph m n) (w₂ ℓ₂ i j : Fin g.totalVertices) :
    gadgetFuseAdj g w₂ ℓ₂ i j = gadgetFuseAdj g w₂ ℓ₂ j i := by
  simp only [gadgetFuseAdj]
  by_cases h : i = w₂ ∨ j = w₂ ∨ i = ℓ₂ ∨ j = ℓ₂
  · rw [ite_eq_left h, ite_eq_left (by tauto : j = w₂ ∨ i = w₂ ∨ j = ℓ₂ ∨ i = ℓ₂)]
  · rw [ite_eq_right h, ite_eq_right (show ¬ (j = w₂ ∨ i = w₂ ∨ j = ℓ₂ ∨ i = ℓ₂) from fun h' => h (by tauto)),
      g.adj_symm]

lemma gadgetFuseAdj_irrefl (g : ZXGraph m n) (w₂ ℓ₂ i : Fin g.totalVertices) :
    gadgetFuseAdj g w₂ ℓ₂ i i = false := by
  simp only [gadgetFuseAdj]
  by_cases h : i = w₂ ∨ i = w₂ ∨ i = ℓ₂ ∨ i = ℓ₂
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, g.adj_irrefl]

/-- A pair the fusion keeps is a pair of `g`. -/
lemma adj_of_gadgetFuseAdj (g : ZXGraph m n) (w₂ ℓ₂ i j : Fin g.totalVertices)
    (h : gadgetFuseAdj g w₂ ℓ₂ i j = true) : g.adj i j = true := by
  rw [gadgetFuseAdj] at h
  split_ifs at h
  exact h

lemma gadgetFuseAdj_of_ne (g : ZXGraph m n) (w₂ ℓ₂ i j : Fin g.totalVertices)
    (hi : i ≠ w₂) (hi' : i ≠ ℓ₂) (hj : j ≠ w₂) (hj' : j ≠ ℓ₂) :
    gadgetFuseAdj g w₂ ℓ₂ i j = g.adj i j := by
  rw [gadgetFuseAdj, ite_eq_right]
  rintro (h | h | h | h)
  · exact hi h
  · exact hj h
  · exact hi' h
  · exact hj' h

lemma gadgetFuseAdj_hub (g : ZXGraph m n) (w₂ ℓ₂ j : Fin g.totalVertices) :
    gadgetFuseAdj g w₂ ℓ₂ w₂ j = false := by
  rw [gadgetFuseAdj, ite_eq_left (Or.inl rfl)]

lemma gadgetFuseAdj_leg (g : ZXGraph m n) (w₂ ℓ₂ j : Fin g.totalVertices) :
    gadgetFuseAdj g w₂ ℓ₂ ℓ₂ j = false := by
  rw [gadgetFuseAdj, ite_eq_left (Or.inr (Or.inr (Or.inl rfl)))]

/-- **Fuse two gadgets.** The leg `ℓ₁` carries the sum of the two leg phases;
    the hub `w₂` and the leg `ℓ₂` are isolated at phase `0`. The first hub is
    untouched, so it does not appear. -/
noncomputable def gadgetFuse (g : ZXGraph m n) (ℓ₁ w₂ ℓ₂ : Fin g.totalVertices)
    (hℓ₁ : g.isInterior ℓ₁) (hℓ₂ : g.isInterior ℓ₂) : ZXGraph m n where
  numInterior := g.numInterior
  phase := fun i =>
    if m + n + i.val = ℓ₁.val then
      g.phase (interiorIndex g ℓ₁ hℓ₁) + g.phase (interiorIndex g ℓ₂ hℓ₂)
    else if m + n + i.val = w₂.val ∨ m + n + i.val = ℓ₂.val then 0
    else g.phase i
  adj := gadgetFuseAdj g w₂ ℓ₂
  adj_symm := gadgetFuseAdj_symm g w₂ ℓ₂
  adj_irrefl := gadgetFuseAdj_irrefl g w₂ ℓ₂

-- `gadgetFuse` keeps `numInterior`; unfolding it when implicit arguments are
-- checked lets `Fin g.totalVertices` and `Fin (gadgetFuse g …).totalVertices` be
-- identified.
attribute [local implicit_reducible] gadgetFuse

section GadgetFuse

variable (g : ZXGraph m n) (ℓ₁ w₂ ℓ₂ : Fin g.totalVertices)
  (hℓ₁ : g.isInterior ℓ₁) (hℓ₂ : g.isInterior ℓ₂)

@[simp] lemma gadgetFuse_numInterior : (gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂).numInterior = g.numInterior :=
  rfl

@[simp] lemma gadgetFuse_adj (i j : Fin g.totalVertices) :
    (gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂).adj i j = gadgetFuseAdj g w₂ ℓ₂ i j := rfl

lemma gadgetFuse_phase (i : Fin g.numInterior) :
    (gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂).phase i =
      if m + n + i.val = ℓ₁.val then
        g.phase (interiorIndex g ℓ₁ hℓ₁) + g.phase (interiorIndex g ℓ₂ hℓ₂)
      else if m + n + i.val = w₂.val ∨ m + n + i.val = ℓ₂.val then 0
      else g.phase i := rfl

lemma compatible_gadgetFuse (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) (c : Fin g.totalVertices → Fin 2) :
    compatible (gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂) i j c ↔ compatible g i j c := Iff.rfl

lemma vertexWeight_gadgetFuse_interior (c : Fin g.totalVertices → Fin 2)
    {v : Fin g.totalVertices} (hv : g.isInterior v) :
    vertexWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂) c v =
      if c v = 1 then
        Complex.exp (Complex.I *
          ((gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂).phase (interiorIndex g v hv) : ℂ))
      else 1 := by
  have hge : v.val ≥ m + n := hv
  simp only [vertexWeight, gadgetFuse_numInterior, dite_eq_left hge]
  rfl

lemma vertexWeight_gadgetFuse_boundary (c : Fin g.totalVertices → Fin 2)
    {v : Fin g.totalVertices} (hv : ¬ g.isInterior v) :
    vertexWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂) c v = 1 := by
  have hge : ¬ v.val ≥ m + n := hv
  simp only [vertexWeight, gadgetFuse_numInterior, dite_eq_right hge]

/-- Away from the three vertices the fusion touches, spider weights are unchanged. -/
lemma vertexWeight_gadgetFuse_of_ne (c : Fin g.totalVertices → Fin 2)
    {v : Fin g.totalVertices} (hv1 : v ≠ ℓ₁) (hv2 : v ≠ w₂) (hv3 : v ≠ ℓ₂) :
    vertexWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂) c v = vertexWeight g c v := by
  by_cases hv : g.isInterior v
  · rw [vertexWeight_gadgetFuse_interior g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂ c hv, vertexWeight_interior g c hv,
      gadgetFuse_phase, interiorIndex_val g hv,
      ite_eq_right (show ¬ (v.val = ℓ₁.val) from fun h => hv1 (Fin.ext h)),
      ite_eq_right (show ¬ (v.val = w₂.val ∨ v.val = ℓ₂.val) from by
        rintro (h | h)
        · exact hv2 (Fin.ext h)
        · exact hv3 (Fin.ext h))]
  · rw [vertexWeight_gadgetFuse_boundary g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂ c hv, vertexWeight_boundary g c hv]

lemma vertexWeight_gadgetFuse_ℓ₁ (c : Fin g.totalVertices → Fin 2) :
    vertexWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂) c ℓ₁ =
      phaseFactor (g.phase (interiorIndex g ℓ₁ hℓ₁) + g.phase (interiorIndex g ℓ₂ hℓ₂))
        (c ℓ₁) := by
  rw [vertexWeight_gadgetFuse_interior g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂ c hℓ₁, gadgetFuse_phase,
    interiorIndex_val g hℓ₁, ite_eq_left rfl]
  rfl

lemma vertexWeight_gadgetFuse_w₂ (c : Fin g.totalVertices → Fin 2) (hw₂ : g.isInterior w₂)
    (hne : w₂ ≠ ℓ₁) :
    vertexWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂) c w₂ = 1 := by
  rw [vertexWeight_gadgetFuse_interior g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂ c hw₂, gadgetFuse_phase,
    interiorIndex_val g hw₂, ite_eq_right (show ¬ (w₂.val = ℓ₁.val) from fun h => hne (Fin.ext h)),
    ite_eq_left (Or.inl rfl)]
  simp

lemma vertexWeight_gadgetFuse_ℓ₂ (c : Fin g.totalVertices → Fin 2) (hne : ℓ₂ ≠ ℓ₁) :
    vertexWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂) c ℓ₂ = 1 := by
  rw [vertexWeight_gadgetFuse_interior g ℓ₁ w₂ ℓ₂ hℓ₁ hℓ₂ c hℓ₂, gadgetFuse_phase,
    interiorIndex_val g hℓ₂, ite_eq_right (show ¬ (ℓ₂.val = ℓ₁.val) from fun h => hne (Fin.ext h)),
    ite_eq_left (Or.inr rfl)]
  simp

end GadgetFuse

/-! ### The site -/

/-- Two gadgets with the same hub neighbourhood: hubs `w₁`, `w₂` interior at
    phase `0`, legs `ℓ₁`, `ℓ₂` interior and each adjacent only to its hub, and
    the two hubs adjacent to the same vertices apart from their legs. -/
structure IsGadgetFuseSite (g : ZXGraph m n) (w₁ ℓ₁ w₂ ℓ₂ : Fin g.totalVertices) : Prop where
  interior_w₁ : g.isInterior w₁
  interior_w₂ : g.isInterior w₂
  interior_ℓ₁ : g.isInterior ℓ₁
  interior_ℓ₂ : g.isInterior ℓ₂
  phase_w₁ : g.phase (interiorIndex g w₁ interior_w₁) = 0
  phase_w₂ : g.phase (interiorIndex g w₂ interior_w₂) = 0
  leg₁ : ∀ z, g.adj ℓ₁ z = true ↔ z = w₁
  leg₂ : ∀ z, g.adj ℓ₂ z = true ↔ z = w₂
  hub_ne : w₁ ≠ w₂
  leg_ne : ℓ₁ ≠ ℓ₂
  w₁_ne_ℓ₂ : w₁ ≠ ℓ₂
  w₂_ne_ℓ₁ : w₂ ≠ ℓ₁
  nbrs : ∀ z, z ≠ ℓ₁ → z ≠ ℓ₂ → g.adj w₁ z = g.adj w₂ z

/-- The hub neighbourhood: the vertices joined to `w₁` other than its leg. -/
def hubNbr (g : ZXGraph m n) (w₁ ℓ₁ z : Fin g.totalVertices) : Prop :=
  g.adj w₁ z = true ∧ z ≠ ℓ₁

instance (g : ZXGraph m n) (w₁ ℓ₁ z : Fin g.totalVertices) : Decidable (hubNbr g w₁ ℓ₁ z) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The four gadget vertices. -/
def gadgetVerts (g : ZXGraph m n) (w₁ ℓ₁ w₂ ℓ₂ : Fin g.totalVertices) :
    Finset (Fin g.totalVertices) :=
  insert w₁ (insert w₂ (insert ℓ₁ (insert ℓ₂ ∅)))

lemma mem_gadgetVerts (g : ZXGraph m n) (w₁ ℓ₁ w₂ ℓ₂ z : Fin g.totalVertices) :
    z ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ ↔ z = w₁ ∨ z = w₂ ∨ z = ℓ₁ ∨ z = ℓ₂ := by
  simp only [gadgetVerts, Finset.mem_insert, Finset.notMem_empty, or_false]

/-- The number of hub neighbours. -/
def hubCard (g : ZXGraph m n) (w₁ ℓ₁ : Fin g.totalVertices) : ℕ :=
  (Finset.univ.filter (hubNbr g w₁ ℓ₁)).card

/-- The number of hub neighbours whose bit is `1`. -/
def hubParity (g : ZXGraph m n) (w₁ ℓ₁ : Fin g.totalVertices)
    (c : Fin g.totalVertices → Fin 2) : ℕ :=
  ∑ z ∈ Finset.univ.filter (hubNbr g w₁ ℓ₁), (c z).val

/-- The weight of an assignment away from the four gadget vertices: the spider
    weights of the other vertices and the edges among them. -/
noncomputable def gadgetRest (g : ZXGraph m n) (w₁ ℓ₁ w₂ ℓ₂ : Fin g.totalVertices)
    (c : Fin g.totalVertices → Fin 2) : ℂ :=
  (∏ z, if z ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ then 1 else vertexWeight g c z) *
    edgeProdAvoiding (N := g.totalVertices) g.adj (gadgetVerts g w₁ ℓ₁ w₂ ℓ₂) c

/-- The Hadamard factors of a hub at bit `x` into the hub neighbourhood. -/
noncomputable def hubEdges (g : ZXGraph m n) (w₁ ℓ₁ : Fin g.totalVertices) (x : Fin 2)
    (c : Fin g.totalVertices → Fin 2) : ℂ :=
  ∏ z, if hubNbr g w₁ ℓ₁ z then hadamardMatrix x (c z) else 1

/-- A leg at phase `α` summed against its hub at bit `x`. -/
noncomputable def legSum (α : ℝ) (x : Fin 2) : ℂ :=
  ∑ y : Fin 2, phaseFactor α y * hadamardMatrix y x

/-- A whole gadget at phase `α` summed over its hub and leg bits. -/
noncomputable def hubSum (g : ZXGraph m n) (w₁ ℓ₁ : Fin g.totalVertices) (α : ℝ)
    (c : Fin g.totalVertices → Fin 2) : ℂ :=
  ∑ x : Fin 2, hubEdges g w₁ ℓ₁ x c * legSum α x

/-- The gadget kernel at parity sign `t`: `(1 + t) + (1 - t) e^{iα}`, which is
    `2` at even parity and `2 e^{iα}` at odd. -/
noncomputable def gadgetKernel (α : ℝ) (t : ℂ) : ℂ :=
  (1 + t) + (1 - t) * Complex.exp (Complex.I * (α : ℂ))

local notation "sqrtHalf" => ((1 / Real.sqrt 2 : ℝ) : ℂ)

lemma sqrtHalf_ne_zero : sqrtHalf ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

/-! ### Products and sums split at a set of vertices -/

lemma prod_split_mem {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (f : α → ℂ) :
    (∏ z, f z) = (∏ z, if z ∈ S then 1 else f z) * ∏ z ∈ S, f z := by
  rw [← Finset.prod_ite_mem_eq S f, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun z _ => ?_
  by_cases h : z ∈ S
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, mul_one]

/-- The edge product avoiding `S` reads only the adjacency outside `S`. -/
lemma edgeProdAvoiding_congr_adj {N : ℕ} (adj adj' : Fin N → Fin N → Bool) (S : Finset (Fin N))
    (b : Fin N → Fin 2) (h : ∀ i j, i ∉ S → j ∉ S → adj i j = adj' i j) :
    edgeProdAvoiding adj S b = edgeProdAvoiding adj' S b := by
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : p.1 ∈ S ∨ p.2 ∈ S
  · rw [ite_eq_left hp, ite_eq_left hp]
  · rw [ite_eq_right hp, ite_eq_right hp, pairFactor, pairFactor,
      h p.1 p.2 (fun h1 => hp (Or.inl h1)) (fun h2 => hp (Or.inr h2))]

/-- Summing over all assignments a summand that reads the bit at `v` through
    the second argument of `F`, the rest being invariant under the flip at `v`,
    is half the sum with that argument summed over both bits. -/
lemma sum_resum_bit (g : ZXGraph m n) (v : Fin g.totalVertices)
    (Ψ : (Fin g.totalVertices → Fin 2) → ℂ) (hΨ : ∀ c, Ψ (flipAt g v c) = Ψ c)
    (F : (Fin g.totalVertices → Fin 2) → Fin 2 → ℂ)
    (hF : ∀ c y, F (flipAt g v c) y = F c y) :
    (∑ c : Fin g.totalVertices → Fin 2, Ψ c * F c (c v))
      = (1 / 2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2, Ψ c * ∑ y : Fin 2, F c y := by
  have hflip : (∑ c : Fin g.totalVertices → Fin 2, Ψ c * F c (c v))
      = ∑ c : Fin g.totalVertices → Fin 2, Ψ c * F c (bitFlip (c v)) := by
    rw [← Equiv.sum_comp (flipAt g v) (fun c => Ψ c * F c (c v))]
    exact Finset.sum_congr rfl (fun c _ => by rw [hΨ c, hF c, flipAt_self])
  have h2 : (2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2, Ψ c * F c (c v)
      = ∑ c : Fin g.totalVertices → Fin 2, Ψ c * ∑ y : Fin 2, F c y := by
    calc (2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2, Ψ c * F c (c v)
        = (∑ c : Fin g.totalVertices → Fin 2, Ψ c * F c (c v))
          + ∑ c : Fin g.totalVertices → Fin 2, Ψ c * F c (bitFlip (c v)) := by
          rw [← hflip]; ring
      _ = ∑ c : Fin g.totalVertices → Fin 2, Ψ c * (F c (c v) + F c (bitFlip (c v))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun c _ => by ring)
      _ = ∑ c : Fin g.totalVertices → Fin 2, Ψ c * ∑ y : Fin 2, F c y :=
          Finset.sum_congr rfl (fun c _ => by rw [add_bitFlip_eq_sum])
  linear_combination (1 / 2 : ℂ) * h2

/-- The indicator of compatibility does not read an interior bit. -/
lemma ite_compatible_flip (g : ZXGraph m n) (v : Fin g.totalVertices) (hv : g.isInterior v)
    (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) (c : Fin g.totalVertices → Fin 2) :
    (if compatible g i j (flipAt g v c) then (1 : ℂ) else 0)
      = if compatible g i j c then 1 else 0 :=
  if_congr (by rw [flipAt_apply]; exact compatible_update g v hv i j c _) rfl rfl

/-! ### The gadget kernel -/

lemma hubEdges_eq (g : ZXGraph m n) (w₁ ℓ₁ : Fin g.totalVertices) (x : Fin 2)
    (c : Fin g.totalVertices → Fin 2) :
    hubEdges g w₁ ℓ₁ x c = sqrtHalf ^ hubCard g w₁ ℓ₁ * (-1) ^ (x.val * hubParity g w₁ ℓ₁ c) := by
  rw [hubEdges, ← Finset.prod_filter,
    Finset.prod_congr rfl (fun z _ => hadamardMatrix_apply x (c z)), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_pow_eq_pow_sum, hubParity, Finset.mul_sum, hubCard]

lemma legSum_eq (α : ℝ) (x : Fin 2) :
    legSum α x = sqrtHalf * (1 + (-1) ^ x.val * Complex.exp (Complex.I * (α : ℂ))) := by
  simp only [legSum, Fin.sum_univ_two, phaseFactor, hadamardMatrix_apply, Fin.isValue,
    Fin.val_zero, Fin.val_one, zero_mul, one_mul, pow_zero, mul_one]
  norm_num
  ring

lemma hubSum_eq (g : ZXGraph m n) (w₁ ℓ₁ : Fin g.totalVertices) (α : ℝ)
    (c : Fin g.totalVertices → Fin 2) :
    hubSum g w₁ ℓ₁ α c
      = sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1) * gadgetKernel α ((-1) ^ hubParity g w₁ ℓ₁ c) := by
  rw [hubSum, Fin.sum_univ_two, hubEdges_eq, hubEdges_eq, legSum_eq, legSum_eq, gadgetKernel]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_mul, one_mul, pow_zero, pow_succ]
  ring

lemma gadgetKernel_mul (α₁ α₂ : ℝ) (t : ℂ) (ht : t * t = 1) :
    gadgetKernel α₁ t * gadgetKernel α₂ t = 2 * gadgetKernel (α₁ + α₂) t := by
  simp only [gadgetKernel, Complex.ofReal_add, mul_add, Complex.exp_add]
  linear_combination (1 - Complex.exp (Complex.I * (α₁ : ℂ)) - Complex.exp (Complex.I * (α₂ : ℂ))
    + Complex.exp (Complex.I * (α₁ : ℂ)) * Complex.exp (Complex.I * (α₂ : ℂ))) * ht

/-- **Two gadgets on the same neighbourhood are one gadget at the summed
    phase**, times `2 s^{|N|+1}`. -/
lemma hubSum_mul (g : ZXGraph m n) (w₁ ℓ₁ : Fin g.totalVertices) (α₁ α₂ : ℝ)
    (c : Fin g.totalVertices → Fin 2) :
    hubSum g w₁ ℓ₁ α₁ c * hubSum g w₁ ℓ₁ α₂ c
      = (2 * sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1)) * hubSum g w₁ ℓ₁ (α₁ + α₂) c := by
  rw [hubSum_eq, hubSum_eq, hubSum_eq]
  have ht : ((-1 : ℂ) ^ hubParity g w₁ ℓ₁ c) * (-1) ^ hubParity g w₁ ℓ₁ c = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1)) ^ 2 * gadgetKernel_mul α₁ α₂ _ ht

/-! ### Separating the four gadget vertices -/

namespace IsGadgetFuseSite

variable {g : ZXGraph m n} {w₁ ℓ₁ w₂ ℓ₂ : Fin g.totalVertices}
  (hs : IsGadgetFuseSite g w₁ ℓ₁ w₂ ℓ₂)

include hs

lemma w₁_ne_ℓ₁ : w₁ ≠ ℓ₁ := by
  intro h
  have h1 := (hs.leg₁ w₁).mpr rfl
  rw [← h, g.adj_irrefl] at h1
  exact Bool.false_ne_true h1

lemma w₂_ne_ℓ₂ : w₂ ≠ ℓ₂ := by
  intro h
  have h1 := (hs.leg₂ w₂).mpr rfl
  rw [← h, g.adj_irrefl] at h1
  exact Bool.false_ne_true h1

lemma adj_hubs : g.adj w₁ w₂ = false := by
  rw [hs.nbrs w₂ hs.w₂_ne_ℓ₁ hs.w₂_ne_ℓ₂]
  exact g.adj_irrefl w₂

lemma adj_w₁_ℓ₂ : g.adj w₁ ℓ₂ = false := by
  rw [g.adj_symm]
  exact Bool.eq_false_iff.mpr (fun h => hs.hub_ne ((hs.leg₂ w₁).mp h))

lemma adj_w₂_ℓ₁ : g.adj w₂ ℓ₁ = false := by
  rw [g.adj_symm]
  exact Bool.eq_false_iff.mpr (fun h => hs.hub_ne ((hs.leg₁ w₂).mp h).symm)

lemma hubNbr_notMem (z : Fin g.totalVertices) (hz : hubNbr g w₁ ℓ₁ z) :
    z ∉ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ := by
  obtain ⟨h1, h2⟩ := hz
  rw [mem_gadgetVerts]
  rintro (h | h | h | h)
  · rw [h, g.adj_irrefl] at h1; exact Bool.false_ne_true h1
  · rw [h, hs.adj_hubs] at h1; exact Bool.false_ne_true h1
  · exact h2 h
  · rw [h, hs.adj_w₁_ℓ₂] at h1; exact Bool.false_ne_true h1

lemma hubNbr_iff (z : Fin g.totalVertices) :
    hubNbr g w₁ ℓ₁ z ↔ (g.adj w₂ z = true ∧ z ≠ ℓ₂) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hz2 : z ≠ ℓ₂ := fun h => by
      rw [h, hs.adj_w₁_ℓ₂] at h1; exact Bool.false_ne_true h1
    exact ⟨by rw [← hs.nbrs z h2 hz2]; exact h1, hz2⟩
  · rintro ⟨h1, h2⟩
    have hz1 : z ≠ ℓ₁ := fun h => by
      rw [h, hs.adj_w₂_ℓ₁] at h1; exact Bool.false_ne_true h1
    exact ⟨by rw [hs.nbrs z hz1 h2]; exact h1, hz1⟩

lemma w₁_notMem : w₁ ∉ insert w₂ (insert ℓ₁ (insert ℓ₂ (∅ : Finset (Fin g.totalVertices)))) := by
  simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
  rintro (h | h | h)
  · exact hs.hub_ne h
  · exact hs.w₁_ne_ℓ₁ h
  · exact hs.w₁_ne_ℓ₂ h

lemma w₂_notMem : w₂ ∉ insert ℓ₁ (insert ℓ₂ (∅ : Finset (Fin g.totalVertices))) := by
  simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
  rintro (h | h)
  · exact hs.w₂_ne_ℓ₁ h
  · exact hs.w₂_ne_ℓ₂ h

lemma ℓ₁_notMem : ℓ₁ ∉ insert ℓ₂ (∅ : Finset (Fin g.totalVertices)) := by
  simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
  exact hs.leg_ne

/-- A product over the four gadget vertices. -/
lemma prod_gadgetVerts (f : Fin g.totalVertices → ℂ) :
    (∏ z ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂, f z) = f w₁ * f w₂ * f ℓ₁ * f ℓ₂ := by
  rw [gadgetVerts, Finset.prod_insert hs.w₁_notMem, Finset.prod_insert hs.w₂_notMem,
    Finset.prod_insert hs.ℓ₁_notMem, Finset.prod_insert (Finset.notMem_empty ℓ₂),
    Finset.prod_empty]
  ring

/-- The vertex product of `g`: the rest, times the two leg factors. -/
lemma vertexProd_gadget (c : Fin g.totalVertices → Fin 2) :
    (∏ z : Fin g.totalVertices, vertexWeight g c z)
      = (∏ z, if z ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ then 1 else vertexWeight g c z) *
        (phaseFactor (g.phase (interiorIndex g ℓ₁ hs.interior_ℓ₁)) (c ℓ₁) *
          phaseFactor (g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂)) (c ℓ₂)) := by
  rw [prod_split_mem (gadgetVerts g w₁ ℓ₁ w₂ ℓ₂), hs.prod_gadgetVerts,
    vertexWeight_phase_zero g w₁ hs.interior_w₁ hs.phase_w₁,
    vertexWeight_phase_zero g w₂ hs.interior_w₂ hs.phase_w₂,
    vertexWeight_interior g c hs.interior_ℓ₁, vertexWeight_interior g c hs.interior_ℓ₂]
  simp only [phaseFactor]
  ring

/-- The vertex product of the fused graph: the same rest, times the fused leg. -/
lemma vertexProd_gadgetFuse (c : Fin g.totalVertices → Fin 2) :
    (∏ z : Fin g.totalVertices, vertexWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂) c z)
      = (∏ z, if z ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ then 1 else vertexWeight g c z) *
        phaseFactor (g.phase (interiorIndex g ℓ₁ hs.interior_ℓ₁)
          + g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂)) (c ℓ₁) := by
  rw [prod_split_mem (gadgetVerts g w₁ ℓ₁ w₂ ℓ₂), hs.prod_gadgetVerts,
    vertexWeight_gadgetFuse_of_ne g ℓ₁ w₂ ℓ₂ _ _ c hs.w₁_ne_ℓ₁ hs.hub_ne hs.w₁_ne_ℓ₂,
    vertexWeight_phase_zero g w₁ hs.interior_w₁ hs.phase_w₁,
    vertexWeight_gadgetFuse_w₂ g ℓ₁ w₂ ℓ₂ _ _ c hs.interior_w₂ hs.w₂_ne_ℓ₁,
    vertexWeight_gadgetFuse_ℓ₁, vertexWeight_gadgetFuse_ℓ₂ g ℓ₁ w₂ ℓ₂ _ _ c hs.leg_ne.symm,
    Finset.prod_congr rfl (fun z hz => show
      (if z ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ then (1 : ℂ)
        else vertexWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂) c z)
      = if z ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ then 1 else vertexWeight g c z from by
      by_cases hz' : z ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂
      · rw [ite_eq_left hz', ite_eq_left hz']
      · rw [mem_gadgetVerts] at hz'
        rw [ite_eq_right (by rw [mem_gadgetVerts]; exact hz'), ite_eq_right (by rw [mem_gadgetVerts]; exact hz'),
          vertexWeight_gadgetFuse_of_ne g ℓ₁ w₂ ℓ₂ _ _ c (fun h => hz' (Or.inr (Or.inr (Or.inl h))))
            (fun h => hz' (Or.inr (Or.inl h))) (fun h => hz' (Or.inr (Or.inr (Or.inr h))))])]
  ring

/-! #### Peeling the gadget edges off the edge product -/

lemma peel_ℓ₂ (c : Fin g.totalVertices → Fin 2) :
    (∏ z, if z ∉ insert ℓ₂ (∅ : Finset (Fin g.totalVertices)) ∧ g.adj ℓ₂ z = true then
        hadamardMatrix (c ℓ₂) (c z) else 1)
      = hadamardMatrix (c ℓ₂) (c w₂) :=
  prod_ite_iff_one _ _ w₂ (fun z => by
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false, hs.leg₂ z]
    exact ⟨fun h => h.2, fun h => ⟨fun h' => hs.w₂_ne_ℓ₂ (h.symm.trans h'), h⟩⟩)

lemma peel_ℓ₁ (c : Fin g.totalVertices → Fin 2) :
    (∏ z, if z ∉ insert ℓ₁ (insert ℓ₂ (∅ : Finset (Fin g.totalVertices))) ∧ g.adj ℓ₁ z = true then
        hadamardMatrix (c ℓ₁) (c z) else 1)
      = hadamardMatrix (c ℓ₁) (c w₁) :=
  prod_ite_iff_one _ _ w₁ (fun z => by
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false, hs.leg₁ z]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rintro (h' | h')
    · exact hs.w₁_ne_ℓ₁ (h.symm.trans h')
    · exact hs.w₁_ne_ℓ₂ (h.symm.trans h'))

lemma peel_w₂ (c : Fin g.totalVertices → Fin 2) :
    (∏ z, if z ∉ insert w₂ (insert ℓ₁ (insert ℓ₂ (∅ : Finset (Fin g.totalVertices))))
        ∧ g.adj w₂ z = true then hadamardMatrix (c w₂) (c z) else 1)
      = hubEdges g w₁ ℓ₁ (c w₂) c := by
  refine Finset.prod_congr rfl fun z _ => if_congr ?_ rfl rfl
  rw [hs.hubNbr_iff z]
  simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h => h1 (Or.inr (Or.inr h))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rintro (h | h | h)
    · rw [h, g.adj_irrefl] at h1; exact Bool.false_ne_true h1
    · rw [h, hs.adj_w₂_ℓ₁] at h1; exact Bool.false_ne_true h1
    · exact h2 h

lemma peel_w₁ (c : Fin g.totalVertices → Fin 2) :
    (∏ z, if z ∉ insert w₁ (insert w₂ (insert ℓ₁ (insert ℓ₂ (∅ : Finset (Fin g.totalVertices)))))
        ∧ g.adj w₁ z = true then hadamardMatrix (c w₁) (c z) else 1)
      = hubEdges g w₁ ℓ₁ (c w₁) c := by
  refine Finset.prod_congr rfl fun z _ => if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h => h1 ((mem_gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ z).mpr (Or.inr (Or.inr (Or.inl h))))⟩
  · intro hz
    exact ⟨hs.hubNbr_notMem z hz, hz.1⟩

/-- The edge product of `g`: the rest, times the two leg edges and the two
    hubs' edges into the neighbourhood. -/
lemma edgeProd_gadget (c : Fin g.totalVertices → Fin 2) :
    (∏ p : Fin g.totalVertices × Fin g.totalVertices, edgeFactor g c p)
      = edgeProdAvoiding (N := g.totalVertices) g.adj (gadgetVerts g w₁ ℓ₁ w₂ ℓ₂) c *
        (hadamardMatrix (c ℓ₂) (c w₂) * hadamardMatrix (c ℓ₁) (c w₁) *
          hubEdges g w₁ ℓ₁ (c w₂) c * hubEdges g w₁ ℓ₁ (c w₁) c) := by
  rw [Finset.prod_congr rfl (fun p _ => edgeFactor_eq_pairFactor g c p), ← edgeProdAvoiding_empty,
    edgeProdAvoiding_insert (N := g.totalVertices) g.adj g.adj_symm ∅ ℓ₂
      (Finset.notMem_empty ℓ₂) c, hs.peel_ℓ₂ c,
    edgeProdAvoiding_insert (N := g.totalVertices) g.adj g.adj_symm _ ℓ₁ hs.ℓ₁_notMem c,
    hs.peel_ℓ₁ c,
    edgeProdAvoiding_insert (N := g.totalVertices) g.adj g.adj_symm _ w₂ hs.w₂_notMem c,
    hs.peel_w₂ c,
    edgeProdAvoiding_insert (N := g.totalVertices) g.adj g.adj_symm _ w₁ hs.w₁_notMem c,
    hs.peel_w₁ c]
  rw [gadgetVerts]
  ring

omit hs in
lemma peel_fuse_ℓ₂ (c : Fin g.totalVertices → Fin 2) :
    (∏ z, if z ∉ insert ℓ₂ (∅ : Finset (Fin g.totalVertices)) ∧ gadgetFuseAdj g w₂ ℓ₂ ℓ₂ z = true
        then hadamardMatrix (c ℓ₂) (c z) else 1) = 1 :=
  prod_ite_iff_none _ _ (fun z h => by rw [gadgetFuseAdj_leg] at h; exact Bool.false_ne_true h.2)

lemma peel_fuse_ℓ₁ (c : Fin g.totalVertices → Fin 2) :
    (∏ z, if z ∉ insert ℓ₁ (insert ℓ₂ (∅ : Finset (Fin g.totalVertices)))
        ∧ gadgetFuseAdj g w₂ ℓ₂ ℓ₁ z = true then hadamardMatrix (c ℓ₁) (c z) else 1)
      = hadamardMatrix (c ℓ₁) (c w₁) :=
  prod_ite_iff_one _ _ w₁ (fun z => by
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
    constructor
    · rintro ⟨-, h⟩
      exact (hs.leg₁ z).mp (adj_of_gadgetFuseAdj g w₂ ℓ₂ ℓ₁ z h)
    · intro h
      rw [h, gadgetFuseAdj_of_ne g w₂ ℓ₂ ℓ₁ w₁ hs.w₂_ne_ℓ₁.symm hs.leg_ne hs.hub_ne hs.w₁_ne_ℓ₂,
        (hs.leg₁ w₁).mpr rfl]
      refine ⟨?_, rfl⟩
      rintro (h' | h')
      · exact hs.w₁_ne_ℓ₁ h'
      · exact hs.w₁_ne_ℓ₂ h')

omit hs in
lemma peel_fuse_w₂ (c : Fin g.totalVertices → Fin 2) :
    (∏ z, if z ∉ insert w₂ (insert ℓ₁ (insert ℓ₂ (∅ : Finset (Fin g.totalVertices))))
        ∧ gadgetFuseAdj g w₂ ℓ₂ w₂ z = true then hadamardMatrix (c w₂) (c z) else 1) = 1 :=
  prod_ite_iff_none _ _ (fun z h => by rw [gadgetFuseAdj_hub] at h; exact Bool.false_ne_true h.2)

lemma peel_fuse_w₁ (c : Fin g.totalVertices → Fin 2) :
    (∏ z, if z ∉ insert w₁ (insert w₂ (insert ℓ₁ (insert ℓ₂ (∅ : Finset (Fin g.totalVertices)))))
        ∧ gadgetFuseAdj g w₂ ℓ₂ w₁ z = true then hadamardMatrix (c w₁) (c z) else 1)
      = hubEdges g w₁ ℓ₁ (c w₁) c := by
  refine Finset.prod_congr rfl fun z _ => if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨adj_of_gadgetFuseAdj g w₂ ℓ₂ w₁ z h2,
      fun h => h1 ((mem_gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ z).mpr (Or.inr (Or.inr (Or.inl h))))⟩
  · intro hz
    have hz0 := hs.hubNbr_notMem z hz
    have hz' := hz0
    rw [mem_gadgetVerts] at hz'
    refine ⟨hz0, ?_⟩
    rw [gadgetFuseAdj_of_ne g w₂ ℓ₂ w₁ z hs.hub_ne hs.w₁_ne_ℓ₂
      (fun h => hz' (Or.inr (Or.inl h))) (fun h => hz' (Or.inr (Or.inr (Or.inr h))))]
    exact hz.1

/-- The edge product of the fused graph: the same rest, times the fused leg's
    edge and the first hub's edges. -/
lemma edgeProd_gadgetFuse (c : Fin g.totalVertices → Fin 2) :
    (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        edgeFactor (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂) c p)
      = edgeProdAvoiding (N := g.totalVertices) g.adj (gadgetVerts g w₁ ℓ₁ w₂ ℓ₂) c *
        (hadamardMatrix (c ℓ₁) (c w₁) * hubEdges g w₁ ℓ₁ (c w₁) c) := by
  have h1 : (∏ p : Fin g.totalVertices × Fin g.totalVertices,
        edgeFactor (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂) c p)
      = edgeProdAvoiding (N := g.totalVertices) (gadgetFuseAdj g w₂ ℓ₂) ∅ c := by
    rw [edgeProdAvoiding_empty]
    exact Finset.prod_congr rfl (fun p _ => rfl)
  rw [h1,
    edgeProdAvoiding_insert (N := g.totalVertices) _ (gadgetFuseAdj_symm g w₂ ℓ₂) ∅ ℓ₂
      (Finset.notMem_empty ℓ₂) c, peel_fuse_ℓ₂ c,
    edgeProdAvoiding_insert (N := g.totalVertices) _ (gadgetFuseAdj_symm g w₂ ℓ₂) _ ℓ₁
      hs.ℓ₁_notMem c, hs.peel_fuse_ℓ₁ c,
    edgeProdAvoiding_insert (N := g.totalVertices) _ (gadgetFuseAdj_symm g w₂ ℓ₂) _ w₂
      hs.w₂_notMem c, peel_fuse_w₂ c,
    edgeProdAvoiding_insert (N := g.totalVertices) _ (gadgetFuseAdj_symm g w₂ ℓ₂) _ w₁
      hs.w₁_notMem c, hs.peel_fuse_w₁ c,
    edgeProdAvoiding_congr_adj (N := g.totalVertices) (gadgetFuseAdj g w₂ ℓ₂) g.adj _ c
      (fun i j hi hj => by
      have hi' := fun h => hi ((mem_gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ i).mpr h)
      have hj' := fun h => hj ((mem_gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ j).mpr h)
      exact gadgetFuseAdj_of_ne g w₂ ℓ₂ i j (fun h => hi' (Or.inr (Or.inl h)))
        (fun h => hi' (Or.inr (Or.inr (Or.inr h)))) (fun h => hj' (Or.inr (Or.inl h)))
        (fun h => hj' (Or.inr (Or.inr (Or.inr h)))))]
  rw [gadgetVerts]
  ring

/-! #### The whole-assignment weights -/

lemma assignWeight_gadget (c : Fin g.totalVertices → Fin 2) :
    assignWeight g c
      = gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
        ((phaseFactor (g.phase (interiorIndex g ℓ₁ hs.interior_ℓ₁)) (c ℓ₁) *
            hadamardMatrix (c ℓ₁) (c w₁)) *
          (phaseFactor (g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂)) (c ℓ₂) *
            hadamardMatrix (c ℓ₂) (c w₂)) *
          hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c) := by
  rw [assignWeight, hs.vertexProd_gadget c, hs.edgeProd_gadget c, gadgetRest]
  ring

lemma assignWeight_gadgetFuse (c : Fin g.totalVertices → Fin 2) :
    assignWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂) c
      = gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
        ((phaseFactor (g.phase (interiorIndex g ℓ₁ hs.interior_ℓ₁)
              + g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂)) (c ℓ₁) *
            hadamardMatrix (c ℓ₁) (c w₁)) *
          hubEdges g w₁ ℓ₁ (c w₁) c) := by
  show (∏ z : Fin g.totalVertices,
      vertexWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂) c z) *
    (∏ p : Fin g.totalVertices × Fin g.totalVertices,
      edgeFactor (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂) c p) = _
  rw [hs.vertexProd_gadgetFuse c, hs.edgeProd_gadgetFuse c, gadgetRest]
  ring

/-! #### What each factor reads -/

omit hs in
lemma gadgetRest_congr (c c' : Fin g.totalVertices → Fin 2)
    (h : ∀ z, z ∉ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ → c z = c' z) :
    gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c = gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c' := by
  rw [gadgetRest, gadgetRest, edgeProdAvoiding_congr (N := g.totalVertices) g.adj _ c c' h]
  refine congrArg
    (· * edgeProdAvoiding (N := g.totalVertices) g.adj (gadgetVerts g w₁ ℓ₁ w₂ ℓ₂) c') ?_
  refine Finset.prod_congr rfl fun z _ => ?_
  by_cases hz : z ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂
  · rw [ite_eq_left hz, ite_eq_left hz]
  · rw [ite_eq_right hz, ite_eq_right hz, vertexWeight_congr g c c' z (h z hz)]

omit hs in
lemma gadgetRest_flip (v : Fin g.totalVertices) (hv : v ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂)
    (c : Fin g.totalVertices → Fin 2) :
    gadgetRest g w₁ ℓ₁ w₂ ℓ₂ (flipAt g v c) = gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c :=
  gadgetRest_congr _ _ (fun _ hz => flipAt_of_ne g v c (fun h => hz (h ▸ hv)))

omit hs in
lemma hubEdges_congr (x : Fin 2) (c c' : Fin g.totalVertices → Fin 2)
    (h : ∀ z, hubNbr g w₁ ℓ₁ z → c z = c' z) :
    hubEdges g w₁ ℓ₁ x c = hubEdges g w₁ ℓ₁ x c' := by
  refine Finset.prod_congr rfl fun z _ => ?_
  by_cases hz : hubNbr g w₁ ℓ₁ z
  · rw [ite_eq_left hz, ite_eq_left hz, h z hz]
  · rw [ite_eq_right hz, ite_eq_right hz]

lemma hubEdges_flip (v : Fin g.totalVertices) (hv : v ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂) (x : Fin 2)
    (c : Fin g.totalVertices → Fin 2) :
    hubEdges g w₁ ℓ₁ x (flipAt g v c) = hubEdges g w₁ ℓ₁ x c :=
  hubEdges_congr x _ _ (fun z hz => flipAt_of_ne g v c (fun h => hs.hubNbr_notMem z hz (h ▸ hv)))

lemma hubSum_flip (v : Fin g.totalVertices) (hv : v ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂) (α : ℝ)
    (c : Fin g.totalVertices → Fin 2) :
    hubSum g w₁ ℓ₁ α (flipAt g v c) = hubSum g w₁ ℓ₁ α c :=
  Finset.sum_congr rfl fun x _ => by rw [hs.hubEdges_flip v hv x c]

omit hs in
lemma w₁_mem : w₁ ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ := (mem_gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ w₁).mpr (Or.inl rfl)

omit hs in
lemma w₂_mem : w₂ ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ :=
  (mem_gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ w₂).mpr (Or.inr (Or.inl rfl))

omit hs in
lemma ℓ₁_mem : ℓ₁ ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ :=
  (mem_gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ ℓ₁).mpr (Or.inr (Or.inr (Or.inl rfl)))

omit hs in
lemma ℓ₂_mem : ℓ₂ ∈ gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ :=
  (mem_gadgetVerts g w₁ ℓ₁ w₂ ℓ₂ ℓ₂).mpr (Or.inr (Or.inr (Or.inr rfl)))

/-! #### Summing the four gadget bits out -/

/-- An entry of `graphDenote g`, with the two gadgets summed out. -/
lemma graphDenote_gadget_apply (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    graphDenote g i j
      = (1 / 16 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c) *
            (hubSum g w₁ ℓ₁ (g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂)) c *
              hubSum g w₁ ℓ₁ (g.phase (interiorIndex g ℓ₁ hs.interior_ℓ₁)) c) := by
  set α₁ := g.phase (interiorIndex g ℓ₁ hs.interior_ℓ₁) with hα₁
  set α₂ := g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂) with hα₂
  have h0 : graphDenote g i j
      = ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            (phaseFactor α₁ (c ℓ₁) * hadamardMatrix (c ℓ₁) (c w₁)) *
            hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c) *
          (phaseFactor α₂ (c ℓ₂) * hadamardMatrix (c ℓ₂) (c w₂)) := by
    show (∑ c : Fin g.totalVertices → Fin 2,
      (if compatible g i j c then (1 : ℂ) else 0) * assignWeight g c) = _
    exact Finset.sum_congr rfl (fun c _ => by rw [hs.assignWeight_gadget c]; ring)
  have h1 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            (phaseFactor α₁ (c ℓ₁) * hadamardMatrix (c ℓ₁) (c w₁)) *
            hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c) *
          (phaseFactor α₂ (c ℓ₂) * hadamardMatrix (c ℓ₂) (c w₂)))
      = (1 / 2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            (phaseFactor α₁ (c ℓ₁) * hadamardMatrix (c ℓ₁) (c w₁)) *
            hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c) *
          legSum α₂ (c w₂) :=
    sum_resum_bit g ℓ₂
      (fun c => (if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
        (phaseFactor α₁ (c ℓ₁) * hadamardMatrix (c ℓ₁) (c w₁)) *
        hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c)
      (fun c => by
        simp only [ite_compatible_flip g ℓ₂ hs.interior_ℓ₂, gadgetRest_flip ℓ₂ ℓ₂_mem,
          hs.hubEdges_flip ℓ₂ ℓ₂_mem, flipAt_of_ne g ℓ₂ c hs.leg_ne,
          flipAt_of_ne g ℓ₂ c hs.w₁_ne_ℓ₂, flipAt_of_ne g ℓ₂ c hs.w₂_ne_ℓ₂])
      (fun c y => phaseFactor α₂ y * hadamardMatrix y (c w₂))
      (fun c y => by simp only [flipAt_of_ne g ℓ₂ c hs.w₂_ne_ℓ₂])
  have h2 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            (phaseFactor α₁ (c ℓ₁) * hadamardMatrix (c ℓ₁) (c w₁)) *
            hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c) *
          legSum α₂ (c w₂))
      = ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c * legSum α₂ (c w₂)) *
          (phaseFactor α₁ (c ℓ₁) * hadamardMatrix (c ℓ₁) (c w₁)) :=
    Finset.sum_congr rfl (fun c _ => by ring)
  have h3 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c * legSum α₂ (c w₂)) *
          (phaseFactor α₁ (c ℓ₁) * hadamardMatrix (c ℓ₁) (c w₁)))
      = (1 / 2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c * legSum α₂ (c w₂)) *
          legSum α₁ (c w₁) :=
    sum_resum_bit g ℓ₁
      (fun c => (if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
        hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c * legSum α₂ (c w₂))
      (fun c => by
        simp only [ite_compatible_flip g ℓ₁ hs.interior_ℓ₁, gadgetRest_flip ℓ₁ ℓ₁_mem,
          hs.hubEdges_flip ℓ₁ ℓ₁_mem, flipAt_of_ne g ℓ₁ c hs.w₁_ne_ℓ₁,
          flipAt_of_ne g ℓ₁ c hs.w₂_ne_ℓ₁])
      (fun c y => phaseFactor α₁ y * hadamardMatrix y (c w₁))
      (fun c y => by simp only [flipAt_of_ne g ℓ₁ c hs.w₁_ne_ℓ₁])
  have h4 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c * hubEdges g w₁ ℓ₁ (c w₂) c * legSum α₂ (c w₂)) *
          legSum α₁ (c w₁))
      = ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c * legSum α₁ (c w₁)) *
          (hubEdges g w₁ ℓ₁ (c w₂) c * legSum α₂ (c w₂)) :=
    Finset.sum_congr rfl (fun c _ => by ring)
  have h5 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c * legSum α₁ (c w₁)) *
          (hubEdges g w₁ ℓ₁ (c w₂) c * legSum α₂ (c w₂)))
      = (1 / 2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c * legSum α₁ (c w₁)) *
          hubSum g w₁ ℓ₁ α₂ c :=
    sum_resum_bit g w₂
      (fun c => (if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
        hubEdges g w₁ ℓ₁ (c w₁) c * legSum α₁ (c w₁))
      (fun c => by
        simp only [ite_compatible_flip g w₂ hs.interior_w₂, gadgetRest_flip w₂ w₂_mem,
          hs.hubEdges_flip w₂ w₂_mem, flipAt_of_ne g w₂ c hs.hub_ne])
      (fun c y => hubEdges g w₁ ℓ₁ y c * legSum α₂ y)
      (fun c y => by simp only [hs.hubEdges_flip w₂ w₂_mem])
  have h6 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c * legSum α₁ (c w₁)) *
          hubSum g w₁ ℓ₁ α₂ c)
      = ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubSum g w₁ ℓ₁ α₂ c) *
          (hubEdges g w₁ ℓ₁ (c w₁) c * legSum α₁ (c w₁)) :=
    Finset.sum_congr rfl (fun c _ => by ring)
  have h7 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubSum g w₁ ℓ₁ α₂ c) *
          (hubEdges g w₁ ℓ₁ (c w₁) c * legSum α₁ (c w₁)))
      = (1 / 2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubSum g w₁ ℓ₁ α₂ c) *
          hubSum g w₁ ℓ₁ α₁ c :=
    sum_resum_bit g w₁
      (fun c => (if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
        hubSum g w₁ ℓ₁ α₂ c)
      (fun c => by
        simp only [ite_compatible_flip g w₁ hs.interior_w₁, gadgetRest_flip w₁ w₁_mem,
          hs.hubSum_flip w₁ w₁_mem])
      (fun c y => hubEdges g w₁ ℓ₁ y c * legSum α₁ y)
      (fun c y => by simp only [hs.hubEdges_flip w₁ w₁_mem])
  have h8 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubSum g w₁ ℓ₁ α₂ c) *
          hubSum g w₁ ℓ₁ α₁ c)
      = ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c) *
            (hubSum g w₁ ℓ₁ α₂ c * hubSum g w₁ ℓ₁ α₁ c) :=
    Finset.sum_congr rfl (fun c _ => by ring)
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  ring

/-- An entry of the fused graph's denotation, with the fused gadget summed out. -/
lemma graphDenote_gadgetFuse_apply (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    graphDenote (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂) i j
      = (1 / 4 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c) *
            hubSum g w₁ ℓ₁ (g.phase (interiorIndex g ℓ₁ hs.interior_ℓ₁)
              + g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂)) c := by
  set α := g.phase (interiorIndex g ℓ₁ hs.interior_ℓ₁)
    + g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂) with hα
  have h0 : graphDenote (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂) i j
      = ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c) *
          (phaseFactor α (c ℓ₁) * hadamardMatrix (c ℓ₁) (c w₁)) := by
    show (∑ c : Fin g.totalVertices → Fin 2,
      (if compatible g i j c then (1 : ℂ) else 0) *
        assignWeight (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂) c) = _
    exact Finset.sum_congr rfl (fun c _ => by rw [hs.assignWeight_gadgetFuse c]; ring)
  have h1 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c) *
          (phaseFactor α (c ℓ₁) * hadamardMatrix (c ℓ₁) (c w₁)))
      = (1 / 2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c) *
          legSum α (c w₁) :=
    sum_resum_bit g ℓ₁
      (fun c => (if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
        hubEdges g w₁ ℓ₁ (c w₁) c)
      (fun c => by
        simp only [ite_compatible_flip g ℓ₁ hs.interior_ℓ₁, gadgetRest_flip ℓ₁ ℓ₁_mem,
          hs.hubEdges_flip ℓ₁ ℓ₁_mem, flipAt_of_ne g ℓ₁ c hs.w₁_ne_ℓ₁])
      (fun c y => phaseFactor α y * hadamardMatrix y (c w₁))
      (fun c y => by simp only [flipAt_of_ne g ℓ₁ c hs.w₁_ne_ℓ₁])
  have h2 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c *
            hubEdges g w₁ ℓ₁ (c w₁) c) *
          legSum α (c w₁))
      = ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c) *
          (hubEdges g w₁ ℓ₁ (c w₁) c * legSum α (c w₁)) :=
    Finset.sum_congr rfl (fun c _ => by ring)
  have h3 : (∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c) *
          (hubEdges g w₁ ℓ₁ (c w₁) c * legSum α (c w₁)))
      = (1 / 2 : ℂ) * ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c) *
          hubSum g w₁ ℓ₁ α c :=
    sum_resum_bit g w₁
      (fun c => (if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c)
      (fun c => by
        simp only [ite_compatible_flip g w₁ hs.interior_w₁, gadgetRest_flip w₁ w₁_mem])
      (fun c y => hubEdges g w₁ ℓ₁ y c * legSum α y)
      (fun c y => by simp only [hs.hubEdges_flip w₁ w₁_mem])
  rw [h0, h1, h2, h3]
  ring

/-- **Gadget fusion, up to the scalar of one gadget.** With `s = 1/√2` and `|N|`
    the size of the hub neighbourhood, `2 s^{|N|+1}` times the fused graph's
    denotation is `4` times the original's: the fused gadget is one gadget
    where two stood, and the isolated pair contributes `4`. -/
theorem graphDenote_gadgetFuse :
    (2 * sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1)) •
        graphDenote (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂)
      = (4 : ℂ) • graphDenote g := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [hs.graphDenote_gadget_apply i j, hs.graphDenote_gadgetFuse_apply i j]
  have hk : (∑ c : Fin g.totalVertices → Fin 2,
        ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c) *
          (hubSum g w₁ ℓ₁ (g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂)) c *
            hubSum g w₁ ℓ₁ (g.phase (interiorIndex g ℓ₁ hs.interior_ℓ₁)) c))
      = (2 * sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1)) *
        ∑ c : Fin g.totalVertices → Fin 2,
          ((if compatible g i j c then (1 : ℂ) else 0) * gadgetRest g w₁ ℓ₁ w₂ ℓ₂ c) *
            hubSum g w₁ ℓ₁ (g.phase (interiorIndex g ℓ₁ hs.interior_ℓ₁)
              + g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂)) c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm (hubSum g w₁ ℓ₁ (g.phase (interiorIndex g ℓ₂ hs.interior_ℓ₂)) c), hubSum_mul]
    ring
  rw [hk]
  ring

/-- **Gadget fusion is sound up to a nonzero scalar.** -/
theorem graphEquiv_gadgetFuse :
    GraphEquiv (graphDenote (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂))
      (graphDenote g) := by
  have hκ : (2 * sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1)) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ sqrtHalf_ne_zero)
  refine ⟨4 / (2 * sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1)),
    div_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hκ, ?_⟩
  calc graphDenote (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂)
      = (2 * sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1))⁻¹ • ((2 * sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1)) •
          graphDenote (gadgetFuse g ℓ₁ w₂ ℓ₂ hs.interior_ℓ₁ hs.interior_ℓ₂)) :=
        (inv_smul_smul₀ hκ _).symm
    _ = (2 * sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1))⁻¹ • ((4 : ℂ) • graphDenote g) := by
        rw [hs.graphDenote_gadgetFuse]
    _ = (4 / (2 * sqrtHalf ^ (hubCard g w₁ ℓ₁ + 1))) • graphDenote g := by
        rw [smul_smul]
        exact congrArg (fun k : ℂ => k • graphDenote g) (by ring)

end IsGadgetFuseSite

/-! ## Splitting an edge at the boundary -/

/-- **Split the edge `b — v` into `b — s₁ — s₂ — v`** through two phase-`0`
    interior spiders `s₁` (index `g.totalVertices`) and `s₂`
    (index `g.totalVertices + 1`). This is `extendEdge`; the name records its
    use, at an edge from a boundary vertex `b` to the interior vertex `v`. -/
def boundarySplit (g : ZXGraph m n) (b v : Fin g.totalVertices) : ZXGraph m n :=
  g.extendEdge b v

/-- **Splitting an edge preserves the denotation exactly**: the three Hadamard
    edges of the path contract to the one they replace. -/
theorem graphDenote_boundarySplit (g : ZXGraph m n) (b v : Fin g.totalVertices)
    (hbv : g.adj b v = true) : graphDenote (boundarySplit g b v) = graphDenote g :=
  graphDenote_extendEdge g b v hbv

end

end CatCrypt.Quantum.ZXGraph
