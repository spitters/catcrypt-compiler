/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Cost.Objective

/-!
# Selection under an objective and pass certificates

A choice of one candidate per segment is scored by an objective. For an objective monotone in
one additive component, the segment-local minima are optimal (`sum_local_le`). When the
candidates trade an additive component against a component joined by maximum, they are not; for
the product objective `choiceCost`, the search over caps on the maximum is optimal
(`capSearch_le`).

A rewrite pass is certified by its semantic square and an allowed increase of the components
(`PassCert`); certificates compose along the Kleisli composition of partial passes, adding the
allowed increases (`PassCert.comp`).

## Main definitions

* `Cand`, `choiceCost`: the candidates of a segment and the product objective of a choice.
* `capPick`: the candidate of least additive component under a cap.
* `capSearch`: the cheapest of the segment-local choices under each cap.
* `PassCert`: a partial pass with its semantic square and an allowed increase of the components.

## Main results

* `sum_local_le`: pointwise smaller entries have a smaller sum.
* `capSearch_le`: cap search is optimal for the product objective.
* `Res.add_assoc`, `Res.add_empty`: `Res.add` is associative with unit `{}`.
* `PassCert.id`, `PassCert.comp`: the identity pass and the composition of certified passes.
* `PassCert.objective_le`: a pass certified with grade `{}` raises no objective.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Dialect

/-! ### The limit of segment-local choice -/

/-- A candidate of a segment: an additive component and a component joined by maximum. -/
abbrev Cand := ℕ × ℕ

/-- The product objective of one candidate per segment. -/
def choiceCost (ch : List Cand) : ℕ := (ch.map (·.1)).sum * (ch.map (·.2)).foldl max 0

/-- For an additive component, the segment-local minima give the global minimum. -/
theorem sum_local_le {as bs : List ℕ} (h : List.Forall₂ (· ≤ ·) as bs) : as.sum ≤ bs.sum := by
  induction h with
  | nil => simp
  | cons h _ ih => simp only [List.sum_cons]; omega

/-- With a component joined by maximum, the segment-local minimum of the product is not the
    global one: segment one has the candidates `(10, 2)` and `(4, 3)`, segment two has
    `(10, 2)`. -/
example : choiceCost [(4, 3), (10, 2)] = 42 ∧ choiceCost [(10, 2), (10, 2)] = 40 := by decide

/-- The candidate of least additive component under the cap `W`. -/
def capPick (W : ℕ) (seg : List Cand) : Option Cand := (seg.filter (·.2 ≤ W)).argmin (·.1)

/-- **Cap search** for the objective `J` of a choice: for each cap among the candidates' second
    components, the segment-local minima under the cap; the cheapest of these choices. -/
def capSearch (J : List Cand → ℕ) (segs : List (List Cand)) : Option (List Cand) :=
  ((segs.flatten.map (·.2)).filterMap fun W => segs.mapM (capPick W)).argmin J

/-- A left fold by `max` is bounded by `W` iff its start and every entry are. -/
theorem foldl_max_le_iff {W : ℕ} (l : List ℕ) (a : ℕ) :
    l.foldl max a ≤ W ↔ a ≤ W ∧ ∀ x ∈ l, x ≤ W := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp [ih, max_le_iff, and_assoc]

/-- A left fold by `max` is its start or an entry. -/
theorem foldl_max_eq_or_mem (l : List ℕ) (a : ℕ) : l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => grind

/-- The maximum of a nonempty list by a left fold from `0` is an entry. -/
theorem foldl_max_mem {l : List ℕ} (h : l ≠ []) : l.foldl max 0 ∈ l := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil h
  have := foldl_max_eq_or_mem t x
  simp only [List.foldl_cons, Nat.zero_max, List.mem_cons]
  grind

/-- Under a cap met by a candidate of the segment, `capPick` picks a candidate of the segment
    under the cap with an additive component no larger. -/
theorem capPick_spec {W : ℕ} {seg : List Cand} {c : Cand} (hc : c ∈ seg) (hW : c.2 ≤ W) :
    ∃ c', capPick W seg = some c' ∧ c' ∈ seg ∧ c'.1 ≤ c.1 ∧ c'.2 ≤ W := by
  have hm : c ∈ seg.filter (·.2 ≤ W) := by simp [hc, hW]
  obtain ⟨c', hc'⟩ : ∃ c', capPick W seg = some c' := by
    apply Option.ne_none_iff_exists'.mp
    simp only [capPick, ne_eq, List.argmin_eq_none]
    grind
  have hmem : c' ∈ seg.filter (·.2 ≤ W) := List.argmin_mem hc'
  refine ⟨c', hc', by grind, List.le_of_mem_argmin hm hc', by grind⟩

/-- The segment-local choice under a cap met by a choice `ch` exists, is pointwise no larger in
    the additive component and meets the cap. -/
theorem mapM_capPick {W : ℕ} {ch : List Cand} {segs : List (List Cand)}
    (hch : List.Forall₂ (fun c seg => c ∈ seg) ch segs) (hW : ∀ c ∈ ch, c.2 ≤ W) :
    ∃ ch', segs.mapM (capPick W) = some ch' ∧ List.Forall₂ (fun c' c => c'.1 ≤ c.1) ch' ch ∧
      ∀ c ∈ ch', c.2 ≤ W := by
  induction hch with
  | nil => exact ⟨[], rfl, .nil, by simp⟩
  | @cons c seg ch segs hc _ ih =>
    obtain ⟨c', h1, -, h2, h3⟩ := capPick_spec hc (hW c (by simp))
    obtain ⟨t, ht1, ht2, ht3⟩ := ih (fun x hx => hW x (by simp [hx]))
    refine ⟨c' :: t, ?_, .cons h2 ht2, ?_⟩
    · simp [List.mapM_cons, h1, ht1]
    · grind

/-- A candidate of a choice is a candidate of some segment. -/
theorem mem_flatten_of_forall₂ {ch : List Cand} {segs : List (List Cand)}
    (hch : List.Forall₂ (fun c seg => c ∈ seg) ch segs) {c : Cand} (hc : c ∈ ch) :
    c ∈ segs.flatten := by
  induction hch with
  | nil => simp at hc
  | cons h _ ih => grind

/-- A choice pointwise no larger in the additive component, under the maximum of `ch`, costs no
    more than `ch`. -/
theorem choiceCost_le_of_cap {ch' ch : List Cand}
    (h : List.Forall₂ (fun c' c => c'.1 ≤ c.1) ch' ch)
    (hW : ∀ c ∈ ch', c.2 ≤ (ch.map (·.2)).foldl max 0) : choiceCost ch' ≤ choiceCost ch := by
  unfold choiceCost
  apply Nat.mul_le_mul
  · exact sum_local_le (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr h))
  · rw [foldl_max_le_iff]
    exact ⟨Nat.zero_le _, fun x hx => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact hW c hc⟩

/-- Cap search is optimal for the product objective over all choices of one candidate per
    segment. -/
theorem capSearch_le {segs : List (List Cand)} {best ch : List Cand}
    (hb : capSearch choiceCost segs = some best)
    (hch : List.Forall₂ (fun c seg => c ∈ seg) ch segs) :
    choiceCost best ≤ choiceCost ch := by
  rcases ch with _ | ⟨c, t⟩
  · cases hch
    simp [capSearch] at hb
  set W := ((c :: t).map (·.2)).foldl max 0 with hWdef
  have hWmem : W ∈ (c :: t).map (·.2) := foldl_max_mem (by simp)
  have hle : ∀ x ∈ c :: t, x.2 ≤ W := by
    have := (foldl_max_le_iff (W := W) ((c :: t).map (·.2)) 0).mp le_rfl
    exact fun x hx => this.2 x.2 (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hWcap : W ∈ segs.flatten.map (·.2) := by
    obtain ⟨x, hx, hxW⟩ := List.mem_map.mp hWmem
    exact List.mem_map.mpr ⟨x, mem_flatten_of_forall₂ hch hx, hxW⟩
  obtain ⟨ch', h1, h2, h3⟩ := mapM_capPick hch hle
  have hmemL : ch' ∈ (segs.flatten.map (·.2)).filterMap fun W => segs.mapM (capPick W) :=
    List.mem_filterMap.mpr ⟨W, hWcap, h1⟩
  calc choiceCost best ≤ choiceCost ch' := List.le_of_mem_argmin hmemL hb
    _ ≤ choiceCost (c :: t) := choiceCost_le_of_cap h2 h3

/-! ### Pass certificates -/

/-- `Res.add` is associative. -/
theorem Res.add_assoc (a b c : Res) : (a.add b).add c = a.add (b.add c) := by
  cases a; cases b; cases c
  simp only [Res.add, Nat.add_assoc, max_assoc]

/-- `{}` is a right unit of `Res.add`. -/
theorem Res.add_empty (a : Res) : a.add {} = a := by
  cases a
  simp [Res.add]

/-- A certified pass: a partial pass `pass` whose output `q` at `p` is related to its input
    by the semantic square `R q p` and raises the components at most by the allowed increase
    `g`. The width of `Res.add` is a maximum, so the grade bounds the width by a maximum and the
    other components by a sum; the grade `{}` is non-increase. A total pass `f` is
    `some ∘ f`. -/
structure PassCert {α : Type} (res : α → Res) (R : α → α → Prop) (pass : α → Option α)
    (g : Res) : Prop where
  /-- The semantic square: the output is related to the input. -/
  sq : ∀ p q, pass p = some q → R q p
  /-- The components of the output are at most those of the input plus the allowed increase. -/
  le : ∀ p q, pass p = some q → res q ≤ (res p).add g

/-- The identity pass is certified with grade `{}` under a reflexive relation. -/
theorem PassCert.id {α : Type} {res : α → Res} {R : α → α → Prop} (hrefl : ∀ p, R p p) :
    PassCert res R some {} where
  sq p q h := by cases h; exact hrefl p
  le p q h := by cases h; rw [Res.add_empty]

/-- Certified passes compose along the Kleisli composition, under a transitive relation, with the
    sum of the allowed increases. -/
theorem PassCert.comp {α : Type} {res : α → Res} {R : α → α → Prop}
    {pass₁ pass₂ : α → Option α} {g₁ g₂ : Res}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (h₁ : PassCert res R pass₁ g₁) (h₂ : PassCert res R pass₂ g₂) :
    PassCert res R (fun p => pass₁ p >>= pass₂) (g₁.add g₂) where
  sq p r h := by
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp h
    exact htrans _ _ _ (h₂.sq q r hr) (h₁.sq p q hq)
  le p r h := by
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp h
    calc res r ≤ (res q).add g₂ := h₂.le q r hr
      _ ≤ ((res p).add g₁).add g₂ := Res.add_le_add (h₁.le p q hq) le_rfl
      _ = (res p).add (g₁.add g₂) := Res.add_assoc _ _ _

/-- A pass certified with grade `{}` raises no objective. -/
theorem PassCert.objective_le {α : Type} {res : α → Res} {R : α → α → Prop}
    {pass : α → Option α} (h : PassCert res R pass {}) (J : Objective) {p q : α}
    (hq : pass p = some q) : J.eval (res q) ≤ J.eval (res p) :=
  CatCrypt.Quantum.Dialect.objective_le res J (by simpa [Res.add_empty] using h.le p q hq)

end CatCrypt.Quantum.Dialect
