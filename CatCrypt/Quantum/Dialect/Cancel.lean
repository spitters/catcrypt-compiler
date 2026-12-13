/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Dialect.QuantumOps

/-!
# Cancellation along def-use

Cancellation of a self-inverse operation against its user on the value level: an operation
`o` with results `outs` whose user is the same operation `o` on exactly `outs` is removed
with that user, and the results of the user are replaced by the operands of the first operation.
The walk from the operation to its user passes only operations; the pass runs along the
top-level sequence of a program and its continuations, not inside the arms of a conditional or
the body of a loop, whose results leave through joins and carries.

## Main definitions

* `ren`, `substV`: renaming of values, in a program.
* `dropUser`: the program without the user of given values.
* `cancel`: the cancellation pass for a predicate of self-inverse operations.
* `selfInvOp`: the self-inverse gates of the value level.
* `LinRel`: the relation of two states of the linear-use check along a renaming.

## Main results

* `linGo_substV`: the linear-use check of a renamed program.
* `linGo_dropUser`, `linGo_cancel`: the check after dropping a user, after cancellation.
* `linear_cancel`: cancellation keeps linearity.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Dialect

/-- The value that replaces `i` when the values `frm` are replaced by `tgt`. -/
def ren (frm tgt : List ℕ) (i : ℕ) : ℕ :=
  match (frm.zip tgt).find? (·.1 = i) with
  | some p => p.2
  | none => i

/-- A program with every value renamed. -/
def substV {O : Type} (f : ℕ → ℕ) : Prog O → Prog O
  | .done => .done
  | .op o ins outs k => .op o (ins.map f) (outs.map f) (substV f k)
  | .ifBit b t e js k =>
      .ifBit (f b) (substV f t) (substV f e)
        (js.map fun j => ⟨j.ty, f j.out, f j.thn, f j.els⟩) (substV f k)
  | .whileBit g b body cs k =>
      .whileBit (substV f g) (f b) (substV f body)
        (cs.map fun c => ⟨c.ty, f c.out, f c.param, f c.init, f c.yld, f c.exit⟩) (substV f k)

/-- The program without the user of the values `vs`, when that user is the operation `o` on
    exactly `vs` and no conditional or loop comes before it; in the rest, its results and the
    values `vs` are replaced by `back`. An operation on other values is skipped without a test:
    it does not mention `vs`. -/
def dropUser {O : Type} [DecidableEq O] (o : O) (vs back : List ℕ) : Prog O → Option (Prog O)
  | .op o' ins outs k =>
      if o' = o ∧ ins = vs then some (substV (ren (outs ++ vs) (back ++ back)) k)
      else if ins.all (· ∉ vs) then (dropUser o vs back k).map (.op o' ins outs ·)
      else none
  | _ => none

/-- **Cancellation**, for the self-inverse operations `inv`: such an operation whose results
    are the operands, in order, of the same operation is removed with it. The pass runs along
    the top-level sequence and does not enter the arms of a conditional or a loop body. -/
def cancel {O : Type} [DecidableEq O] (inv : O → Bool) : Prog O → Prog O
  | .done => .done
  | .op o ins outs k =>
      if inv o then
        match dropUser o outs ins (cancel inv k) with
        | some k' => k'
        | none => .op o ins outs (cancel inv k)
      else .op o ins outs (cancel inv k)
  | .ifBit b t e js k => .ifBit b t e js (cancel inv k)
  | .whileBit g b body cs k => .whileBit g b body cs (cancel inv k)

/-- The self-inverse operations of the value level: the gates with that trait. -/
def selfInvOp : VOp → Bool
  | .inl (.gate _ g) => (trait g).selfInv
  | _ => false


/-! ### Renaming -/

/-- A value outside `frm` is not renamed. -/
theorem ren_of_not_mem {frm tgt : List ℕ} {i : ℕ} (h : i ∉ frm) : ren frm tgt i = i := by
  unfold ren
  have : (frm.zip tgt).find? (·.1 = i) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have := (List.of_mem_zip hp).1
    grind
  simp [this]

/-- The `j`-th value of `frm` goes to the `j`-th value of `tgt`. -/
theorem ren_getElem {frm tgt : List ℕ} (hn : frm.Nodup) (hl : frm.length = tgt.length) (j : ℕ)
    (hj : j < frm.length) : ren frm tgt frm[j] = tgt[j] := by
  induction frm generalizing tgt j with
  | nil => simp at hj
  | cons f frm ih =>
    cases tgt with
    | nil => simp at hl
    | cons t tgt =>
      have hf : f ∉ frm := (List.nodup_cons.mp hn).1
      cases j with
      | zero => simp [ren]
      | succ j =>
        have hj' : j < frm.length := by simpa using hj
        have := ih (List.nodup_cons.mp hn).2 (by simpa using hl) j (by simpa using hj)
        have hne : f ≠ frm[j] := fun h => hf (h ▸ List.getElem_mem _)
        simp only [ren, List.zip_cons_cons, List.find?_cons] at this ⊢
        grind

/-- The renaming on the concatenation of two renamings. -/
theorem ren_append {a b c d : List ℕ} (hl : a.length = c.length) (i : ℕ) :
    ren (a ++ b) (c ++ d) i = if i ∈ a then ren a c i else ren b d i := by
  unfold ren
  rw [List.zip_append hl, List.find?_append]
  split_ifs with h
  · have hs : ((a.zip c).find? (·.1 = i)).isSome := by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
      rw [List.find?_isSome]
      exact ⟨(a[j], c[j]'(hl ▸ hj)), List.mem_iff_getElem.mpr ⟨j, by simp [hj, ← hl], by simp⟩,
        by simp⟩
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hs
    simp [hp]
  · have : (a.zip c).find? (·.1 = i) = none := by
      rw [List.find?_eq_none]
      intro p hp
      have := (List.of_mem_zip hp).1
      grind
    simp [this]

/-- A value of `frm` is renamed into `tgt`. -/
theorem ren_mem {frm tgt : List ℕ} (hn : frm.Nodup) (hl : frm.length = tgt.length) {i : ℕ}
    (h : i ∈ frm) : ren frm tgt i ∈ tgt := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  grind [ren_getElem]

/-- Every value of `tgt` is the renaming of a value of `frm`. -/
theorem ren_surj {frm tgt : List ℕ} (hn : frm.Nodup) (hl : frm.length = tgt.length) {x : ℕ}
    (h : x ∈ tgt) : ∃ y ∈ frm, ren frm tgt y = x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  exact ⟨frm[j]'(hl ▸ hj), List.getElem_mem _, ren_getElem hn hl j _⟩

/-- The renaming is injective on `frm` when `tgt` has no repetition. -/
theorem ren_inj {frm tgt : List ℕ} (hn : frm.Nodup) (ht : tgt.Nodup)
    (hl : frm.length = tgt.length) {a b : ℕ} (ha : a ∈ frm) (hb : b ∈ frm)
    (h : ren frm tgt a = ren frm tgt b) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  grind [ren_getElem, List.Nodup.getElem_inj_iff]

/-! ### Selections under renaming -/

/-- The names of one type commute with a renaming. -/
theorem ofTy_map (τ : Ty) (tys : List Ty) (vs : List ℕ) (f : ℕ → ℕ) :
    ofTy τ tys (vs.map f) = (ofTy τ tys vs).map f := by
  induction tys generalizing vs with
  | nil => simp [ofTy]
  | cons t tys ih =>
    cases vs with
    | nil => simp [ofTy]
    | cons v vs =>
      have := ih vs
      by_cases ht : t = τ <;> simp_all [ofTy]

/-- The names of a list of one type are all of them. -/
theorem ofTy_replicate_self (τ : Ty) (vs : List ℕ) :
    ofTy τ (List.replicate vs.length τ) vs = vs := by
  induction vs with
  | nil => simp [ofTy]
  | cons v vs ih => simp_all [ofTy, List.replicate_succ]

/-- The selected qubit values commute with a renaming that keeps the types. -/
theorem qsel_map {α : Type} (ty : α → Ty) (f : α → ℕ) (g : α → α) (σ : ℕ → ℕ) (l : List α)
    (hty : ∀ a, ty (g a) = ty a) (hf : ∀ a, f (g a) = σ (f a)) :
    qsel ty f (l.map g) = (qsel ty f l).map σ := by
  induction l with
  | nil => simp [qsel]
  | cons a l ih => by_cases h : ty a = .qubit <;> simp_all [qsel]

/-- The classical names among renamed values are the renamed classical names. -/
theorem clsOf_map (tys : List Ty) (vs : List ℕ) (f : ℕ → ℕ) :
    clsOf tys (vs.map f) = (clsOf tys vs).map (Prod.map f id) := by
  induction tys generalizing vs with
  | nil => simp [clsOf]
  | cons t tys ih =>
    cases vs with
    | nil => simp [clsOf]
    | cons v vs =>
      have := ih vs
      by_cases ht : t = .qubit <;> simp_all [clsOf]

/-- Values of qubit type only have no classical names. -/
theorem clsOf_replicate_qubit (n : ℕ) (vs : List ℕ) :
    clsOf (List.replicate n .qubit) vs = [] := by
  simp only [clsOf, List.filter_eq_nil_iff]
  intro x hx
  simp [List.eq_of_mem_replicate (List.of_mem_zip hx).2]

/-- The selected classical values commute with a renaming that keeps the types. -/
theorem csel_map {α : Type} (ty : α → Ty) (f : α → ℕ) (g : α → α) (σ : ℕ → ℕ) (l : List α)
    (hty : ∀ a, ty (g a) = ty a) (hf : ∀ a, f (g a) = σ (f a)) :
    csel ty f (l.map g) = (csel ty f l).map (Prod.map σ id) := by
  induction l with
  | nil => simp [csel]
  | cons a l ih => by_cases h : ty a = .qubit <;> simp_all [csel]

/-- The names of the selected classical values are among the selected values. -/
theorem csel_fst_mem {α : Type} {ty : α → Ty} {f : α → ℕ} {l : List α} {x : ℕ × Ty}
    (h : x ∈ csel ty f l) : x.1 ∈ l.map f := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (mem_csel h)
  exact List.mem_map_of_mem ha

/-! ### The linear-use check under a renaming -/

/-- **The relation of two states of the linear-use check** along the renaming `σ`: the live
    values of `l₁` are the images of the live values of `l`, a name defined in `l` goes to a
    name defined in `l₁`, a name new in `l` is new in `l₁` and not renamed, and the classical
    scope of `l₁` is the image of the scope of `l`, whose names are defined. -/
structure LinRel (σ : ℕ → ℕ) (l l₁ : LinSt) : Prop where
  /-- The live values correspond. -/
  live : ∀ x, x ∈ l₁.live ↔ ∃ y ∈ l.live, σ y = x
  /-- A defined name goes to a defined name. -/
  defd : ∀ y ∈ l.defd, σ y ∈ l₁.defd
  /-- A new name stays new and is not renamed. -/
  new : ∀ d, d ∉ l.defd → d ∉ l₁.defd ∧ σ d = d
  /-- The renaming is injective on the live values. -/
  inj : ∀ a ∈ l.live, ∀ b ∈ l.live, σ a = σ b → a = b
  /-- The live values are defined. -/
  sub : ∀ y ∈ l.live, y ∈ l.defd
  /-- A defined name goes to a defined name of `l`. -/
  into : ∀ y ∈ l.defd, σ y ∈ l.defd
  /-- The classical scopes correspond. -/
  cls : l₁.cls = l.cls.map (Prod.map σ id)
  /-- The classical names in scope are defined. -/
  clsd : ∀ x ∈ l.cls, x.1 ∈ l.defd

/-- A classical name in scope goes to a classical name in scope of the related state. -/
theorem LinRel.cls_mem {σ : ℕ → ℕ} {l l₁ : LinSt} (r : LinRel σ l l₁) {x : ℕ × Ty}
    (hx : x ∈ l.cls) : (σ x.1, x.2) ∈ l₁.cls := by
  rw [r.cls]
  exact List.mem_map_of_mem hx

/-- The related states after the names `c` enter the classical scope. -/
theorem LinRel.scope {σ : ℕ → ℕ} {l l₁ : LinSt} (r : LinRel σ l l₁) (c : List (ℕ × Ty))
    (hc : ∀ x ∈ c, x.1 ∈ l.defd) :
    LinRel σ ⟨l.live, l.defd, c ++ l.cls⟩ ⟨l₁.live, l₁.defd, c.map (Prod.map σ id) ++ l₁.cls⟩ :=
  ⟨r.live, r.defd, r.new, r.inj, r.sub, r.into, by simp [r.cls], fun x hx => by
    rcases List.mem_append.mp hx with h | h
    exacts [hc x h, r.clsd x h]⟩

/-- A state is related to itself along the identity. -/
theorem LinRel.rfl_id {l : LinSt} (h : ∀ y ∈ l.live, y ∈ l.defd)
    (hc : ∀ x ∈ l.cls, x.1 ∈ l.defd) : LinRel id l l := by
  refine ⟨?_, ?_, ?_, ?_, h, ?_, by simp, hc⟩ <;> grind

/-- The related state after a use. -/
theorem LinRel.use {σ : ℕ → ℕ} {l l₁ l₂ : LinSt} {us : List ℕ} (r : LinRel σ l l₁)
    (h : l.use us = some l₂) : ∃ l₂', l₁.use (us.map σ) = some l₂' ∧ LinRel σ l₂ l₂' := by
  obtain rfl := LinSt.use_eq h
  have hc : us.Nodup ∧ ∀ u ∈ us, u ∈ l.live := by
    unfold LinSt.use at h
    split_ifs at h with hc
    simpa using hc
  have hn : (us.map σ).Nodup :=
    hc.1.map_on fun a ha b hb hab => r.inj a (hc.2 a ha) b (hc.2 b hb) hab
  have hm : ∀ x ∈ us, σ x ∈ l₁.live := fun x hx => (r.live _).mpr ⟨x, hc.2 x hx, rfl⟩
  refine ⟨⟨l₁.live.filter (· ∉ us.map σ), l₁.defd, l₁.cls⟩, by simpa [LinSt.use, hn] using hm, ?_⟩
  refine ⟨?_, r.defd, r.new, ?_, ?_, r.into, r.cls, r.clsd⟩
  · grind [LinRel.live, LinRel.inj]
  · grind [LinRel.inj]
  · grind [LinRel.sub]

/-- The related state after a definition. -/
theorem LinRel.define {σ : ℕ → ℕ} {l l₁ l₂ : LinSt} {ds qs : List ℕ} (r : LinRel σ l l₁)
    (h : l.define ds qs = some l₂) (hq : ∀ x ∈ qs, x ∈ ds) :
    ∃ l₂', l₁.define (ds.map σ) (qs.map σ) = some l₂' ∧ LinRel σ l₂ l₂' := by
  obtain ⟨rfl, hnd, hnew⟩ := LinSt.define_eq h
  have hσ : ∀ d ∈ ds, σ d = d := fun d hd => (r.new d (hnew d hd)).2
  have hds : ds.map σ = ds := by simpa using List.map_congr_left (g := id) hσ
  have hqs : qs.map σ = qs := by
    simpa using List.map_congr_left (g := id) fun q hq' => hσ q (hq q hq')
  have hn1 : ∀ d ∈ ds, d ∉ l₁.defd := fun d hd => (r.new d (hnew d hd)).1
  refine ⟨⟨qs ++ l₁.live, ds ++ l₁.defd, l₁.cls⟩,
    by simpa [hds, hqs, LinSt.define, hnd] using hn1, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, r.cls, ?_⟩
  · intro x
    simp only [List.mem_append]
    constructor
    · rintro (hx | hx)
      · exact ⟨x, Or.inl hx, hσ x (hq x hx)⟩
      · obtain ⟨y, hy, rfl⟩ := (r.live x).mp hx
        exact ⟨y, Or.inr hy, rfl⟩
    · rintro ⟨y, hy | hy, rfl⟩
      · exact Or.inl ((hσ y (hq y hy)).symm ▸ hy)
      · exact Or.inr ((r.live _).mpr ⟨y, hy, rfl⟩)
  · grind [LinRel.defd]
  · grind [LinRel.new]
  · grind [LinRel.inj, LinRel.into, LinRel.sub]
  · grind [LinRel.sub]
  · grind [LinRel.into]
  · exact fun x hx => List.mem_append_right _ (r.clsd x hx)

/-- The live values of one related pair with the defined names of a second and the classical
    scope of a third. -/
theorem LinRel.mix {σ : ℕ → ℕ} {a a₁ b b₁ c c₁ : LinSt} (ra : LinRel σ a a₁)
    (rb : LinRel σ b b₁) (rc : LinRel σ c c₁) (h : ∀ x ∈ a.live, x ∈ b.defd)
    (hc : ∀ x ∈ c.cls, x.1 ∈ b.defd) :
    LinRel σ ⟨a.live, b.defd, c.cls⟩ ⟨a₁.live, b₁.defd, c₁.cls⟩ :=
  ⟨ra.live, rb.defd, rb.new, ra.inj, h, rb.into, rc.cls, hc⟩

/-- An inclusion of live values carries over to related states. -/
theorem LinRel.live_incl {σ : ℕ → ℕ} {a a₁ b b₁ : LinSt} (ra : LinRel σ a a₁)
    (rb : LinRel σ b b₁) (h : ∀ y ∈ a.live, y ∈ b.live) : ∀ x ∈ a₁.live, x ∈ b₁.live := by
  grind [LinRel.live]

/-- The condition `yldOk` holds after a renaming that fixes the names outside `D`, maps `D`
    into itself, and fixes the head values, which lie outside `D`. -/
theorem yldOk_map {σ : ℕ → ℕ} {D : List ℕ} {cs : List Carry} (h : yldOk cs = true)
    (hp : ∀ c ∈ cs, c.param ∉ D) (hn : ∀ y, y ∉ D → σ y = y) (hi : ∀ y ∈ D, σ y ∈ D) :
    yldOk (cs.map fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) = true := by
  simp only [yldOk, List.all_eq_true, decide_eq_true_eq, List.mem_map, List.map_map,
    Function.comp_def] at h ⊢
  rintro _ ⟨c, hc, rfl⟩
  grind

/-- **The linear-use check of a renamed program**: along a renaming that relates the states, the
    renamed program passes the check from the related state, and the end states are related. -/
theorem linGo_substV {O : Type} [OpSig O] {σ : ℕ → ℕ} (p : Prog O) :
    ∀ {l l₁ l' : LinSt}, LinRel σ l l₁ → linGo l p = some l' →
      ∃ l₁', linGo l₁ (substV σ p) = some l₁' ∧ LinRel σ l' l₁' := by
  induction p with
  | done =>
    intro l l₁ l' r h
    simp only [linGo, Option.some.injEq] at h
    exact h ▸ ⟨l₁, rfl, r⟩
  | op o ins outs k ih =>
    intro l l₁ l' r h
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨hg, b, ⟨a, hu, hd⟩, hk⟩ := h
    obtain ⟨a', hu', ra⟩ := r.use hu
    obtain ⟨b', hd', rb⟩ := ra.define hd fun x hx => (ofTy_sublist _ _ _).subset hx
    have hcd : ∀ x ∈ clsOf (OpSig.outs o) outs, x.1 ∈ b.defd := by
      intro x hx
      rw [LinSt.define_defd hd]
      exact List.mem_append_left _ (List.of_mem_zip (mem_clsOf hx)).1
    obtain ⟨c', hk', rc⟩ := ih (rb.scope _ hcd) hk
    refine ⟨c', ?_, rc⟩
    simp only [substV, linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, ofTy_map,
      clsOf_map, List.length_map]
    refine ⟨⟨hg.1, hg.2.1, hg.2.2.1, ?_⟩, b', ⟨a', hu', hd'⟩, hk'⟩
    have hok := hg.2.2.2
    simp only [clsOk, clsOf_map, List.all_map, List.all_eq_true, decide_eq_true_eq,
      Function.comp_apply] at hok ⊢
    exact fun x hx => r.cls_mem (hok x hx)
  | ifBit b t e js k iht ihe ihk =>
    intro l l₁ l' r h
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨hb, t₂, ⟨t₁, ht, htu⟩, e₂, ⟨e₁, he, heu⟩, hlive, l₂, hd, hk⟩ := h
    obtain ⟨t₁', ht', rt₁⟩ := iht r ht
    obtain ⟨t₂', htu', rt₂⟩ := rt₁.use htu
    have hsub : ∀ x ∈ l.live, x ∈ t₂.defd := by
      rw [LinSt.use_defd htu]
      exact fun x hx => linGo_defd_mono ht x (r.sub x hx)
    have hcl : ∀ x ∈ l.cls, x.1 ∈ t₂.defd := by
      rw [LinSt.use_defd htu]
      exact fun x hx => linGo_defd_mono ht _ (r.clsd x hx)
    obtain ⟨e₁', he', re₁⟩ := ihe (r.mix rt₂ r hsub hcl) he
    obtain ⟨e₂', heu', re₂⟩ := re₁.use heu
    have hsub2 : ∀ x ∈ t₂.live, x ∈ e₂.defd := by
      rw [LinSt.use_defd heu]
      exact fun x hx => linGo_defd_mono he x (rt₂.sub x hx)
    have hcl2 : ∀ x ∈ l.cls, x.1 ∈ e₂.defd := by
      rw [LinSt.use_defd heu]
      exact fun x hx => linGo_defd_mono he _ (hcl x hx)
    obtain ⟨l₂', hd', rl₂⟩ :=
      (rt₂.mix re₂ r hsub2 hcl2).define hd fun x hx => (qsel_sublist _ _ _).subset hx
    have hco : ∀ x ∈ csel (·.ty) (·.out) js, x.1 ∈ l₂.defd := by
      intro x hx
      rw [LinSt.define_defd hd]
      exact List.mem_append_left _ (csel_fst_mem hx)
    obtain ⟨c', hk', rc⟩ := ihk (rl₂.scope _ hco) hk
    refine ⟨c', ?_, rc⟩
    have q1 := qsel_map (fun j : Join => j.ty) (fun j => j.thn)
      (fun j => ⟨j.ty, σ j.out, σ j.thn, σ j.els⟩) σ js (fun _ => rfl) (fun _ => rfl)
    have q2 := qsel_map (fun j : Join => j.ty) (fun j => j.els)
      (fun j => ⟨j.ty, σ j.out, σ j.thn, σ j.els⟩) σ js (fun _ => rfl) (fun _ => rfl)
    have q3 := qsel_map (fun j : Join => j.ty) (fun j => j.out)
      (fun j => ⟨j.ty, σ j.out, σ j.thn, σ j.els⟩) σ js (fun _ => rfl) (fun _ => rfl)
    have c1 := csel_map (fun j : Join => j.ty) (fun j => j.thn)
      (fun j => ⟨j.ty, σ j.out, σ j.thn, σ j.els⟩) σ js (fun _ => rfl) (fun _ => rfl)
    have c2 := csel_map (fun j : Join => j.ty) (fun j => j.els)
      (fun j => ⟨j.ty, σ j.out, σ j.thn, σ j.els⟩) σ js (fun _ => rfl) (fun _ => rfl)
    have c3 := csel_map (fun j : Join => j.ty) (fun j => j.out)
      (fun j => ⟨j.ty, σ j.out, σ j.thn, σ j.els⟩) σ js (fun _ => rfl) (fun _ => rfl)
    simp only [List.map_map, Function.comp_def] at hd'
    simp only [substV, linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, q1, q2, q3,
      c1, c2, c3, List.map_map, Function.comp_def]
    refine ⟨r.cls_mem hb, t₂', ⟨t₁', ht', htu'⟩, e₂', ⟨e₁', he', heu'⟩, ?_, l₂', hd', hk'⟩
    simp only [List.all_eq_true, decide_eq_true_eq, List.mem_map] at hlive ⊢
    refine ⟨rt₂.live_incl re₂ hlive.1, re₂.live_incl rt₂ hlive.2.1, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact rt₂.cls_mem (hlive.2.2.1 y hy)
    · rintro _ ⟨y, hy, rfl⟩
      exact re₂.cls_mem (hlive.2.2.2 y hy)
  | whileBit g b body cs k ihg ihb ihk =>
    intro l l₁ l' r h
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨hci, hy⟩, a₁, hu, lg, ⟨a₂, hd, hg⟩, lx, hx, b₂, ⟨b₁, hbd, hbu⟩, hlive, l₃, hd',
      hk⟩ := h
    obtain ⟨a₁', hu', ra₁⟩ := r.use hu
    obtain ⟨a₂', hd₁', ra₂⟩ :=
      ra₁.define hd fun x hx => (qsel_sublist _ _ _).subset hx
    have hcp : ∀ x ∈ csel (·.ty) (·.param) cs, x.1 ∈ a₂.defd := by
      intro x hx
      rw [LinSt.define_defd hd]
      exact List.mem_append_left _ (csel_fst_mem hx)
    obtain ⟨lg', hg', rlg⟩ := ihg (ra₂.scope _ hcp) hg
    obtain ⟨lx', hx', rlx⟩ := rlg.use hx
    obtain ⟨b₁', hbd', rb₁⟩ := ihb rlg hbd
    obtain ⟨b₂', hbu', rb₂⟩ := rb₁.use hbu
    have hsub : ∀ x ∈ a₁.live, x ∈ b₂.defd := by
      rw [LinSt.use_defd hbu]
      intro x hx
      refine linGo_defd_mono hbd x (linGo_defd_mono hg x ?_)
      change x ∈ a₂.defd
      rw [LinSt.define_defd hd]
      exact List.mem_append_right _ (ra₁.sub x hx)
    have hcl : ∀ x ∈ a₁.cls, x.1 ∈ b₂.defd := by
      rw [LinSt.use_defd hbu]
      intro x hx
      refine linGo_defd_mono hbd _ (linGo_defd_mono hg _ ?_)
      change x.1 ∈ a₂.defd
      rw [LinSt.define_defd hd]
      exact List.mem_append_right _ (ra₁.clsd x hx)
    obtain ⟨l₃', hd₃', rl₃⟩ :=
      (ra₁.mix rb₂ ra₁ hsub hcl).define hd' fun x hx => (qsel_sublist _ _ _).subset hx
    have hco : ∀ x ∈ csel (·.ty) (·.out) cs, x.1 ∈ l₃.defd := by
      intro x hx
      rw [LinSt.define_defd hd']
      exact List.mem_append_left _ (csel_fst_mem hx)
    obtain ⟨c', hk', rc⟩ := ihk (rl₃.scope _ hco) hk
    refine ⟨c', ?_, rc⟩
    have hpar : ∀ c ∈ cs, c.param ∉ l.defd := by
      obtain ⟨-, -, hnew⟩ := LinSt.define_eq hd
      rw [LinSt.use_defd hu] at hnew
      exact fun c hc => hnew _ (List.mem_map_of_mem hc)
    have q1 := qsel_map (fun c : Carry => c.ty) (fun c => c.init)
      (fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) σ cs
      (fun _ => rfl) (fun _ => rfl)
    have q2 := qsel_map (fun c : Carry => c.ty) (fun c => c.param)
      (fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) σ cs
      (fun _ => rfl) (fun _ => rfl)
    have q3 := qsel_map (fun c : Carry => c.ty) (fun c => c.yld)
      (fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) σ cs
      (fun _ => rfl) (fun _ => rfl)
    have q4 := qsel_map (fun c : Carry => c.ty) (fun c => c.out)
      (fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) σ cs
      (fun _ => rfl) (fun _ => rfl)
    have q5 := qsel_map (fun c : Carry => c.ty) (fun c => c.exit)
      (fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) σ cs
      (fun _ => rfl) (fun _ => rfl)
    have c1 := csel_map (fun c : Carry => c.ty) (fun c => c.init)
      (fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) σ cs
      (fun _ => rfl) (fun _ => rfl)
    have c2 := csel_map (fun c : Carry => c.ty) (fun c => c.param)
      (fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) σ cs
      (fun _ => rfl) (fun _ => rfl)
    have c3 := csel_map (fun c : Carry => c.ty) (fun c => c.yld)
      (fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) σ cs
      (fun _ => rfl) (fun _ => rfl)
    have c4 := csel_map (fun c : Carry => c.ty) (fun c => c.out)
      (fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) σ cs
      (fun _ => rfl) (fun _ => rfl)
    have c5 := csel_map (fun c : Carry => c.ty) (fun c => c.exit)
      (fun c => ⟨c.ty, σ c.out, σ c.param, σ c.init, σ c.yld, σ c.exit⟩) σ cs
      (fun _ => rfl) (fun _ => rfl)
    simp only [List.map_map, Function.comp_def] at hd₁' hd₃'
    simp only [substV, linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, q1, q2, q3,
      q4, q5, c1, c2, c3, c4, c5, List.map_map, Function.comp_def]
    refine ⟨⟨?_, yldOk_map hy hpar (fun y hy => (r.new y hy).2) r.into⟩, a₁', hu', lg',
      ⟨a₂', hd₁', hg'⟩, lx', hx', b₂', ⟨b₁', hbd', hbu'⟩, ?_, l₃', hd₃', hk'⟩
    · simp only [List.all_eq_true, decide_eq_true_eq, List.mem_map] at hci ⊢
      rintro _ ⟨y, hy, rfl⟩
      exact r.cls_mem (hci y hy)
    · simp only [List.all_eq_true, decide_eq_true_eq, List.mem_map] at hlive ⊢
      obtain ⟨hgb, hex, hx1, hx2, hb1, hb2, hyc⟩ := hlive
      refine ⟨rlg.cls_mem hgb, ?_, rlx.live_incl ra₁ hx1, ra₁.live_incl rlx hx2,
        rb₂.live_incl ra₁ hb1, ra₁.live_incl rb₂ hb2, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact rlg.cls_mem (hex y hy)
      · rintro _ ⟨y, hy, rfl⟩
        exact rb₂.cls_mem (hyc y hy)

/-- The check of an operation followed by a program. -/
theorem linGo_op_cont {O : Type} [OpSig O] (st : LinSt) (o : O) (ins outs : List ℕ)
    (k : Prog O) :
    linGo st (.op o ins outs k) = (linGo st (.op o ins outs .done)).bind (linGo · k) := by
  simp only [linGo]
  split <;> simp [Option.bind_assoc]

/-- The check of a conditional followed by a program. -/
theorem linGo_ifBit_cont {O : Type} [OpSig O] (st : LinSt) (b : ℕ) (t e : Prog O)
    (js : List Join) (k : Prog O) :
    linGo st (.ifBit b t e js k) = (linGo st (.ifBit b t e js .done)).bind (linGo · k) := by
  have hb : ∀ (c : Prop) [Decidable c] (x : Option LinSt),
      (if c then x else none).bind (linGo · k) = if c then x.bind (linGo · k) else none := by
    intro c _ x; split <;> rfl
  simp only [linGo]
  split <;> simp [Option.bind_assoc, hb]

/-- The check of a loop followed by a program. -/
theorem linGo_whileBit_cont {O : Type} [OpSig O] (st : LinSt) (g : Prog O) (b : ℕ)
    (body : Prog O) (cs : List Carry) (k : Prog O) :
    linGo st (.whileBit g b body cs k) =
      (linGo st (.whileBit g b body cs .done)).bind (linGo · k) := by
  have hb : ∀ (c : Prop) [Decidable c] (x : Option LinSt),
      (if c then x else none).bind (linGo · k) = if c then x.bind (linGo · k) else none := by
    intro c _ x; split <;> rfl
  simp only [linGo]
  split <;> simp [Option.bind_assoc, hb]

/-- The renaming by the identity. -/
theorem substV_id {O : Type} (p : Prog O) : substV id p = p := by
  induction p with
  | done => rfl
  | op o ins outs k ih => simp [substV, ih]
  | ifBit b t e js k iht ihe ihk => simp [substV, iht, ihe, ihk]
  | whileBit g b body cs k ihg ihb ihk => simp [substV, ihg, ihb, ihk]

/-! ### Cancellation keeps linearity -/

/-- The related state after the user of the cancelled values: the results `outs` of the user and
    the values `vs` it consumes go to `back`. -/
theorem LinRel.user {s t a b : LinSt} {vs back outs : List ℕ} (r : LinRel (ren vs back) s t)
    (hvs : vs.Nodup) (hbk : back.Nodup) (hl : vs.length = back.length)
    (hback : ∀ x ∈ back, x ∈ s.defd ∧ x ∉ s.live ∧ x ∉ vs) (hvd : ∀ x ∈ vs, x ∈ s.defd)
    (hu : s.use vs = some a) (hd : a.define outs outs = some b) (ho : outs.length = vs.length) :
    LinRel (ren (outs ++ vs) (back ++ back)) b t := by
  obtain rfl := LinSt.use_eq hu
  obtain ⟨rfl, hond, hnew⟩ := LinSt.define_eq hd
  have hvl : ∀ y ∈ vs, y ∈ s.live := by
    unfold LinSt.use at hu
    split_ifs at hu with hc
    simpa using hc.2
  have hτ := ren_append (b := vs) (d := back) (ho.trans hl)
  have hσ : ∀ y, y ∉ vs → ren vs back y = y := fun y hy => ren_of_not_mem hy
  have hob : ∀ y ∈ outs, ren outs back y ∈ back := fun y hy => ren_mem hond (ho.trans hl) hy
  have hbo : ∀ z ∈ back, ∃ w ∈ outs, ren outs back w = z :=
    fun z hz => ren_surj hond (ho.trans hl) hz
  have hbv : ∀ z ∈ back, ∃ w ∈ vs, ren vs back w = z := fun z hz => ren_surj hvs hl hz
  have hvb : ∀ y ∈ vs, ren vs back y ∈ back := fun y hy => ren_mem hvs hl hy
  have hinj : ∀ a ∈ outs, ∀ c ∈ outs, ren outs back a = ren outs back c → a = c :=
    fun a ha c hc h => ren_inj hond hbk (ho.trans hl) ha hc h
  have hnew' : ∀ y ∈ outs, y ∉ s.defd := by simpa using hnew
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [r.live x]
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyv : y ∈ vs
      · obtain ⟨w, hw, hw'⟩ := hbo _ (hvb y hyv)
        exact ⟨w, Or.inl hw, by grind⟩
      · exact ⟨y, Or.inr ⟨hy, hyv⟩, by grind [LinRel.sub]⟩
    · rintro ⟨y, hy | ⟨hy, hyv⟩, rfl⟩
      · obtain ⟨w, hw, hw'⟩ := hbv _ (hob y hy)
        exact ⟨w, hvl w hw, by grind⟩
      · exact ⟨y, hy, by grind [LinRel.sub]⟩
  · grind [LinRel.defd]
  · grind [LinRel.new]
  · grind [LinRel.inj, LinRel.sub]
  · grind [LinRel.sub]
  · grind [LinRel.into]
  · rw [r.cls]
    refine List.map_congr_left fun x hx => ?_
    have hx1 : x.1 ∉ outs := fun h => hnew' x.1 h (r.clsd x hx)
    simp [Prod.map, hτ, hx1]
  · exact fun x hx => List.mem_append_right _ (r.clsd x hx)

/-- The related state after the first of the two cancelled operations, along the renaming of its
    results `outs` to its operands `ins`. -/
theorem LinRel.start {l a b : LinSt} {ins outs : List ℕ}
    (hs : ∀ y ∈ l.live, y ∈ l.defd) (hcl : ∀ x ∈ l.cls, x.1 ∈ l.defd)
    (hu : l.use ins = some a) (hd : a.define outs outs = some b)
    (hl : outs.length = ins.length) :
    LinRel (ren outs ins) b l ∧ outs.Nodup ∧ ins.Nodup ∧
      (∀ x ∈ ins, x ∈ b.defd ∧ x ∉ b.live ∧ x ∉ outs) ∧ (∀ x ∈ outs, x ∈ b.defd) := by
  obtain rfl := LinSt.use_eq hu
  obtain ⟨rfl, hond, hnew⟩ := LinSt.define_eq hd
  have hc : ins.Nodup ∧ ∀ y ∈ ins, y ∈ l.live := by
    unfold LinSt.use at hu
    split_ifs at hu with hc
    simpa using hc
  have hσ : ∀ y, y ∉ outs → ren outs ins y = y := fun y hy => ren_of_not_mem hy
  have hoi : ∀ y ∈ outs, ren outs ins y ∈ ins := fun y hy => ren_mem hond hl hy
  have hio : ∀ z ∈ ins, ∃ w ∈ outs, ren outs ins w = z := fun z hz => ren_surj hond hl hz
  have hinj : ∀ a ∈ outs, ∀ c ∈ outs, ren outs ins a = ren outs ins c → a = c :=
    fun a ha c hc' h => ren_inj hond hc.1 hl ha hc' h
  have hnew' : ∀ y ∈ outs, y ∉ l.defd := by simpa using hnew
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hond, hc.1, ?_, ?_⟩
  · intro x
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hx
      by_cases hxi : x ∈ ins
      · obtain ⟨w, hw, hw'⟩ := hio x hxi
        exact ⟨w, Or.inl hw, hw'⟩
      · exact ⟨x, Or.inr ⟨hx, hxi⟩, by grind⟩
    · rintro ⟨y, hy | ⟨hy, hyi⟩, rfl⟩
      · exact hc.2 _ (hoi y hy)
      · grind
  · grind
  · grind
  · grind
  · grind
  · grind
  · have hfix : ∀ x ∈ l.cls, Prod.map (ren outs ins) id x = x := fun x hx => by
      simp [Prod.map, hσ x.1 fun h => hnew' x.1 h (hcl x hx)]
    exact (by rw [List.map_congr_left hfix]; simp :
      l.cls.map (Prod.map (ren outs ins) id) = l.cls).symm
  · exact fun x hx => List.mem_append_right _ (hcl x hx)
  · grind
  · grind

/-- **The check after dropping the user**: from states related along the renaming of `vs` to
    `back`, the program without the user passes the check where the program passes it. -/
theorem linGo_dropUser {O : Type} [OpSig O] [DecidableEq O] {o : O} {a : ℕ}
    (hi : OpSig.ins o = List.replicate a .qubit) (ho : OpSig.outs o = List.replicate a .qubit)
    {vs back : List ℕ} (hvs : vs.Nodup) (hbk : back.Nodup) (hl : vs.length = back.length)
    (q : Prog O) : ∀ {s t m : LinSt} {k' : Prog O}, dropUser o vs back q = some k' →
      linGo s q = some m → LinRel (ren vs back) s t →
      (∀ x ∈ back, x ∈ s.defd ∧ x ∉ s.live ∧ x ∉ vs) → (∀ x ∈ vs, x ∈ s.defd) →
      (linGo t k').isSome := by
  induction q with
  | done => intro s t m k' hd; simp [dropUser] at hd
  | op o' ins outs k ih =>
    intro s t m k' hd h r hb hv
    simp only [dropUser] at hd
    split_ifs at hd with hhit hall
    · obtain ⟨rfl, hiv⟩ := hhit
      cases hd
      rw [hiv] at h
      simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
      obtain ⟨hg, b, ⟨a', hu, hdf⟩, hk⟩ := h
      have hla : vs.length = a := by simpa [hi] using hg.2.1
      have hlo : outs.length = a := by simpa [ho] using hg.2.2.1
      rw [hi, ← hla, ofTy_replicate_self] at hu
      rw [ho, ← hlo, ofTy_replicate_self] at hdf
      rw [ho, clsOf_replicate_qubit, List.nil_append] at hk
      obtain ⟨_, h', _⟩ :=
        linGo_substV k (LinRel.user r hvs hbk hl hb hv hu hdf (hlo.trans hla.symm)) hk
      simp [h']
    · obtain ⟨k'', hk'', rfl⟩ := Option.map_eq_some_iff.mp hd
      rw [linGo_op_cont] at h
      obtain ⟨b, hb1, hk⟩ := Option.bind_eq_some_iff.mp h
      have hb1' := hb1
      simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at hb1'
      obtain ⟨-, b', ⟨a', hu, hdf⟩, hdone⟩ := hb1'
      simp only [Option.some.injEq] at hdone
      subst hdone
      obtain rfl := LinSt.use_eq hu
      obtain ⟨rfl, -, hnew⟩ := LinSt.define_eq hdf
      obtain ⟨b'', hb', rb⟩ := linGo_substV (.op o' ins outs .done) r hb1
      have hins : ins.map (ren vs back) = ins := by
        simpa using List.map_congr_left (g := id) fun x hx =>
          ren_of_not_mem (by simpa using (List.all_eq_true.mp hall) x hx)
      have houts : outs.map (ren vs back) = outs := by
        simpa using List.map_congr_left (g := id) fun x hx => (r.new x (hnew x hx)).2
      simp only [substV, hins, houts] at hb'
      have hb2 : ∀ x ∈ back, x ∈ (outs ++ s.defd) ∧
          x ∉ (ofTy .qubit (OpSig.outs o') outs ++
            s.live.filter (· ∉ ofTy .qubit (OpSig.ins o') ins)) ∧ x ∉ vs := by
        intro x hx
        obtain ⟨h1, h2, h3⟩ := hb x hx
        refine ⟨List.mem_append_right _ h1, ?_, h3⟩
        simp only [List.mem_append, List.mem_filter, not_or, not_and]
        refine ⟨fun hq => ?_, fun hl => absurd hl h2⟩
        have hnew' : ∀ d ∈ outs, d ∉ s.defd := by simpa using hnew
        exact hnew' x ((ofTy_sublist _ _ _).subset hq) h1
      have hv2 : ∀ x ∈ vs, x ∈ outs ++ s.defd := by grind
      have := ih hk'' hk rb hb2 hv2
      rw [linGo_op_cont, hb']
      simpa using this
  | ifBit => intro s t m k' hd; simp [dropUser] at hd
  | whileBit => intro s t m k' hd; simp [dropUser] at hd

/-- **Cancellation keeps the check**, from states related along the identity. -/
theorem linGo_cancel (p : VProg) :
    ∀ {l l₁ l' : LinSt}, LinRel id l l₁ → linGo l p = some l' →
      (linGo l₁ (cancel selfInvOp p)).isSome := by
  induction p with
  | done => intro l l₁ l' r h; simp [cancel, linGo]
  | op o ins outs k ih =>
    intro l l₁ l' r h
    rw [linGo_op_cont] at h
    obtain ⟨b, hb, hk⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b₁, hb₁, rb⟩ := linGo_substV (.op o ins outs .done) r hb
    rw [substV_id] at hb₁
    have ihk := ih rb hk
    have hnc : (linGo l₁ (.op o ins outs (cancel selfInvOp k))).isSome := by
      rw [linGo_op_cont, hb₁]
      simpa using ihk
    by_cases hinv : selfInvOp o = true
    · cases hdr : dropUser o outs ins (cancel selfInvOp k) with
      | none => simpa [cancel, hinv, hdr] using hnc
      | some k' =>
        simp only [cancel, hinv, hdr, ↓reduceIte]
        obtain ⟨a, g, rfl⟩ : ∃ a g, o = .inl (.gate a g) := by
          rcases o with ((_ | _ | ⟨a, g⟩ | _ | _ | _) | _) <;> simp_all [selfInvOp]
        have hi : OpSig.ins (Sum.inl (QOp.gate a g) : VOp) = List.replicate a .qubit := rfl
        have ho : OpSig.outs (Sum.inl (QOp.gate a g) : VOp) = List.replicate a .qubit := rfl
        simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at hb₁
        obtain ⟨hg, b₂, ⟨a₁, hu1, hd1⟩, hdone⟩ := hb₁
        simp only [Option.some.injEq] at hdone
        subst hdone
        have hla : ins.length = a := by simpa [hi] using hg.2.1
        have hlo : outs.length = a := by simpa [ho] using hg.2.2.1
        rw [hi, ← hla, ofTy_replicate_self] at hu1
        rw [ho, ← hlo, ofTy_replicate_self] at hd1
        have hs : ∀ y ∈ l₁.live, y ∈ l₁.defd := by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := (r.live y).mp hy
          exact r.defd z (r.sub z hz)
        have hc : ∀ x ∈ l₁.cls, x.1 ∈ l₁.defd := by
          intro x hx
          rw [r.cls] at hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact r.defd y.1 (r.clsd y hy)
        obtain ⟨rs, hond, hind, hins, houts⟩ :=
          LinRel.start hs hc hu1 hd1 (hlo.trans hla.symm)
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp ihk
        rw [ho, clsOf_replicate_qubit, List.nil_append] at hm
        exact linGo_dropUser hi ho hond hind (hlo.trans hla.symm) _ hdr hm rs hins houts
    · simpa [cancel, hinv] using hnc
  | ifBit c t e js k iht ihe ihk =>
    intro l l₁ l' r h
    rw [linGo_ifBit_cont] at h
    obtain ⟨b, hb, hk⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b₁, hb₁, rb⟩ := linGo_substV (.ifBit c t e js .done) r hb
    rw [substV_id] at hb₁
    simp only [cancel]
    rw [linGo_ifBit_cont, hb₁]
    simpa using ihk rb hk
  | whileBit g c body cs k _ _ ihk =>
    intro l l₁ l' r h
    rw [linGo_whileBit_cont] at h
    obtain ⟨b, hb, hk⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b₁, hb₁, rb⟩ := linGo_substV (.whileBit g c body cs .done) r hb
    rw [substV_id] at hb₁
    simp only [cancel]
    rw [linGo_whileBit_cont, hb₁]
    simpa using ihk rb hk

/-- Cancellation keeps linearity. -/
theorem linear_cancel {p : VProg} (h : Linear p) : Linear (cancel selfInvOp p) := by
  obtain ⟨l', hl⟩ := Option.isSome_iff_exists.mp h
  exact linGo_cancel p (LinRel.rfl_id (by simp) (by simp)) hl


end CatCrypt.Quantum.Dialect
