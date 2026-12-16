/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Dialect.Passes.CancelC

/-!
# Linearity of commutation-aware cancellation

Commutation-aware cancellation keeps the linear-use check, for an alphabet whose self-inverse
operations have as many qubit operands as qubit results and no other operand or result. A
cancelled pair is related to the program without it along a renaming of the results of the
user to the operands of the first operation; along the walk across passing operations the
renaming stays the one of the first operation, and the defined names of the program without the
pair are padded by those of the program with it. In a region the end states are related along a
renaming that fixes the escaping values, the names defined before the region and the classical
names in scope, so the check after the region passes unchanged.

## Main definitions

* `Same`: two states with the same live values and classical scope, the second with fewer
  defined names.
* `Sim`: two states related along a renaming of the live values and the classical scope, the
  second with fewer defined names.
* `WF`: a state whose live and classical names are defined, without repetition.
* `DInv`: the invariant of the walk from a cancelled operation to its user.

## Main results

* `linGo_mono`: the check passes from a state with fewer defined names.
* `linGo_live_old`: a value live at the end and defined at the start was live at the start.
* `DInv.start`: the invariant holds at the results of the first cancelled operation.
* `linGo_dropUserC`: the check after dropping the user across passing operations.
* `linGo_cancelCE`: cancellation in a region keeps the check, along a renaming that fixes the
  escaping values.
* `selfInv_replicate_vop`: a self-inverse value-level operation is a gate.
* `linear_cancelC_of`, `linear_cancelC`: cancellation keeps linearity.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.Optimization.CommuteCancel (Kind)

namespace CatCrypt.Quantum.Dialect

/-! ### States with fewer defined names -/

/-- Two states with the same live values and classical scope, the second with at most the
    defined names of the first. -/
structure Same (l l₁ : LinSt) : Prop where
  /-- The live values agree. -/
  live : ∀ x, x ∈ l₁.live ↔ x ∈ l.live
  /-- The classical scopes agree. -/
  cls : l₁.cls = l.cls
  /-- A name defined in the second state is defined in the first. -/
  defd : ∀ x ∈ l₁.defd, x ∈ l.defd

/-- The related state after a use. -/
theorem Same.use {l l₁ l₂ : LinSt} {us : List ℕ} (r : Same l l₁) (h : l.use us = some l₂) :
    ∃ l₂', l₁.use us = some l₂' ∧ Same l₂ l₂' := by
  obtain rfl := LinSt.use_eq h
  have hc : us.Nodup ∧ ∀ u ∈ us, u ∈ l.live := by
    unfold LinSt.use at h
    split_ifs at h with hc
    simpa using hc
  have hm : ∀ x ∈ us, x ∈ l₁.live := fun x hx => (r.live x).mpr (hc.2 x hx)
  refine ⟨⟨l₁.live.filter (· ∉ us), l₁.defd, l₁.cls⟩, by simpa [LinSt.use, hc.1] using hm, ?_⟩
  exact ⟨fun x => by grind [Same.live], r.cls, r.defd⟩

/-- The related state after a definition. -/
theorem Same.define {l l₁ l₂ : LinSt} {ds qs : List ℕ} (r : Same l l₁)
    (h : l.define ds qs = some l₂) : ∃ l₂', l₁.define ds qs = some l₂' ∧ Same l₂ l₂' := by
  obtain ⟨rfl, hnd, hnew⟩ := LinSt.define_eq h
  refine ⟨⟨qs ++ l₁.live, ds ++ l₁.defd, l₁.cls⟩, ?_, ?_⟩
  · have : ∀ d ∈ ds, d ∉ l₁.defd := fun d hd hd' => hnew d hd (r.defd d hd')
    simpa [LinSt.define, hnd] using this
  · exact ⟨fun x => by grind [Same.live], r.cls, fun x hx => by grind [Same.defd]⟩

/-- The related states after the names `c` enter the classical scope. -/
theorem Same.scope {l l₁ : LinSt} (r : Same l l₁) (c : List (ℕ × Ty)) :
    Same ⟨l.live, l.defd, c ++ l.cls⟩ ⟨l₁.live, l₁.defd, c ++ l₁.cls⟩ :=
  ⟨r.live, by simp [r.cls], r.defd⟩

/-- **The check from a state with fewer defined names** passes where it passes from the
    state with more, and the end states are related. -/
theorem linGo_mono {O : Type} [OpSig O] (p : Prog O) :
    ∀ {l l₁ l' : LinSt}, Same l l₁ → linGo l p = some l' →
      ∃ l₁', linGo l₁ p = some l₁' ∧ Same l' l₁' := by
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
    obtain ⟨b', hd', rb⟩ := ra.define hd
    obtain ⟨c', hk', rc⟩ := ih (rb.scope _) hk
    refine ⟨c', ?_, rc⟩
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff]
    refine ⟨⟨hg.1, hg.2.1, hg.2.2.1, ?_⟩, b', ⟨a', hu', hd'⟩, hk'⟩
    simpa [clsOk, r.cls] using hg.2.2.2
  | ifBit b t e js k iht ihe ihk =>
    intro l l₁ l' r h
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨hb, t₂, ⟨t₁, ht, htu⟩, e₂, ⟨e₁, he, heu⟩, hlive, l₂, hd, hk⟩ := h
    obtain ⟨t₁', ht', rt₁⟩ := iht r ht
    obtain ⟨t₂', htu', rt₂⟩ := rt₁.use htu
    obtain ⟨e₁', he', re₁⟩ := ihe (show Same ⟨l.live, t₂.defd, l.cls⟩ ⟨l₁.live, t₂'.defd, l₁.cls⟩
      from ⟨r.live, r.cls, rt₂.defd⟩) he
    obtain ⟨e₂', heu', re₂⟩ := re₁.use heu
    obtain ⟨l₂', hd', rl₂⟩ := (show Same ⟨t₂.live, e₂.defd, l.cls⟩ ⟨t₂'.live, e₂'.defd, l₁.cls⟩
      from ⟨rt₂.live, r.cls, re₂.defd⟩).define hd
    obtain ⟨c', hk', rc⟩ := ihk (rl₂.scope _) hk
    refine ⟨c', ?_, rc⟩
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff]
    refine ⟨by rw [r.cls]; exact hb, t₂', ⟨t₁', ht', htu'⟩, e₂', ⟨e₁', he', heu'⟩, ?_, l₂', hd',
      hk'⟩
    simp only [List.all_eq_true, decide_eq_true_eq] at hlive ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hlive
    refine ⟨fun x hx => (re₂.live x).mpr (h1 x ((rt₂.live x).mp hx)),
      fun x hx => (rt₂.live x).mpr (h2 x ((re₂.live x).mp hx)), ?_, ?_⟩
    · intro x hx
      rw [rt₂.cls]
      exact h3 x hx
    · intro x hx
      rw [re₂.cls]
      exact h4 x hx
  | whileBit g b body cs k ihg ihb ihk =>
    intro l l₁ l' r h
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨hci, hy⟩, a₁, hu, lg, ⟨a₂, hd, hg⟩, lx, hx, b₂, ⟨b₁, hbd, hbu⟩, hlive, l₃, hd',
      hk⟩ := h
    obtain ⟨a₁', hu', ra₁⟩ := r.use hu
    obtain ⟨a₂', hd₁', ra₂⟩ := ra₁.define hd
    obtain ⟨lg', hg', rlg⟩ := ihg (ra₂.scope _) hg
    obtain ⟨lx', hx', rlx⟩ := rlg.use hx
    obtain ⟨b₁', hbd', rb₁⟩ := ihb rlg hbd
    obtain ⟨b₂', hbu', rb₂⟩ := rb₁.use hbu
    obtain ⟨l₃', hd₃', rl₃⟩ := (show Same ⟨a₁.live, b₂.defd, a₁.cls⟩ ⟨a₁'.live, b₂'.defd, a₁'.cls⟩
      from ⟨ra₁.live, ra₁.cls, rb₂.defd⟩).define hd'
    obtain ⟨c', hk', rc⟩ := ihk (rl₃.scope _) hk
    refine ⟨c', ?_, rc⟩
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff]
    refine ⟨⟨?_, hy⟩, a₁', hu', lg', ⟨a₂', hd₁', hg'⟩, lx', hx', b₂', ⟨b₁', hbd', hbu'⟩, ?_, l₃',
      hd₃', hk'⟩
    · simpa [r.cls] using hci
    · simp only [List.all_eq_true, decide_eq_true_eq] at hlive ⊢
      obtain ⟨hgb, hex, hx1, hx2, hb1, hb2, hyc⟩ := hlive
      refine ⟨by rw [rlg.cls]; exact hgb, fun x hx => by rw [rlg.cls]; exact hex x hx,
        fun x hx => (ra₁.live x).mpr (hx1 x ((rlx.live x).mp hx)),
        fun x hx => (rlx.live x).mpr (hx2 x ((ra₁.live x).mp hx)),
        fun x hx => (ra₁.live x).mpr (hb1 x ((rb₂.live x).mp hx)),
        fun x hx => (rb₂.live x).mpr (hb2 x ((ra₁.live x).mp hx)),
        fun x hx => by rw [rb₂.cls]; exact hyc x hx⟩

/-- A value live at the end of the check and defined at its start was live at its start. -/
theorem linGo_live_old {O : Type} [OpSig O] (p : Prog O) :
    ∀ {l l' : LinSt}, linGo l p = some l' → ∀ x ∈ l'.live, x ∈ l.defd → x ∈ l.live := by
  induction p with
  | done => intro l l' h; simp only [linGo, Option.some.injEq] at h; subst h; grind
  | op o ins outs k ih =>
    intro l l' h x hx hd
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨hg, b, ⟨a, hu, hdf⟩, hk⟩ := h
    have hxb : x ∈ b.defd := by
      rw [LinSt.define_defd hdf, LinSt.use_defd hu]
      exact List.mem_append_right _ hd
    have := ih hk x hx hxb
    obtain rfl := LinSt.use_eq hu
    obtain ⟨rfl, -, hnew⟩ := LinSt.define_eq hdf
    simp only [List.mem_append, List.mem_filter] at this
    rcases this with hq | ⟨hl, -⟩
    · exact absurd hd (hnew x ((ofTy_sublist _ _ _).subset hq))
    · exact hl
  | ifBit b t e js k iht ihe ihk =>
    intro l l' h x hx hd
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨hb, t₂, ⟨t₁, ht, htu⟩, e₂, ⟨e₁, he, heu⟩, -, l₂, hdf, hk⟩ := h
    have h2 : x ∈ t₂.defd := by
      rw [LinSt.use_defd htu]
      exact linGo_defd_mono ht x hd
    have h4 : x ∈ e₂.defd := by
      rw [LinSt.use_defd heu]
      exact linGo_defd_mono he x h2
    have hxs : x ∈ l₂.defd := by
      rw [LinSt.define_defd hdf]
      exact List.mem_append_right _ h4
    have := ihk hk x hx hxs
    obtain ⟨rfl, -, hnew⟩ := LinSt.define_eq hdf
    simp only [List.mem_append] at this
    rcases this with hq | hl
    · exact absurd h4 (hnew x ((qsel_sublist _ _ _).subset hq))
    · obtain rfl := LinSt.use_eq htu
      exact iht ht x (List.mem_filter.mp hl).1 hd
  | whileBit g b body cs k ihg ihb ihk =>
    intro l l' h x hx hd
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨-, a₁, hu, lg, ⟨a₂, hdf, hg⟩, lx, hx', b₂, ⟨b₁, hbd, hbu⟩, -, l₃, hd', hk⟩ := h
    have h2 : x ∈ a₂.defd := by
      rw [LinSt.define_defd hdf, LinSt.use_defd hu]
      exact List.mem_append_right _ hd
    have h3 : x ∈ b₂.defd := by
      rw [LinSt.use_defd hbu]
      exact linGo_defd_mono hbd x (linGo_defd_mono hg x h2)
    have hxs : x ∈ l₃.defd := by
      rw [LinSt.define_defd hd']
      exact List.mem_append_right _ h3
    have := ihk hk x hx hxs
    obtain ⟨rfl, -, hnew⟩ := LinSt.define_eq hd'
    simp only [List.mem_append] at this
    rcases this with hq | hl
    · exact absurd h3 (hnew x ((qsel_sublist _ _ _).subset hq))
    · obtain rfl := LinSt.use_eq hu
      exact (List.mem_filter.mp hl).1

/-! ### States related along a renaming -/

/-- Two states related along the renaming `σ`: the live values of the second are the images of
    those of the first, on which `σ` is injective, the classical scope of the second is the
    image of that of the first, and the second has at most the defined names of the first. -/
structure Sim (σ : ℕ → ℕ) (l l₁ : LinSt) : Prop where
  /-- The live values correspond. -/
  live : ∀ x, x ∈ l₁.live ↔ ∃ y ∈ l.live, σ y = x
  /-- The renaming is injective on the live values. -/
  inj : ∀ a ∈ l.live, ∀ b ∈ l.live, σ a = σ b → a = b
  /-- The classical scopes correspond. -/
  cls : l₁.cls = l.cls.map (Prod.map σ id)
  /-- A name defined in the second state is defined in the first. -/
  defd : ∀ x ∈ l₁.defd, x ∈ l.defd

/-- States related by `LinRel` are related by `Sim`. -/
theorem LinRel.toSim {σ : ℕ → ℕ} {l l₁ : LinSt} (r : LinRel σ l l₁) : Sim σ l l₁ :=
  ⟨r.live, r.inj, r.cls, fun x hx => by_contra fun h => (r.new x h).1 hx⟩

/-- A related state followed by a state with fewer defined names. -/
theorem Sim.same {σ : ℕ → ℕ} {a b c : LinSt} (r : Sim σ a b) (s : Same b c) : Sim σ a c :=
  ⟨fun x => (s.live x).trans (r.live x), r.inj, s.cls.trans r.cls,
    fun x hx => r.defd x (s.defd x hx)⟩

/-- Related states compose along the composite renaming. -/
theorem Sim.comp {σ τ : ℕ → ℕ} {a b c : LinSt} (r : Sim σ a b) (s : Sim τ b c) :
    Sim (τ ∘ σ) a c := by
  refine ⟨fun x => ?_, fun x hx y hy hxy => ?_, ?_, fun x hx => r.defd x (s.defd x hx)⟩
  · grind [Sim.live]
  · exact r.inj x hx y hy
      (s.inj _ ((r.live _).mpr ⟨x, hx, rfl⟩) _ ((r.live _).mpr ⟨y, hy, rfl⟩) hxy)
  · simp [s.cls, r.cls, List.map_map, Function.comp_def, Prod.map]

/-- A renaming that fixes the live and classical names relates states with the same values. -/
theorem Sim.toSame {σ : ℕ → ℕ} {a b : LinSt} (r : Sim σ a b) (hl : ∀ x ∈ a.live, σ x = x)
    (hc : ∀ x ∈ a.cls, σ x.1 = x.1) : Same a b := by
  refine ⟨fun x => ?_, ?_, r.defd⟩
  · grind [Sim.live]
  · have : a.cls.map (Prod.map σ id) = a.cls.map id :=
      List.map_congr_left fun x hx => Prod.ext (hc x hx) rfl
    rw [r.cls, this, List.map_id]

/-- The related state after a use of values that the renaming fixes. -/
theorem Sim.use {σ : ℕ → ℕ} {l l₁ l₂ : LinSt} {us : List ℕ} (r : Sim σ l l₁)
    (h : l.use us = some l₂) (hu : ∀ u ∈ us, σ u = u) :
    ∃ l₂', l₁.use us = some l₂' ∧ Sim σ l₂ l₂' := by
  obtain rfl := LinSt.use_eq h
  have hc : us.Nodup ∧ ∀ u ∈ us, u ∈ l.live := by
    unfold LinSt.use at h
    split_ifs at h with hc
    simpa using hc
  have hm : ∀ x ∈ us, x ∈ l₁.live := fun x hx => (r.live x).mpr ⟨x, hc.2 x hx, hu x hx⟩
  refine ⟨⟨l₁.live.filter (· ∉ us), l₁.defd, l₁.cls⟩, by simpa [LinSt.use, hc.1] using hm, ?_⟩
  refine ⟨fun x => ?_, fun a ha b hb hab => r.inj a (by grind) b (by grind) hab, r.cls, r.defd⟩
  grind [Sim.live, Sim.inj]

/-! ### Well-formed states -/

/-- A state whose live values and classical names are defined, and whose defined names are
    distinct. -/
structure WF (l : LinSt) : Prop where
  /-- The live values are defined. -/
  sub : ∀ x ∈ l.live, x ∈ l.defd
  /-- The classical names are defined. -/
  clsd : ∀ x ∈ l.cls, x.1 ∈ l.defd
  /-- The defined names are distinct. -/
  nodup : l.defd.Nodup

/-- The check keeps a state well formed. -/
theorem WF.linGo {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt} (w : WF l)
    (h : linGo l p = some l') : WF l' :=
  ⟨linGo_live_sub w.sub h, linGo_cls_defd w.clsd h, linGo_defd_nodup w.nodup h⟩

/-! ### Operands and results of an operation -/

/-- An operand is a qubit operand or a classical operand. -/
theorem mem_ofTy_or_clsOf {tys : List Ty} {vs : List ℕ} (hl : vs.length = tys.length) {x : ℕ}
    (hx : x ∈ vs) : x ∈ ofTy .qubit tys vs ∨ ∃ τ, (x, τ) ∈ clsOf tys vs := by
  induction vs generalizing tys with
  | nil => simp at hx
  | cons v vs ih =>
    cases tys with
    | nil => simp at hl
    | cons t tys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      have hof : ofTy .qubit (t :: tys) (v :: vs) =
          if t = .qubit then v :: ofTy .qubit tys vs else ofTy .qubit tys vs := by
        by_cases ht : t = .qubit <;> simp [ofTy, List.zip_cons_cons, ht]
      have hcl : clsOf (t :: tys) (v :: vs) =
          if t = .qubit then clsOf tys vs else (v, t) :: clsOf tys vs := by
        by_cases ht : t = .qubit <;> simp [clsOf, List.zip_cons_cons, ht]
      rcases List.mem_cons.mp hx with rfl | hx
      · by_cases ht : t = .qubit
        · exact Or.inl (by rw [hof, ite_eq_left ht]; simp)
        · exact Or.inr ⟨t, by simp [hcl, ht]⟩
      · rcases ih hl hx with h | ⟨τ, h⟩
        · left
          split_ifs at hof <;> simp [hof, h]
        · right
          exact ⟨τ, by split_ifs at hcl <;> simp [hcl, h]⟩

/-- A classical result is not a qubit result when the results are distinct. -/
theorem not_mem_ofTy_of_clsOf {tys : List Ty} {vs : List ℕ} (hn : vs.Nodup) {x : ℕ × Ty}
    (hx : x ∈ clsOf tys vs) : x.1 ∉ ofTy .qubit tys vs := by
  induction vs generalizing tys with
  | nil => simp [clsOf] at hx
  | cons v vs ih =>
    cases tys with
    | nil => simp [clsOf] at hx
    | cons t tys =>
      have hof : ofTy .qubit (t :: tys) (v :: vs) =
          if t = .qubit then v :: ofTy .qubit tys vs else ofTy .qubit tys vs := by
        by_cases ht : t = .qubit <;> simp [ofTy, List.zip_cons_cons, ht]
      have hcl : clsOf (t :: tys) (v :: vs) =
          if t = .qubit then clsOf tys vs else (v, t) :: clsOf tys vs := by
        by_cases ht : t = .qubit <;> simp [clsOf, List.zip_cons_cons, ht]
      have hv : v ∉ vs := (List.nodup_cons.mp hn).1
      have hsub := fun y => (ofTy_sublist .qubit tys vs).subset (a := y)
      by_cases ht : t = .qubit
      · rw [hcl, ite_eq_left ht] at hx
        rw [hof, ite_eq_left ht]
        have h1 := ih (List.nodup_cons.mp hn).2 hx
        have h2 : x.1 ∈ vs := (List.of_mem_zip (mem_clsOf hx)).1
        simp only [List.mem_cons, not_or]
        exact ⟨fun h => hv (h ▸ h2), h1⟩
      · rw [hcl, ite_eq_right ht] at hx
        rw [hof, ite_eq_right ht]
        rcases List.mem_cons.mp hx with rfl | hx
        · exact fun h => hv (hsub _ h)
        · exact ih (List.nodup_cons.mp hn).2 hx

/-! ### The walk from a cancelled operation to its user -/

/-- The invariant of the walk from a cancelled operation to its user, at the state `s` of the
    program with the pair and the state `t` of the program without it: the states are related
    along `σ` with the defined names of `t` padded to those of `s`; the tracked values `cur`
    are distinct and live and go to `back`; `σ` fixes the other live values and the classical
    names, which are not tracked; the defined names of `s` are distinct. -/
structure DInv (σ : ℕ → ℕ) (cur back : List ℕ) (s t : LinSt) : Prop where
  /-- The states are related, with padded defined names. -/
  rel : LinRel σ s ⟨t.live, s.defd, t.cls⟩
  /-- The names defined in `t` are defined in `s`. -/
  defd : ∀ x ∈ t.defd, x ∈ s.defd
  /-- The tracked values are distinct. -/
  nodup : cur.Nodup
  /-- There are as many tracked values as replacements. -/
  len : cur.length = back.length
  /-- The tracked values are live. -/
  live : ∀ x ∈ cur, x ∈ s.live
  /-- A tracked value goes to its replacement. -/
  pair : ∀ (i : ℕ) (h₁ : i < cur.length) (h₂ : i < back.length), σ cur[i] = back[i]
  /-- The other live values are fixed. -/
  fix : ∀ y ∈ s.live, y ∉ cur → σ y = y
  /-- The classical names are not tracked and are fixed. -/
  cls : ∀ x ∈ s.cls, x.1 ∉ cur ∧ σ x.1 = x.1
  /-- The defined names of `s` are distinct. -/
  dnodup : s.defd.Nodup

/-- The related state after the user of the tracked values: its results and the tracked values
    go to the replacements. -/
theorem DInv.user {σ : ℕ → ℕ} {cur back outs : List ℕ} {s t a b : LinSt}
    (d : DInv σ cur back s t) (hu : s.use cur = some a) (hd : a.define outs outs = some b)
    (hl : outs.length = cur.length) :
    LinRel (ren (outs ++ cur) (back ++ back)) b ⟨t.live, b.defd, t.cls⟩ := by
  obtain rfl := LinSt.use_eq hu
  obtain ⟨rfl, hond, hnew⟩ := LinSt.define_eq hd
  have hlen : outs.length = back.length := hl.trans d.len
  have hbm : back = cur.map σ := List.ext_getElem (by simp [d.len]) fun i h1 h2 => by
    rw [List.getElem_map]
    exact (d.pair i (by simpa [d.len] using h1) h1).symm
  have hbk : back.Nodup := hbm ▸ d.nodup.map_on fun a ha b hb h =>
    d.rel.inj a (d.live a ha) b (d.live b hb) h
  have hcd : ∀ y ∈ cur, y ∈ s.defd := fun y hy => d.rel.sub y (d.live y hy)
  have hbd : ∀ x ∈ back, x ∈ s.defd := by
    intro x hx
    rw [hbm] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact d.rel.into y (hcd y hy)
  have hnew' : ∀ y ∈ outs, y ∉ s.defd := by simpa using hnew
  have hτ := ren_append (b := cur) (d := back) hlen
  have hσ : ∀ y ∈ s.live, σ y = ren cur back y := by
    intro y hy
    by_cases hyc : y ∈ cur
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyc
      rw [ren_getElem d.nodup d.len i hi]
      exact d.pair i hi (d.len ▸ hi)
    · rw [d.fix y hy hyc, ren_of_not_mem hyc]
  have hob : ∀ y ∈ outs, ren (outs ++ cur) (back ++ back) y ∈ back := fun y hy => by
    rw [hτ, ite_eq_left hy]
    exact ren_mem hond hlen hy
  have hbo : ∀ z ∈ back, ∃ w ∈ outs, ren (outs ++ cur) (back ++ back) w = z := fun z hz => by
    obtain ⟨w, hw, hw'⟩ := ren_surj hond hlen hz
    exact ⟨w, hw, by rw [hτ, ite_eq_left hw]; exact hw'⟩
  have hcb : ∀ y ∈ cur, ren cur back y ∈ back := fun y hy => ren_mem d.nodup d.len hy
  have hτc : ∀ y, y ∉ outs → ren (outs ++ cur) (back ++ back) y = ren cur back y := fun y hy => by
    rw [hτ, ite_eq_right hy]
  have hbl : ∀ z ∈ back, z ∈ t.live := fun z hz => by
    rw [hbm] at hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact (d.rel.live _).mpr ⟨y, d.live y hy, rfl⟩
  have hfix : ∀ y ∈ s.live, y ∉ cur → ren (outs ++ cur) (back ++ back) y = y := fun y hy hyc => by
    rw [hτc y (fun h => hnew' y h (d.rel.sub y hy)), ren_of_not_mem hyc]
  have hnb : ∀ y ∈ s.live, y ∉ cur → y ∉ back := by
    intro y hy hyc hyb
    rw [hbm] at hyb
    obtain ⟨c, hc, hcy⟩ := List.mem_map.mp hyb
    exact hyc (d.rel.inj c (d.live c hc) y hy (by rw [hcy, d.fix y hy hyc]) ▸ hc)
  have hinto : ∀ y ∈ outs ++ s.defd,
      ren (outs ++ cur) (back ++ back) y ∈ outs ++ s.defd := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_right _ (hbd _ (hob y hy))
    · by_cases hyo : y ∈ outs
      · exact List.mem_append_right _ (hbd _ (hob y hyo))
      · rw [hτc y hyo]
        by_cases hyc : y ∈ cur
        · exact List.mem_append_right _ (hbd _ (hcb y hyc))
        · rw [ren_of_not_mem hyc]
          exact List.mem_append_right _ hy
  refine ⟨?_, hinto, ?_, ?_, ?_, hinto, ?_, ?_⟩
  · intro x
    refine (d.rel.live x).trans ?_
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      by_cases hyc : y ∈ cur
      · obtain ⟨w, hw, hw'⟩ := hbo (σ y) (by rw [hσ y hy]; exact hcb y hyc)
        exact ⟨w, Or.inl hw, by rw [hw', hσ y hy]⟩
      · exact ⟨y, Or.inr ⟨hy, hyc⟩, by rw [hfix y hy hyc, d.fix y hy hyc]⟩
    · rintro ⟨y, hy | ⟨hy, hyc⟩, rfl⟩
      · have h3 : ren (outs ++ cur) (back ++ back) y ∈ cur.map σ := by
          rw [← hbm]
          exact hob y hy
        obtain ⟨w, hw, hw'⟩ := List.mem_map.mp h3
        exact ⟨w, d.live w hw, hw'⟩
      · exact ⟨y, hy, by rw [hfix y hy hyc, d.fix y hy hyc]⟩
  · intro e he
    change e ∉ outs ++ s.defd at he
    have h1 : e ∉ outs := fun h => he (List.mem_append_left _ h)
    have h2 : e ∉ s.defd := fun h => he (List.mem_append_right _ h)
    refine ⟨he, ?_⟩
    rw [hτc e h1, ren_of_not_mem (fun h => h2 (hcd e h))]
  · intro a ha b hb hab
    change a ∈ outs ++ s.live.filter (· ∉ cur) at ha
    change b ∈ outs ++ s.live.filter (· ∉ cur) at hb
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at ha hb
    rcases ha with ha | ⟨ha, hac⟩ <;> rcases hb with hb | ⟨hb, hbc⟩
    · rw [hτ, ite_eq_left ha, hτ, ite_eq_left hb] at hab
      exact ren_inj hond hbk hlen ha hb hab
    · exact absurd (hab ▸ hob a ha) (by rw [hfix b hb hbc]; exact hnb b hb hbc)
    · exact absurd (hab ▸ hob b hb) (by rw [hfix a ha hac]; exact hnb a ha hac)
    · rwa [hfix a ha hac, hfix b hb hbc] at hab
  · intro y hy
    change y ∈ outs ++ s.live.filter (· ∉ cur) at hy
    change y ∈ outs ++ s.defd
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (d.rel.sub y (List.mem_filter.mp hy).1)
  · change t.cls = s.cls.map _
    rw [d.rel.cls]
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := d.cls x hx
    have hxo : x.1 ∉ outs := fun h => hnew' _ h (d.rel.clsd x hx)
    simp [Prod.map, hx2, hτc _ hxo, ren_of_not_mem hx1]
  · exact fun x hx => List.mem_append_right _ (d.rel.clsd x hx)

/-- A name that avoids names defined at the start and the classical scope avoids the classical
    scope at the end. -/
theorem linGo_cls_avoid {O : Type} [OpSig O] {p : Prog O} {l m : LinSt} (hn : l.defd.Nodup)
    (h : linGo l p = some m) {X : List ℕ} (hX : ∀ x ∈ X, x ∈ l.defd)
    (hc : ∀ x ∈ l.cls, x.1 ∉ X) : ∀ x ∈ m.cls, x.1 ∉ X := by
  intro x hx hxX
  rcases linGo_cls_sub h x hx with h1 | h1
  · exact hc x h1 hxX
  · have hmem : x.1 ∈ (defsTy p).map Prod.fst := List.mem_map_of_mem h1
    have hnd := linGo_defd_nodup hn h
    rw [linGo_defd_eq h] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ hmem _ (hX _ hxX) rfl

/-- A related state is related to the state padded with the defined names of the first. -/
theorem LinRel.pad {σ : ℕ → ℕ} {s t : LinSt} (r : LinRel σ s t) :
    LinRel σ s ⟨t.live, s.defd, t.cls⟩ :=
  ⟨r.live, r.into, fun d hd => ⟨hd, (r.new d hd).2⟩, r.inj, r.sub, r.into, r.cls, r.clsd⟩

/-- **The walk across an operation**: both states take the operation, the second on the images
    of its qubit operands, and the states are related as in the invariant. -/
theorem DInv.advance {σ : ℕ → ℕ} {cur back qi qo outs : List ℕ} {c : List (ℕ × Ty)}
    {s t a b : LinSt} (d : DInv σ cur back s t) (hu : s.use qi = some a)
    (hdf : a.define outs qo = some b) (hq : ∀ x ∈ qo, x ∈ outs) (hc : ∀ x ∈ c, x.1 ∈ outs) :
    ∃ ta tb, t.use (qi.map σ) = some ta ∧ ta.define outs qo = some tb ∧
      LinRel σ ⟨b.live, b.defd, c ++ b.cls⟩ ⟨tb.live, b.defd, c ++ tb.cls⟩ ∧
      (∀ x ∈ tb.defd, x ∈ b.defd) ∧ b.defd.Nodup := by
  have hdn : b.defd.Nodup :=
    LinSt.define_defd_nodup hdf (by rw [LinSt.use_defd hu]; exact d.dnodup)
  obtain ⟨a₂, hu₂, ra⟩ := d.rel.use hu
  obtain ⟨b₂, hd₂, rb⟩ := ra.define hdf hq
  have hc2 : (qi.map σ).Nodup ∧ ∀ u ∈ qi.map σ, u ∈ t.live := by
    unfold LinSt.use at hu₂
    split_ifs at hu₂ with hc2
    simpa using hc2
  have hua := LinSt.use_eq hu
  have hub := LinSt.use_eq hu₂
  have hdb := LinSt.define_eq hdf
  have hdc := LinSt.define_eq hd₂
  have hnew : ∀ y ∈ outs, y ∉ s.defd := by
    have := hdb.2.2
    rw [LinSt.use_defd hu] at this
    exact this
  have hσo : ∀ y ∈ outs, σ y = y := fun y hy => (d.rel.new y (hnew y hy)).2
  have hom : outs.map σ = outs := by simpa using List.map_congr_left (g := id) hσo
  have hqm : qo.map σ = qo := by
    simpa using List.map_congr_left (g := id) fun y hy => hσo y (hq y hy)
  have hcm : c.map (Prod.map σ id) = c := by
    simpa using List.map_congr_left (g := id) fun x hx => by simp [Prod.map, hσo _ (hc x hx)]
  have ht : t.use (qi.map σ) = some ⟨t.live.filter (· ∉ qi.map σ), t.defd, t.cls⟩ := by
    simpa [LinSt.use, hc2.1] using hc2.2
  have hnt : ∀ y ∈ outs, y ∉ t.defd := fun y hy hy' => hnew y hy (d.defd y hy')
  have htd : (⟨t.live.filter (· ∉ qi.map σ), t.defd, t.cls⟩ : LinSt).define outs qo =
      some ⟨qo ++ t.live.filter (· ∉ qi.map σ), outs ++ t.defd, t.cls⟩ := by
    simpa [LinSt.define, hdb.2.1] using hnt
  refine ⟨_, _, ht, htd, ?_, ?_, hdn⟩
  · have := rb.scope c fun x hx => by
      rw [LinSt.define_defd hdf]
      exact List.mem_append_left _ (hc x hx)
    rw [hdc.1, hub, hcm, hom, hqm] at this
    rw [hdb.1] at this ⊢
    simpa [hua] using this
  · intro x hx
    rw [hdb.1]
    simp only [List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (by rw [hua]; exact d.defd x hx)

/-- The operands of a qubit use are distinct and live. -/
theorem LinSt.use_ok {s a : LinSt} {us : List ℕ} (h : s.use us = some a) :
    us.Nodup ∧ ∀ u ∈ us, u ∈ s.live := by
  unfold LinSt.use at h
  split_ifs at h with hc
  simpa using hc

/-- **The step across an operation in the walk**: the second program takes the operation on
    operands `ins2` that stand for the images of the first program's qubit operands, and the
    invariant holds again at the states after it for the new tracked values. -/
theorem DInv.opStep {O : Type} [OpSig O] {σ : ℕ → ℕ} {cur back cur' back' ins ins2 outs : List ℕ}
    {o : O} {s t a b : LinSt} (d : DInv σ cur back s t)
    (hu : s.use (ofTy .qubit (OpSig.ins o) ins) = some a)
    (hdf : a.define outs (ofTy .qubit (OpSig.outs o) outs) = some b)
    (hok : OpSig.ok o = true ∧ ins2.length = (OpSig.ins o).length ∧
      outs.length = (OpSig.outs o).length ∧ clsOk t.cls (OpSig.ins o) ins2 = true)
    (hq2 : ofTy .qubit (OpSig.ins o) ins2 = (ofTy .qubit (OpSig.ins o) ins).map σ)
    (hn' : cur'.Nodup) (hl' : cur'.length = back'.length) (hlive' : ∀ x ∈ cur', x ∈ b.live)
    (hpair' : ∀ (i : ℕ) (h₁ : i < cur'.length) (h₂ : i < back'.length), σ cur'[i] = back'[i])
    (hfix' : ∀ y ∈ b.live, y ∉ cur' → σ y = y)
    (hcls' : ∀ x ∈ clsOf (OpSig.outs o) outs ++ s.cls, x.1 ∉ cur' ∧ σ x.1 = x.1) :
    ∃ t', (∀ k : Prog O, linGo t (.op o ins2 outs k) = linGo t' k) ∧
      DInv σ cur' back' ⟨b.live, b.defd, clsOf (OpSig.outs o) outs ++ b.cls⟩ t' := by
  have hcm : ∀ x ∈ clsOf (OpSig.outs o) outs, x.1 ∈ outs := fun x hx =>
    (List.of_mem_zip (mem_clsOf hx)).1
  obtain ⟨ta, tb, ht, htd, hrel, hdef, hdn⟩ := d.advance hu hdf
    (fun x hx => (ofTy_sublist _ _ _).subset hx) hcm
  refine ⟨⟨tb.live, tb.defd, clsOf (OpSig.outs o) outs ++ tb.cls⟩, fun k => ?_, ?_⟩
  · grind [linGo]
  · have hbc : b.cls = s.cls := by rw [LinSt.define_cls hdf, LinSt.use_cls hu]
    refine ⟨hrel, hdef, hn', hl', hlive', hpair', hfix', ?_, hdn⟩
    rw [hbc]
    exact hcls'

/-- The renaming of a state in the invariant is the renaming of the tracked values on its live
    values. -/
theorem DInv.eq_ren {σ : ℕ → ℕ} {cur back : List ℕ} {s t : LinSt} (d : DInv σ cur back s t)
    {y : ℕ} (hy : y ∈ s.live) : σ y = ren cur back y := by
  by_cases hyc : y ∈ cur
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hyc
    grind [ren_getElem, DInv.pair, DInv.len, DInv.nodup]
  · grind [ren_of_not_mem, DInv.fix]

/-- **The check after dropping the user across passing operations**: from states in the
    invariant, the program without the user passes the check, and the end states are related
    along a renaming that fixes the escaping values, the untracked names defined at the start
    and the classical names at the end. -/
theorem linGo_dropUserC {O : Type} [DecidableEq O] [OpSig O] [OpTraits O] {o : O} {a : ℕ}
    (hi : OpSig.ins o = List.replicate a .qubit) (ho : OpSig.outs o = List.replicate a .qubit)
    {ks : List Kind} {esc : List ℕ} {σ : ℕ → ℕ} (q : Prog O) :
    ∀ {cur back : List ℕ} {s t m : LinSt} {k' : Prog O},
      dropUserC o ks esc cur back q = some k' → linGo s q = some m → DInv σ cur back s t →
      ∃ m' τ, linGo t k' = some m' ∧ Sim τ m m' ∧ (∀ x ∈ esc, τ x = x) ∧
        (∀ x ∈ s.defd, x ∉ cur → τ x = x) ∧ ∀ x ∈ m.cls, τ x.1 = x.1 := by
  induction q with
  | done => intro cur back s t m k' hd; simp [dropUserC] at hd
  | op o' ins outs k ih =>
    intro cur back s t m k' hd h d
    simp only [dropUserC] at hd
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨hg, b, ⟨u, hu, hdf⟩, hk⟩ := h
    have hbd : b.defd = outs ++ s.defd := by rw [LinSt.define_defd hdf, LinSt.use_defd hu]
    have hbc : b.cls = s.cls := by rw [LinSt.define_cls hdf, LinSt.use_cls hu]
    have hnew : ∀ y ∈ outs, y ∉ s.defd := by
      have := (LinSt.define_eq hdf).2.2
      rw [LinSt.use_defd hu] at this
      exact this
    have hcd : ∀ y ∈ cur, y ∈ s.defd := fun y hy => d.rel.sub y (d.live y hy)
    have hqi := LinSt.use_ok hu
    have hσo : ∀ y ∈ outs, σ y = y := fun y hy => (d.rel.new y (hnew y hy)).2
    have hid : s.cls.map (Prod.map σ id) = s.cls := by
      conv_rhs => rw [← List.map_id s.cls]
      exact List.map_congr_left fun x hx => Prod.ext (d.cls x hx).2 rfl
    have hcls : t.cls = s.cls := d.rel.cls.trans hid
    have hqsub : ∀ x ∈ ofTy .qubit (OpSig.ins o') ins, x ∈ ins := fun x hx =>
      (ofTy_sublist _ _ _).subset hx
    have hoq : ∀ x ∈ ofTy .qubit (OpSig.outs o') outs, x ∈ outs := fun x hx =>
      (ofTy_sublist _ _ _).subset hx
    have hcm : ∀ x ∈ clsOf (OpSig.outs o') outs, x.1 ∈ outs := fun x hx =>
      (List.of_mem_zip (mem_clsOf hx)).1
    have hbl : b.live = ofTy .qubit (OpSig.outs o') outs ++
        s.live.filter (· ∉ ofTy .qubit (OpSig.ins o') ins) := by
      rw [(LinSt.define_eq hdf).1, LinSt.use_eq hu]
    split_ifs at hd with hhit hall hps
    · obtain ⟨hoo, hins, hesc⟩ := hhit
      subst hoo
      cases hd
      rw [hins] at hu hg
      have hla : cur.length = a := by simpa [hi] using hg.2.1
      have hlo : outs.length = a := by simpa [ho] using hg.2.2.1
      rw [hi, ← hla, ofTy_replicate_self] at hu
      rw [ho, ← hlo, ofTy_replicate_self] at hdf
      rw [ho, clsOf_replicate_qubit, List.nil_append] at hk
      have hr := d.user hu hdf (hlo.trans hla.symm)
      obtain ⟨l₁, hl₁, hrel⟩ := linGo_substV k hr hk
      have hsame : Same ⟨t.live, b.defd, t.cls⟩ t :=
        ⟨fun _ => Iff.rfl, rfl, fun x hx => by
          rw [hbd]
          exact List.mem_append_right _ (d.defd x hx)⟩
      obtain ⟨l₂, hl₂, hs₂⟩ := linGo_mono _ hsame hl₁
      have hesc' : ∀ y ∈ outs ++ cur, y ∉ esc := by grind
      refine ⟨l₂, _, hl₂, hrel.toSim.same hs₂, fun x hx => ren_of_not_mem fun h => hesc' x h hx,
        fun x hx hxc => ren_of_not_mem ?_, fun x hx => ren_of_not_mem ?_⟩
      · simp only [List.mem_append, not_or]
        exact ⟨fun h => hnew x h hx, hxc⟩
      · have hnd : b.defd.Nodup :=
          LinSt.define_defd_nodup hdf (by rw [LinSt.use_defd hu]; exact d.dnodup)
        refine linGo_cls_avoid (l := ⟨b.live, b.defd, b.cls⟩) hnd hk (X := outs ++ cur) ?_ ?_ x hx
        · intro y hy
          rw [hbd]
          rcases List.mem_append.mp hy with hy | hy
          · exact List.mem_append_left _ hy
          · exact List.mem_append_right _ (hcd y hy)
        · intro z hz
          rw [hbc] at hz
          simp only [List.mem_append, not_or]
          exact ⟨fun h => hnew _ h (d.rel.clsd z hz), (d.cls z hz).1⟩
    · obtain ⟨k'', hk'', rfl⟩ := Option.map_eq_some_iff.mp hd
      have hall' : ∀ x ∈ ins, x ∉ cur := by simpa using hall
      have hqfix : ∀ x ∈ ofTy .qubit (OpSig.ins o') ins, σ x = x := fun x hx =>
        d.fix x (hqi.2 x hx) (hall' x (hqsub _ hx))
      obtain ⟨t', hlin, d'⟩ := d.opStep (ins2 := ins) (cur' := cur) (back' := back) hu hdf
        ⟨hg.1, hg.2.1, hg.2.2.1, by rw [hcls]; exact hg.2.2.2⟩
        ((List.map_congr_left hqfix).trans (List.map_id _)).symm d.nodup d.len
        (fun x hx => by
          rw [hbl]
          refine List.mem_append_right _ (List.mem_filter.mpr ⟨d.live x hx, ?_⟩)
          simpa using fun h => hall' x (hqsub _ h) hx)
        d.pair
        (fun y hy hyc => by
          rw [hbl] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hσo y (hoq _ hy)
          · exact d.fix y (List.mem_filter.mp hy).1 hyc)
        (fun x hx => by
          rcases List.mem_append.mp hx with hx | hx
          · have hxo := hcm x hx
            exact ⟨fun h => hnew _ hxo (hcd _ h), hσo _ hxo⟩
          · exact d.cls x hx)
      obtain ⟨m', τ, hl, hsim, he, hdd, hc⟩ := ih hk'' hk d'
      refine ⟨m', τ, by rw [hlin]; exact hl, hsim, he, fun x hx hxc => hdd x ?_ hxc, hc⟩
      rw [hbd]
      exact List.mem_append_right _ hx
    · obtain ⟨k'', hk'', rfl⟩ := Option.map_eq_some_iff.mp hd
      set qi := ofTy .qubit (OpSig.ins o') ins with hqi_def
      set qo := ofTy .qubit (OpSig.outs o') outs with hqo_def
      have hond : outs.Nodup := (LinSt.define_eq hdf).2.1
      have hqond : qo.Nodup := (ofTy_sublist _ _ _).nodup hond
      have hren : ∀ z ∈ cur.map (ren qi qo), z ∈ qo ∨ z ∈ cur := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        by_cases hyq : y ∈ qi
        · exact Or.inl (ren_mem hqi.1 hps.2 hyq)
        · exact Or.inr (by rwa [ren_of_not_mem hyq])
      have hq2 : ofTy .qubit (OpSig.ins o') (ins.map (ren cur back)) = qi.map σ := by
        rw [ofTy_map]
        exact List.map_congr_left fun x hx => (d.eq_ren (hqi.2 x hx)).symm
      have hcl2 : clsOk t.cls (OpSig.ins o') (ins.map (ren cur back)) = true := by
        have h1 := hg.2.2.2
        simp only [clsOk, List.all_eq_true, decide_eq_true_eq] at h1 ⊢
        rw [clsOf_map, hcls]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have e : ren cur back y.1 = y.1 := ren_of_not_mem (d.cls y (h1 y hy)).1
        rw [show Prod.map (ren cur back) id y = y from Prod.ext e rfl]
        exact h1 y hy
      have hn' : (cur.map (ren qi qo)).Nodup := d.nodup.map_on fun a ha b' hb h => by
        by_cases haq : a ∈ qi <;> by_cases hbq : b' ∈ qi
        · exact ren_inj hqi.1 hqond hps.2 haq hbq h
        · rw [ren_of_not_mem hbq] at h
          exact absurd (hcd b' hb) (hnew b' (hoq _ (h ▸ ren_mem hqi.1 hps.2 haq)))
        · rw [ren_of_not_mem haq] at h
          exact absurd (hcd a ha) (hnew a (hoq _ (h.symm ▸ ren_mem hqi.1 hps.2 hbq)))
        · rwa [ren_of_not_mem haq, ren_of_not_mem hbq] at h
      have hlive' : ∀ x ∈ cur.map (ren qi qo), x ∈ b.live := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rw [hbl]
        by_cases hyq : y ∈ qi
        · exact List.mem_append_left _ (ren_mem hqi.1 hps.2 hyq)
        · rw [ren_of_not_mem hyq]
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨d.live y hy, by simpa using hyq⟩)
      have hpair' : ∀ (i : ℕ) (h₁ : i < (cur.map (ren qi qo)).length)
          (h₂ : i < ((cur.zip back).map fun x => if x.1 ∈ qi then ren qi qo x.1 else x.2).length),
          σ (cur.map (ren qi qo))[i] =
            ((cur.zip back).map fun x => if x.1 ∈ qi then ren qi qo x.1 else x.2)[i] := by
        intro i h₁ h₂
        have hi : i < cur.length := by simpa using h₁
        have hib : i < back.length := d.len ▸ hi
        simp only [List.getElem_map, List.getElem_zip]
        by_cases hyq : cur[i] ∈ qi
        · simp only [hyq, ↓reduceIte]
          exact hσo _ (hoq _ (ren_mem hqi.1 hps.2 hyq))
        · simp only [hyq, ↓reduceIte]
          rw [ren_of_not_mem hyq]
          exact d.pair i hi hib
      have hfix' : ∀ y ∈ b.live, y ∉ cur.map (ren qi qo) → σ y = y := by
        intro y hy hyc
        rw [hbl] at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hσo y (hoq _ hy)
        · have hyf := List.mem_filter.mp hy
          have hyq : y ∉ qi := by simpa using hyf.2
          exact d.fix y hyf.1 fun hc => hyc (List.mem_map.mpr ⟨y, hc, ren_of_not_mem hyq⟩)
      have hcls' : ∀ x ∈ clsOf (OpSig.outs o') outs ++ s.cls,
          x.1 ∉ cur.map (ren qi qo) ∧ σ x.1 = x.1 := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have hxo := hcm x hx
          have hxq := not_mem_ofTy_of_clsOf hond hx
          refine ⟨fun h => ?_, hσo _ hxo⟩
          rcases hren _ h with h | h
          · exact hxq h
          · exact hnew _ hxo (hcd _ h)
        · refine ⟨fun h => ?_, (d.cls x hx).2⟩
          rcases hren _ h with h | h
          · exact hnew _ (hoq _ h) (d.rel.clsd x hx)
          · exact (d.cls x hx).1 h
      obtain ⟨t', hlin, d'⟩ := d.opStep (ins2 := ins.map (ren cur back))
        (cur' := cur.map (ren qi qo))
        (back' := (cur.zip back).map fun x : ℕ × ℕ => if x.1 ∈ qi then ren qi qo x.1 else x.2) hu
        hdf
        ⟨hg.1, by simpa using hg.2.1, hg.2.2.1, hcl2⟩ hq2 hn' (by simp [d.len]) hlive' hpair'
        hfix' hcls'
      obtain ⟨m', τ, hl, hsim, he, hdd, hc⟩ := ih hk'' hk d'
      refine ⟨m', τ, by rw [hlin]; exact hl, hsim, he, fun x hx hxc => hdd x ?_ ?_, hc⟩
      · rw [hbd]
        exact List.mem_append_right _ hx
      · intro hmem
        rcases hren x hmem with h | h
        · exact hnew x (hoq _ h) hx
        · exact hxc h
  | ifBit => intro cur back s t m k' hd; simp [dropUserC] at hd
  | whileBit => intro cur back s t m k' hd; simp [dropUserC] at hd

/-- The invariant at the start of the walk, from a state `l₁` with the live values and scope of
    `l` and at most its defined names. -/
theorem DInv.start {l l₁ a b : LinSt} {ins outs : List ℕ} (r : Same l l₁) (w : WF l)
    (hu : l.use ins = some a) (hd : a.define outs outs = some b) (hl : outs.length = ins.length) :
    ∃ b₀, Same b b₀ ∧ DInv (ren outs ins) outs ins b₀ l₁ ∧ b₀.defd = b.defd := by
  have r0 : Same l ⟨l₁.live, l.defd, l₁.cls⟩ := ⟨r.live, r.cls, fun x hx => hx⟩
  obtain ⟨a₀, hu₀, ra⟩ := r0.use hu
  obtain ⟨b₀, hd₀, rb⟩ := ra.define hd
  have hs : ∀ y ∈ l₁.live, y ∈ l.defd := fun y hy => w.sub y ((r.live y).mp hy)
  have hc : ∀ x ∈ l₁.cls, x.1 ∈ l.defd := fun x hx => w.clsd x (r.cls ▸ hx)
  obtain ⟨rs, hond, -, -, -⟩ :=
    LinRel.start (l := ⟨l₁.live, l.defd, l₁.cls⟩) hs hc hu₀ hd₀ hl
  have hd0 : b₀.defd = outs ++ l.defd := by
    rw [LinSt.define_defd hd₀, LinSt.use_defd hu₀]
  have hbd : b.defd = outs ++ l.defd := by
    rw [LinSt.define_defd hd, LinSt.use_defd hu]
  have hnew : ∀ x ∈ outs, x ∉ l.defd := by
    have := (LinSt.define_eq hd₀).2.2
    rw [LinSt.use_defd hu₀] at this
    exact this
  refine ⟨b₀, rb, ⟨rs.pad, ?_, hond, hl, ?_, ?_, ?_, ?_, ?_⟩, hd0.trans hbd.symm⟩
  · intro x hx
    rw [hd0]
    exact List.mem_append_right _ (r.defd x hx)
  · intro x hx
    rw [(LinSt.define_eq hd₀).1]
    exact List.mem_append_left _ hx
  · intro i h₁ h₂
    exact ren_getElem hond hl i h₁
  · intro y _ hy
    exact ren_of_not_mem hy
  · intro x hx
    have hx' : x ∈ l₁.cls := by rwa [LinSt.define_cls hd₀, LinSt.use_cls hu₀] at hx
    have := w.clsd x (r.cls ▸ hx')
    exact ⟨fun h => hnew _ h this, ren_of_not_mem fun h => hnew _ h this⟩
  · exact LinSt.define_defd_nodup hd₀ (by rw [LinSt.use_defd hu₀]; exact w.nodup)

/-! ### Cancellation keeps the check -/

/-- **Cancellation with marked operations in a region keeps the check**: from a state with
    fewer defined names, the region after cancellation passes the check, and the end states are
    related along a renaming that fixes the escaping values, the names defined at the start and
    the classical names at the end. -/
theorem linGo_cancelCKeep {O : Type} [DecidableEq O] [OpSig O] [OpTraits O]
    (hsi : ∀ o : O, OpTraits.selfInv o = true →
      ∃ a, OpSig.ins o = List.replicate a .qubit ∧ OpSig.outs o = List.replicate a .qubit)
    (keep : O → List ℕ → List ℕ → Bool) (p : Prog O) :
    ∀ (esc : List ℕ) {l l₁ l' : LinSt}, Same l l₁ → WF l → linGo l p = some l' →
      ∃ l₁' σ, linGo l₁ (cancelCKeep keep esc p) = some l₁' ∧ Sim σ l' l₁' ∧ (∀ x ∈ esc, σ x = x) ∧
        (∀ x ∈ l.defd, σ x = x) ∧ ∀ x ∈ l'.cls, σ x.1 = x.1 := by
  induction p with
  | done =>
    intro esc l l₁ l' r w h
    obtain rfl := Option.some.inj h
    refine ⟨l₁, id, by simp [cancelCKeep, linGo], ⟨fun x => ?_, fun a _ b _ h => h, ?_, r.defd⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    · simpa using r.live x
    · simp [r.cls]
  | op o ins outs k ih =>
    intro esc l l₁ l' r w h
    have h0 := h
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
    obtain ⟨hg, b, ⟨u, hu, hdf⟩, hk⟩ := h
    have hs : linGo l (.op o ins outs .done) =
        some ⟨b.live, b.defd, clsOf (OpSig.outs o) outs ++ b.cls⟩ := by
      simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff]
      exact ⟨hg, b, ⟨u, hu, hdf⟩, rfl⟩
    have ws := w.linGo hs
    have hdm : ∀ x ∈ l.defd, x ∈ b.defd := fun x hx => by
      rw [LinSt.define_defd hdf, LinSt.use_defd hu]
      exact List.mem_append_right _ hx
    have hkeep : ∃ l₁' σ, linGo l₁ (.op o ins outs (cancelCKeep keep esc k)) = some l₁' ∧
        Sim σ l' l₁' ∧ (∀ x ∈ esc, σ x = x) ∧ (∀ x ∈ l.defd, σ x = x) ∧
          ∀ x ∈ l'.cls, σ x.1 = x.1 := by
      obtain ⟨s₁, hs₁, rs⟩ := linGo_mono (.op o ins outs .done) r hs
      obtain ⟨m, σ, hm, hsim, he, hd, hc⟩ := ih esc rs ws hk
      refine ⟨m, σ, ?_, hsim, he, fun x hx => hd x (hdm x hx), hc⟩
      rw [linGo_op_cont, hs₁]
      exact hm
    by_cases hinv : (OpTraits.selfInv o && !keep o ins outs) = true
    · simp only [cancelCKeep, hinv, ↓reduceIte]
      cases hdr : dropUserC o (OpTraits.kinds o) esc outs ins (cancelCKeep keep esc k) with
      | none => simpa only [hdr] using hkeep
      | some k' =>
        dsimp only
        obtain ⟨a, hi, ho⟩ := hsi o (Bool.and_eq_true _ _ ▸ hinv).1
        have hla : ins.length = a := by simpa [hi] using hg.2.1
        have hlo : outs.length = a := by simpa [ho] using hg.2.2.1
        have hu' : l.use ins = some u := by
          rw [hi, ← hla, ofTy_replicate_self] at hu
          exact hu
        have hdf' : u.define outs outs = some b := by
          rw [ho, ← hlo, ofTy_replicate_self] at hdf
          exact hdf
        have hco : clsOf (OpSig.outs o) outs = [] := by rw [ho, clsOf_replicate_qubit]
        rw [hco, List.nil_append] at hk ws
        obtain ⟨b₀, rb, d, hbd⟩ := DInv.start r w hu' hdf' (hlo.trans hla.symm)
        have hnew : ∀ x ∈ l.defd, x ∉ outs := fun x hx hxo => by
          have := (LinSt.define_eq hdf').2.2 x hxo
          rw [LinSt.use_defd hu'] at this
          exact this hx
        obtain ⟨m, σ, hm, hsim, he, hdd, hc⟩ := ih esc rb ws hk
        obtain ⟨m', τ, hl, hsim', he', hd', hc'⟩ := linGo_dropUserC hi ho _ hdr hm d
        refine ⟨m', τ ∘ σ, hl, hsim.comp hsim', fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
        · simp [Function.comp, he x hx, he' x hx]
        · have hx1 : σ x = x := hdd x (hdm x hx)
          simp [Function.comp, hx1, hd' x (hbd ▸ hdm x hx) (hnew x hx)]
        · have hmem : (σ x.1, x.2) ∈ m.cls := by
            rw [hsim.cls]
            exact List.mem_map.mpr ⟨x, hx, rfl⟩
          have := hc' _ hmem
          simp only [Function.comp, hc x hx] at this ⊢
          exact this
    · simpa only [cancelCKeep, hinv, Bool.false_eq_true, ↓reduceIte] using hkeep
  | ifBit b t e js k iht ihe ihk =>
    intro esc l l₁ l' r w h
    rw [linGo_ifBit_cont] at h
    obtain ⟨s, hs, hk⟩ := Option.bind_eq_some_iff.mp h
    have ws := w.linGo hs
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff,
      Option.some.injEq] at hs
    obtain ⟨hb, t₂, ⟨t₁, ht, htu⟩, e₂, ⟨e₁, he, heu⟩, hlive, l₂, hd, rfl⟩ := hs
    simp only [List.all_eq_true, decide_eq_true_eq] at hlive
    obtain ⟨h1, h2, h3, h4⟩ := hlive
    have hdl : ∀ x ∈ l.defd, x ∈ t₂.defd := fun x hx => by
      rw [LinSt.use_defd htu]
      exact linGo_defd_mono ht x hx
    have ht2sub : ∀ x ∈ t₂.live, x ∈ t₂.defd :=
      LinSt.use_sub htu (linGo_live_sub w.sub ht)
    have hlt : ∀ x ∈ t₂.live, x ∈ l.live := fun x hx => by
      have hx2 := h1 x hx
      rw [LinSt.use_eq heu] at hx2
      exact linGo_live_old e he x (List.mem_filter.mp hx2).1 (ht2sub x hx)
    have hle : ∀ x ∈ e₂.live, x ∈ l.live := fun x hx => hlt x (h2 x hx)
    obtain ⟨t₁', σt, ht', st, het, hdt, hct⟩ := iht (js.map Join.thn) r w ht
    obtain ⟨t₂', htu', st2⟩ := st.use htu fun u hu =>
      het u ((qsel_sublist _ _ _).subset hu)
    have rE : Same ⟨l.live, t₂.defd, l.cls⟩ ⟨l₁.live, t₂'.defd, l₁.cls⟩ :=
      ⟨r.live, r.cls, st2.defd⟩
    have wE : WF ⟨l.live, t₂.defd, l.cls⟩ :=
      ⟨fun x hx => hdl x (w.sub x hx), fun x hx => hdl _ (w.clsd x hx), by
        rw [LinSt.use_defd htu]
        exact linGo_defd_nodup w.nodup ht⟩
    obtain ⟨e₁', σe, he', se, hee, hde, hce⟩ := ihe (js.map Join.els) rE wE he
    obtain ⟨e₂', heu', se2⟩ := se.use heu fun u hu =>
      hee u ((qsel_sublist _ _ _).subset hu)
    have sameT : Same t₂ t₂' := st2.toSame (fun x hx => hdt x (w.sub x (hlt x hx)))
      (fun x hx => hct x (by rwa [LinSt.use_cls htu] at hx))
    have sameE : Same e₂ e₂' := se2.toSame (fun x hx => hde x (hdl x (w.sub x (hle x hx))))
      (fun x hx => hce x (by rwa [LinSt.use_cls heu] at hx))
    obtain ⟨l₂', hd', rl₂⟩ := (show Same ⟨t₂.live, e₂.defd, l.cls⟩ ⟨t₂'.live, e₂'.defd, l₁.cls⟩
      from ⟨sameT.live, r.cls, sameE.defd⟩).define hd
    have rs := rl₂.scope (csel (·.ty) (·.out) js)
    obtain ⟨c', σ, hk', rc, hesc, hdd, hcl⟩ := ihk esc rs ws hk
    refine ⟨c', σ, ?_, rc, hesc, fun x hx => hdd x ?_, hcl⟩
    · simp only [cancelCKeep]
      rw [linGo_ifBit_cont]
      have : linGo l₁ (.ifBit b (cancelCKeep keep (js.map Join.thn) t)
          (cancelCKeep keep (js.map Join.els) e) js
          .done) = some ⟨l₂'.live, l₂'.defd, csel (·.ty) (·.out) js ++ l₂'.cls⟩ := by
        simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff,
          Option.some.injEq]
        refine ⟨by rw [r.cls]; exact hb, t₂', ⟨t₁', ht', htu'⟩, e₂', ⟨e₁', he', heu'⟩, ?_, l₂',
          hd', rfl⟩
        simp only [List.all_eq_true, decide_eq_true_eq]
        refine ⟨fun x hx => (sameE.live x).mpr (h1 x ((sameT.live x).mp hx)),
          fun x hx => (sameT.live x).mpr (h2 x ((sameE.live x).mp hx)), fun x hx => ?_,
          fun x hx => ?_⟩
        · rw [sameT.cls]
          exact h3 x hx
        · rw [sameE.cls]
          exact h4 x hx
      rw [this]
      exact hk'
    · change x ∈ l₂.defd
      rw [LinSt.define_defd hd]
      refine List.mem_append_right _ ?_
      change x ∈ e₂.defd
      rw [LinSt.use_defd heu]
      exact linGo_defd_mono he x (hdl x hx)
  | whileBit g b body cs k ihg ihb ihk =>
    intro esc l l₁ l' r w h
    rw [linGo_whileBit_cont] at h
    obtain ⟨s, hs, hk⟩ := Option.bind_eq_some_iff.mp h
    have ws := w.linGo hs
    simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff,
      Option.some.injEq] at hs
    obtain ⟨⟨hci, hy⟩, a₁, hu, lg, ⟨a₂, hd, hg⟩, lx, hxu, b₂, ⟨b₁, hbd, hbu⟩, hlive, l₃, hd',
      rfl⟩ := hs
    simp only [List.all_eq_true, decide_eq_true_eq] at hlive
    obtain ⟨hgb, hex, hx1, hx2, hb1, hb2, hyc⟩ := hlive
    have hdl2 : ∀ x ∈ l.defd, x ∈ a₂.defd := fun x hx => by
      rw [LinSt.define_defd hd, LinSt.use_defd hu]
      exact List.mem_append_right _ hx
    have hw1 : ∀ x ∈ a₁.live, x ∈ a₁.defd := LinSt.use_sub hu w.sub
    have hw2 : ∀ x ∈ a₂.live, x ∈ a₂.defd :=
      LinSt.define_sub hd (fun x hx => (qsel_sublist _ _ _).subset hx) hw1
    have wG : WF ⟨a₂.live, a₂.defd, csel (·.ty) (·.param) cs ++ a₂.cls⟩ := by
      refine ⟨hw2, fun x hx => ?_, (LinSt.define_defd_nodup hd (by
        rw [LinSt.use_defd hu]
        exact w.nodup) : a₂.defd.Nodup)⟩
      rcases List.mem_append.mp hx with hx | hx
      · have := mem_csel hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp this
        rw [LinSt.define_defd hd]
        exact List.mem_append_left _ (List.mem_map_of_mem hc)
      · rw [LinSt.define_cls hd, LinSt.use_cls hu] at hx
        exact hdl2 _ (w.clsd x hx)
    obtain ⟨a₁', hu', ra₁⟩ := r.use hu
    obtain ⟨a₂', hd₁', ra₂⟩ := ra₁.define hd
    have hexit : ∀ u ∈ qsel (·.ty) (·.exit) cs,
        u ∈ b :: (cs.map Carry.exit ++ Prog.reads body ++ Prog.reads k) := fun u hu => by
      have hm : u ∈ cs.map (·.exit) := (qsel_sublist _ _ _).subset hu
      simp only [List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl (Or.inl hm))
    obtain ⟨lg₁, σg, hg', sg, heg, hdg, hcg⟩ :=
      ihg (b :: (cs.map Carry.exit ++ Prog.reads body ++ Prog.reads k)) (ra₂.scope _) wG hg
    have hlg : ∀ x ∈ lg.live, σg x = x := by
      intro x hx
      by_cases hxq : x ∈ qsel (·.ty) (·.exit) cs
      · exact heg x (hexit x hxq)
      · have hxl : x ∈ lx.live := by
          rw [LinSt.use_eq hxu]
          exact List.mem_filter.mpr ⟨hx, by simpa using hxq⟩
        have h1' := hx1 x hxl
        rw [LinSt.use_eq hu] at h1'
        exact hdg x (hdl2 x (w.sub x (List.mem_filter.mp h1').1))
    have sameG : Same lg lg₁ := sg.toSame hlg hcg
    have wlg := wG.linGo hg
    obtain ⟨lx₁, hxu', sameX⟩ := sameG.use hxu
    obtain ⟨b₁', σb, hbd', sb, hyb, hdb, hcb⟩ := ihb (cs.map Carry.yld) sameG wlg hbd
    obtain ⟨b₂', hbu', sb2⟩ := sb.use hbu fun u hu =>
      hyb u ((qsel_sublist _ _ _).subset hu)
    have sameB : Same b₂ b₂' := by
      refine sb2.toSame (fun x hx => ?_) (fun x hx => hcb x (by rwa [LinSt.use_cls hbu] at hx))
      have h1' := hb1 x hx
      rw [LinSt.use_eq hu] at h1'
      exact hdb x (linGo_defd_mono hg x (hdl2 x (w.sub x (List.mem_filter.mp h1').1)))
    obtain ⟨l₃', hd₃', rl₃⟩ := (show Same ⟨a₁.live, b₂.defd, a₁.cls⟩ ⟨a₁'.live, b₂'.defd, a₁'.cls⟩
      from ⟨ra₁.live, ra₁.cls, sameB.defd⟩).define hd'
    obtain ⟨c', σ, hk', rc, hesc, hdd, hcl⟩ := ihk esc (rl₃.scope (csel (·.ty) (·.out) cs)) ws hk
    refine ⟨c', σ, ?_, rc, hesc, fun x hx => hdd x ?_, hcl⟩
    · simp only [cancelCKeep]
      rw [linGo_whileBit_cont]
      have : linGo l₁ (.whileBit (cancelCKeep keep (b :: (cs.map Carry.exit ++ Prog.reads body ++
          Prog.reads k)) g) b (cancelCKeep keep (cs.map Carry.yld) body) cs .done) =
          some ⟨l₃'.live, l₃'.defd, csel (·.ty) (·.out) cs ++ l₃'.cls⟩ := by
        simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff,
          Option.some.injEq]
        refine ⟨⟨by simpa [r.cls] using hci, hy⟩, a₁', hu', lg₁, ⟨a₂', hd₁', hg'⟩, lx₁, hxu',
          b₂', ⟨b₁', hbd', hbu'⟩, ?_, l₃', hd₃', rfl⟩
        simp only [List.all_eq_true, decide_eq_true_eq]
        refine ⟨by rw [sameG.cls]; exact hgb, fun x hx => by rw [sameG.cls]; exact hex x hx,
          fun x hx => (ra₁.live x).mpr (hx1 x ((sameX.live x).mp hx)),
          fun x hx => (sameX.live x).mpr (hx2 x ((ra₁.live x).mp hx)),
          fun x hx => (ra₁.live x).mpr (hb1 x ((sameB.live x).mp hx)),
          fun x hx => (sameB.live x).mpr (hb2 x ((ra₁.live x).mp hx)),
          fun x hx => by rw [sameB.cls]; exact hyc x hx⟩
      rw [this]
      exact hk'
    · change x ∈ l₃.defd
      rw [LinSt.define_defd hd']
      refine List.mem_append_right _ ?_
      change x ∈ b₂.defd
      rw [LinSt.use_defd hbu]
      exact linGo_defd_mono hbd x (linGo_defd_mono hg x (hdl2 x hx))

/-- **Cancellation in a region keeps the check**: `linGo_cancelCKeep` with no marked
    operation. -/
theorem linGo_cancelCE {O : Type} [DecidableEq O] [OpSig O] [OpTraits O]
    (hsi : ∀ o : O, OpTraits.selfInv o = true →
      ∃ a, OpSig.ins o = List.replicate a .qubit ∧ OpSig.outs o = List.replicate a .qubit)
    (p : Prog O) : ∀ (esc : List ℕ) {l l₁ l' : LinSt}, Same l l₁ → WF l → linGo l p = some l' →
      ∃ l₁' σ, linGo l₁ (cancelCE esc p) = some l₁' ∧ Sim σ l' l₁' ∧ (∀ x ∈ esc, σ x = x) ∧
        (∀ x ∈ l.defd, σ x = x) ∧ ∀ x ∈ l'.cls, σ x.1 = x.1 :=
  linGo_cancelCKeep hsi _ p

/-- **Cancellation keeps linearity**, for an alphabet whose self-inverse operations have only
    qubit operands and results, as many of each. -/
theorem linear_cancelC_of {O : Type} [DecidableEq O] [OpSig O] [OpTraits O]
    (hsi : ∀ o : O, OpTraits.selfInv o = true →
      ∃ a, OpSig.ins o = List.replicate a .qubit ∧ OpSig.outs o = List.replicate a .qubit)
    {p : Prog O} (h : Linear p) : Linear (cancelC p) := by
  obtain ⟨l', hl⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨l₁', σ, h₁, -⟩ := linGo_cancelCE hsi p [] ⟨fun _ => Iff.rfl, rfl, fun _ h => h⟩
    ⟨by simp, by simp, by simp⟩ hl
  simp [Linear, cancelC, h₁]

/-- A self-inverse operation of the value level is a gate, with only qubit operands and
    results. -/
theorem selfInv_replicate_vop (o : VOp) (h : OpTraits.selfInv o = true) :
    ∃ a, OpSig.ins o = List.replicate a .qubit ∧ OpSig.outs o = List.replicate a .qubit := by
  rcases o with ((_ | _ | ⟨a, g⟩ | _ | _ | _) | _) <;> simp_all [OpTraits.selfInv]
  exact ⟨a, rfl, rfl⟩

/-- **Cancellation keeps linearity** of a value-level program. -/
theorem linear_cancelC {p : VProg} (h : Linear p) : Linear (cancelC p) :=
  linear_cancelC_of selfInv_replicate_vop h

end CatCrypt.Quantum.Dialect
