/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPLToQSSA
public import CatCrypt.Quantum.QSSAPeephole
public import CatCrypt.Quantum.QSSAToCircuit

/-!
# Linearity for QuantumSSA

Extrinsic linear-use discipline for `QSProg`, the QuantumSSA IR. The
`QSProg` representation is intrinsically typed but does not bound how often
a variable is referenced; this module defines the use-counting analysis,
the linearity predicate `QSProg.WellLinear`, a decidable Boolean checker
`QSProg.linearCheck`, and the standard metatheory: weakening by a classical
variable, preservation under the substitution used for gate elimination,
preservation under the peephole optimizer, and linearity of the QPL→QSSA
lowering.

## Design

* `QSProg.useCount p i` counts the syntactic references to the free
  variable at De Bruijn index `i`. Under a binder, the body's index `0` is
  the new binding and the body's index `i + 1` is the enclosing index `i`.
  The two arms of an `ifBit` are alternatives, not a sequence, so their
  contribution is the pointwise maximum of the arm counts; the linearity
  predicate separately requires the arms to agree on the count of every
  linear variable (both arms must consume the same linear resources), which
  makes the maximum exact on linear indices.
* `QSProg.WellLinear p` holds when every free variable of linear type (per
  `QTy.isLinear`) is referenced exactly once, every binder introduced
  inside `p` is referenced exactly once in its scope, and the arms of every
  `ifBit` agree on the counts of linear variables. A `QSProg` binder binds
  qubit variables (one for `letQ` and `letInit`, two for `letQ2`) and, for
  `letMeas`, a post-measurement qubit and a classical outcome bit; the binder
  condition applies to the qubit variables. Classical (`bit`, `unit`)
  variables are unrestricted.
* `QSProg.Affine p` is the at-most-once relaxation (no-cloning without the
  obligation to consume).
* The `lowerQPL` lowering returns the variables of all wires, so on any number
  of wires it is strictly linear when every two-qubit gate acts on distinct
  wires (`lowerQPL_wellLinear`), and hence affine (`lowerQPL_affine`). The
  invariant (`lowerAux_bodyLinear_useCount`) is that the wire assignment is
  injective and the lowering references each index once if a wire holds it
  and otherwise not at all.

## Main results

* `QSProg.linearCheck_iff` — the checker decides `WellLinear`
  (with the derived `Decidable` instance).
* `substHere_useCount` / `substHere_bodyLinear` — reference counts and the
  binder discipline under the De Bruijn substitution of `QSSAPeephole`.
* `peepholePass_wellLinear` (and the per-rule lemmas
  `rewriteHH_wellLinear`, `rewriteXX_wellLinear`, `rewriteZZ_wellLinear`,
  `rewriteRzFusion_wellLinear`) — the optimizer preserves linearity.
* `lowerQPL_wellLinear`, `lowerQPL_affine` — linearity of the lowering.
* `QSProg.WellLinear.wk1` — weakening by an unused classical variable.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.QSSAToCircuit (qvarIndex)
open CatCrypt.Quantum.QSSAPeephole
open CatCrypt.Quantum.QPLToQSSA
open CatCrypt.Quantum.QPL (QPL XQPL)

namespace CatCrypt.Quantum.QuantumSSA

/-! ## Section 1: Context lookup and variable indices -/

theorem getD_of_length_le {l : QCtx} {i : ℕ} (h : l.length ≤ i) :
    l.getD i QTy.unit = QTy.unit := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem getD_append_lt (Ξ l : QCtx) {i : ℕ} (h : i < Ξ.length) :
    (Ξ ++ l).getD i QTy.unit = Ξ.getD i QTy.unit := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left h]

theorem getD_append_ge (Ξ l : QCtx) {i : ℕ} (h : Ξ.length ≤ i) :
    (Ξ ++ l).getD i QTy.unit = l.getD (i - Ξ.length) QTy.unit := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right h]

/-- The De Bruijn index of a variable is below the context length. -/
theorem qvarIndex_lt : ∀ {Γ : QCtx} {t : QTy} (v : QVar Γ t), qvarIndex v < Γ.length
  | _, _, .here => by simp [qvarIndex]
  | _, _, .there v => by
      have := qvarIndex_lt v
      simp only [qvarIndex, List.length_cons]
      omega

/-- The context type at a variable's index is the variable's type. -/
theorem getD_qvarIndex : ∀ {Γ : QCtx} {t : QTy} (v : QVar Γ t),
    Γ.getD (qvarIndex v) .unit = t
  | _, _, .here => rfl
  | _, _, .there v => by
      have ih := getD_qvarIndex v
      change (_ :: _).getD (1 + qvarIndex v) QTy.unit = _
      rw [Nat.add_comm 1 (qvarIndex v), List.getD_cons_succ]
      exact ih

/-! ## Section 2: Use counting -/

/-- Number of entries of a variable list at De Bruijn index `i`: the sum over
    the list of the indicator of index `i`. -/
def QVars.useCount {Γ : QCtx} : ∀ {ts : List QTy}, QVars Γ ts → ℕ → ℕ
  | _, .nil, _ => 0
  | _, .cons v vs, i => (if qvarIndex v = i then 1 else 0) + vs.useCount i

/-- A variable map whose indicator at every index is a function `F` of the
    source indicator, with `F` additive and zero at zero, maps the list count
    by `F`. -/
theorem QVars.useCount_map {Γ Δ : QCtx} (f : ∀ t, QVar Γ t → QVar Δ t)
    (F : (ℕ → ℕ) → ℕ → ℕ) (hF0 : ∀ i, F (fun _ => 0) i = 0)
    (hFadd : ∀ g h i, F (fun j => g j + h j) i = F g i + F h i)
    (hf : ∀ t (v : QVar Γ t) i, (if qvarIndex (f t v) = i then 1 else 0)
      = F (fun j => if qvarIndex v = j then 1 else 0) i) :
    ∀ {ts : List QTy} (vs : QVars Γ ts) (i : ℕ),
      (vs.map f).useCount i = F vs.useCount i
  | _, .nil, i => (hF0 i).symm
  | _, .cons v vs, i => by
      have ih := QVars.useCount_map f F hF0 hFadd hf vs i
      simp only [QVars.map, QVars.useCount]
      rw [hFadd, hf, ih]

/-- A variable list has no entry at an index beyond the context length. -/
theorem QVars.useCount_eq_zero_of_ge {Γ : QCtx} {i : ℕ} (h : Γ.length ≤ i) :
    ∀ {ts : List QTy} (vs : QVars Γ ts), vs.useCount i = 0
  | _, .nil => rfl
  | _, .cons v vs => by
      have := qvarIndex_lt v
      simp only [QVars.useCount, QVars.useCount_eq_zero_of_ge h vs]
      rw [ite_eq_right (by omega)]

/-- Number of references to the free variable at De Bruijn index `i`.
    Under each binder the context shifts: the body's index `0` is the new
    binding and the body's index `i + 1` is the enclosing index `i`. The two
    arms of an `ifBit` are alternatives, so their contribution is the
    pointwise maximum of the arm counts; `QSProg.BodyLinear` requires the
    arms to agree on linear indices, making the maximum exact there.
    `letDiscard q` references `q` once and binds nothing; `fail` references
    nothing. -/
def QSProg.useCount : ∀ {Γ : QCtx} {β : QTy}, QSProg Γ β → ℕ → ℕ
  | _, _, .ret v, i => if qvarIndex v = i then 1 else 0
  | _, _, .retN vs, i => vs.useCount i
  | _, _, .letQ _ q body, i =>
      (if qvarIndex q = i then 1 else 0) + body.useCount (i + 1)
  | _, _, .letQ2 _ q₁ q₂ body, i =>
      (if qvarIndex q₁ = i then 1 else 0) + (if qvarIndex q₂ = i then 1 else 0)
        + body.useCount (i + 2)
  | _, _, .letInit _ body, i => body.useCount (i + 1)
  | _, _, .letMeas q body, i =>
      (if qvarIndex q = i then 1 else 0) + body.useCount (i + 2)
  | _, _, .ifBit v kt kf, i =>
      (if qvarIndex v = i then 1 else 0) + max (kt.useCount i) (kf.useCount i)
  | _, _, .fail, _ => 0
  | _, _, .letDiscard q body, i => (if qvarIndex q = i then 1 else 0) + body.useCount i

/-- The type at index `i` of `Γ` is linear. Out-of-range indices default to
    `.unit`, which is classical. -/
def LinearAt (Γ : QCtx) (i : ℕ) : Bool := (Γ.getD i .unit).isLinear

theorem LinearAt_eq_false_of_ge {Γ : QCtx} {i : ℕ} (h : Γ.length ≤ i) :
    LinearAt Γ i = false := by
  unfold LinearAt
  rw [getD_of_length_le h]
  rfl

/-- References beyond the context length do not occur. -/
theorem QSProg.useCount_eq_zero_of_ge :
    ∀ {Γ : QCtx} {β : QTy} (p : QSProg Γ β) {i : ℕ}, Γ.length ≤ i →
      p.useCount i = 0
  | _, _, .ret v, i, h => by
      have := qvarIndex_lt v
      simp only [useCount]
      rw [ite_eq_right (by omega)]
  | _, _, .retN vs, _, h => vs.useCount_eq_zero_of_ge h
  | _, _, .letQ _ q body, i, h => by
      have := qvarIndex_lt q
      have hb := body.useCount_eq_zero_of_ge (i := i + 1)
        (by simpa using Nat.succ_le_succ h)
      simp only [useCount, hb]
      rw [ite_eq_right (by omega)]
  | _, _, .letQ2 _ q₁ q₂ body, i, h => by
      have h1 := qvarIndex_lt q₁
      have h2 := qvarIndex_lt q₂
      have hb := body.useCount_eq_zero_of_ge (i := i + 2)
        (by simp only [List.length_cons]; omega)
      simp only [useCount, hb]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | _, _, .letInit _ body, i, h => by
      have hb := body.useCount_eq_zero_of_ge (i := i + 1)
        (by simpa using Nat.succ_le_succ h)
      simpa [useCount] using hb
  | _, _, .letMeas q body, i, h => by
      have := qvarIndex_lt q
      have hb := body.useCount_eq_zero_of_ge (i := i + 2)
        (by simp only [List.length_cons]; omega)
      simp only [useCount, hb]
      rw [ite_eq_right (by omega)]
  | _, _, .ifBit v kt kf, i, h => by
      have := qvarIndex_lt v
      have ht := kt.useCount_eq_zero_of_ge (i := i) h
      have hf := kf.useCount_eq_zero_of_ge (i := i) h
      simp only [useCount, ht, hf]
      rw [ite_eq_right (by omega)]
      omega
  | _, _, .fail, _, _ => rfl
  | _, _, .letDiscard q body, i, h => by
      have := qvarIndex_lt q
      have hb := body.useCount_eq_zero_of_ge h
      simp only [useCount, hb]
      rw [ite_eq_right (by omega)]

/-! ## Section 3: The linearity predicate -/

/-- Binder-and-branch discipline: every qubit variable bound inside the
    program is referenced exactly once in its scope (the two outputs of
    `letQ2` at body indices `0` and `1`, the post-measurement qubit of
    `letMeas` at body index `0`; the outcome bit of `letMeas` is classical and
    unrestricted), and the two arms of every `ifBit` agree on the reference
    count of every linear variable. The conditions on the free variables of
    the outermost context are stated separately in `QSProg.WellLinear`. -/
def QSProg.BodyLinear : ∀ {Γ : QCtx} {β : QTy}, QSProg Γ β → Prop
  | _, _, .ret _ => True
  | _, _, .retN _ => True
  | _, _, .letQ _ _ body => body.useCount 0 = 1 ∧ body.BodyLinear
  | _, _, .letQ2 _ _ _ body =>
      body.useCount 0 = 1 ∧ body.useCount 1 = 1 ∧ body.BodyLinear
  | _, _, .letInit _ body => body.useCount 0 = 1 ∧ body.BodyLinear
  | _, _, .letMeas _ body => body.useCount 0 = 1 ∧ body.BodyLinear
  | Γ, _, .ifBit _ kt kf =>
      (∀ i, LinearAt Γ i = true → kt.useCount i = kf.useCount i)
        ∧ kt.BodyLinear ∧ kf.BodyLinear
  | _, _, .fail => True
  | _, _, .letDiscard _ body => body.BodyLinear

/-- Linear-use discipline for a program in context `Γ`: every free variable
    of linear type is referenced exactly once, and the binder-and-branch
    discipline `QSProg.BodyLinear` holds inside. Classical (`bit`, `unit`)
    variables are unrestricted. This is the static no-cloning property of
    QSSA [Peduri-Bhat 2021]. -/
def QSProg.WellLinear {Γ : QCtx} {β : QTy} (p : QSProg Γ β) : Prop :=
  p.BodyLinear ∧ ∀ i, LinearAt Γ i = true → p.useCount i = 1

/-! ## Section 4: Decidable checker -/

/-- Boolean form of `QSProg.BodyLinear`. -/
def QSProg.bodyCheck : ∀ {Γ : QCtx} {β : QTy}, QSProg Γ β → Bool
  | _, _, .ret _ => true
  | _, _, .retN _ => true
  | _, _, .letQ _ _ body => (body.useCount 0 == 1) && body.bodyCheck
  | _, _, .letQ2 _ _ _ body =>
      (body.useCount 0 == 1) && (body.useCount 1 == 1) && body.bodyCheck
  | _, _, .letInit _ body => (body.useCount 0 == 1) && body.bodyCheck
  | _, _, .letMeas _ body => (body.useCount 0 == 1) && body.bodyCheck
  | Γ, _, .ifBit _ kt kf =>
      ((List.range Γ.length).all fun i =>
          !LinearAt Γ i || (kt.useCount i == kf.useCount i))
        && kt.bodyCheck && kf.bodyCheck
  | _, _, .fail => true
  | _, _, .letDiscard _ body => body.bodyCheck

/-- Boolean linearity checker; `QSProg.linearCheck_iff` proves it decides
    `QSProg.WellLinear`. -/
def QSProg.linearCheck {Γ : QCtx} {β : QTy} (p : QSProg Γ β) : Bool :=
  p.bodyCheck
    && (List.range Γ.length).all fun i => !LinearAt Γ i || (p.useCount i == 1)

/-- A guarded `List.range`-bounded `all` is the unbounded guarded universal:
    out-of-range indices are classical, so the guard is false there. -/
theorem all_range_linear_iff (Γ : QCtx) (g : ℕ → Bool) :
    ((List.range Γ.length).all fun i => !LinearAt Γ i || g i) = true ↔
      ∀ i, LinearAt Γ i = true → g i = true := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h i hi
    rcases Nat.lt_or_ge i Γ.length with hlt | hge
    · rcases h i hlt with h' | h'
      · simp [hi] at h'
      · exact h'
    · simp [LinearAt_eq_false_of_ge hge] at hi
  · intro h i _
    cases hLin : LinearAt Γ i with
    | false => exact Or.inl rfl
    | true => exact Or.inr (h i hLin)

theorem QSProg.bodyCheck_iff : ∀ {Γ : QCtx} {β : QTy} (p : QSProg Γ β),
    p.bodyCheck = true ↔ p.BodyLinear
  | _, _, .ret _ => by simp [bodyCheck, BodyLinear]
  | _, _, .retN _ => by simp [bodyCheck, BodyLinear]
  | _, _, .letQ _ _ body => by
      simp [bodyCheck, BodyLinear, bodyCheck_iff body]
  | _, _, .letQ2 _ _ _ body => by
      simp [bodyCheck, BodyLinear, bodyCheck_iff body, and_assoc]
  | _, _, .letInit _ body => by
      simp [bodyCheck, BodyLinear, bodyCheck_iff body]
  | _, _, .letMeas _ body => by
      simp [bodyCheck, BodyLinear, bodyCheck_iff body]
  | Γ, _, .ifBit v kt kf => by
      simp only [bodyCheck, Bool.and_eq_true, bodyCheck_iff kt, bodyCheck_iff kf,
        BodyLinear, all_range_linear_iff Γ (fun i => kt.useCount i == kf.useCount i)]
      constructor
      · rintro ⟨⟨hall, hkt⟩, hkf⟩
        exact ⟨fun i hi => by simpa using hall i hi, hkt, hkf⟩
      · rintro ⟨hall, hkt, hkf⟩
        exact ⟨⟨fun i hi => by simp [hall i hi], hkt⟩, hkf⟩
  | _, _, .fail => by simp [bodyCheck, BodyLinear]
  | _, _, .letDiscard _ body => by simp [bodyCheck, BodyLinear, bodyCheck_iff body]

/-- Soundness and completeness of the checker: `linearCheck` decides
    `WellLinear`. -/
theorem QSProg.linearCheck_iff {Γ : QCtx} {β : QTy} (p : QSProg Γ β) :
    p.linearCheck = true ↔ p.WellLinear := by
  unfold linearCheck WellLinear
  rw [Bool.and_eq_true, bodyCheck_iff,
    all_range_linear_iff Γ (fun i => p.useCount i == 1)]
  constructor
  · rintro ⟨hb, hall⟩
    exact ⟨hb, fun i hi => by simpa using hall i hi⟩
  · rintro ⟨hb, hall⟩
    exact ⟨hb, fun i hi => by simp [hall i hi]⟩

instance {Γ : QCtx} {β : QTy} (p : QSProg Γ β) : Decidable p.WellLinear :=
  decidable_of_iff (p.linearCheck = true) p.linearCheck_iff

/-! ## Section 5: Index-preserving renamings -/

theorem qvarIndex_extendRename {Γ Δ : QCtx} {s : QTy}
    (f : ∀ t, QVar Γ t → QVar Δ t)
    (hf : ∀ t (v : QVar Γ t), qvarIndex (f t v) = qvarIndex v) :
    ∀ t (v : QVar (s :: Γ) t), qvarIndex (extendRename f t v) = qvarIndex v := by
  intro t v
  cases v with
  | here => rfl
  | there v => simp [extendRename, qvarIndex, hf]

/-- A renaming that preserves De Bruijn indices preserves reference counts. -/
theorem QSProg.useCount_renameProg_of_idx :
    ∀ {Γ : QCtx} {β : QTy} (p : QSProg Γ β) {Δ : QCtx}
      (f : ∀ t, QVar Γ t → QVar Δ t),
      (∀ t (v : QVar Γ t), qvarIndex (f t v) = qvarIndex v) →
      ∀ i, (renameProg f p).useCount i = p.useCount i
  | _, _, .ret v, _, f, hf, i => by simp [renameProg, useCount, hf]
  | _, _, .retN vs, _, f, hf, i => by
      simp only [renameProg, useCount]
      exact vs.useCount_map f id (fun _ => rfl) (fun _ _ _ => rfl)
        (fun t v i => by simp [hf]) i
  | _, _, .letQ _ q body, _, f, hf, i => by
      have hb := body.useCount_renameProg_of_idx (extendRename f)
        (qvarIndex_extendRename f hf) (i + 1)
      simp [renameProg, useCount, hf, hb]
  | _, _, .letQ2 _ q₁ q₂ body, _, f, hf, i => by
      have hb := body.useCount_renameProg_of_idx (extendRename (extendRename f))
        (qvarIndex_extendRename _ (qvarIndex_extendRename f hf)) (i + 2)
      simp [renameProg, useCount, hf, hb]
  | _, _, .letInit _ body, _, f, hf, i => by
      have hb := body.useCount_renameProg_of_idx (extendRename f)
        (qvarIndex_extendRename f hf) (i + 1)
      simp [renameProg, useCount, hb]
  | _, _, .letMeas q body, _, f, hf, i => by
      have hb := body.useCount_renameProg_of_idx (extendRename (extendRename f))
        (qvarIndex_extendRename _ (qvarIndex_extendRename f hf)) (i + 2)
      simp [renameProg, useCount, hf, hb]
  | _, _, .ifBit v kt kf, _, f, hf, i => by
      have ht := kt.useCount_renameProg_of_idx f hf i
      have hff := kf.useCount_renameProg_of_idx f hf i
      simp [renameProg, useCount, hf, ht, hff]
  | _, _, .fail, _, _, _, _ => rfl
  | _, _, .letDiscard q body, _, f, hf, i => by
      have hb := body.useCount_renameProg_of_idx f hf i
      simp [renameProg, useCount, hf, hb]

/-! ## Section 6: Substitution (context surgery) -/

/-- Variable renaming that removes the binding at depth `Ξ.length`:
    references to it are redirected to `target` (an enclosing-context
    variable, shifted by `Ξ.length`), and deeper references shift down by
    one. `liftSubstVar target []` is the renaming underlying
    `QSSAPeephole.substHere`. -/
def liftSubstVar {Γ : QCtx} (target : QVar Γ .qubit) :
    ∀ (Ξ : QCtx) (t : QTy), QVar (Ξ ++ .qubit :: Γ) t → QVar (Ξ ++ Γ) t
  | [], _, v => lowerVar v target
  | _ :: _, _, .here => .here
  | _ :: Ξ, _, .there v => .there (liftSubstVar target Ξ _ v)

theorem extendRename_liftSubstVar {Γ : QCtx} (target : QVar Γ .qubit)
    (Ξ : QCtx) (s : QTy) :
    (extendRename (s := s) (liftSubstVar target Ξ)) = liftSubstVar target (s :: Ξ) := by
  funext t v
  cases v <;> rfl

theorem qvarIndex_liftSubstVar {Γ : QCtx} (target : QVar Γ .qubit) :
    ∀ (Ξ : QCtx) {t : QTy} (v : QVar (Ξ ++ .qubit :: Γ) t),
      qvarIndex (liftSubstVar target Ξ t v) =
        if qvarIndex v < Ξ.length then qvarIndex v
        else if qvarIndex v = Ξ.length then Ξ.length + qvarIndex target
        else qvarIndex v - 1
  | [], _, v => by
      cases v with
      | here => simp [liftSubstVar, lowerVar, qvarIndex]
      | there w => simp [liftSubstVar, lowerVar, qvarIndex]
  | s :: Ξ, _, .here => by simp [liftSubstVar, qvarIndex]
  | s :: Ξ, _, .there v => by
      have := qvarIndex_liftSubstVar target Ξ v
      simp only [liftSubstVar, qvarIndex, this, List.length_cons]
      change (1 + if qvarIndex v < Ξ.length then qvarIndex v
          else if qvarIndex v = Ξ.length then Ξ.length + qvarIndex target
          else qvarIndex v - 1) =
        if 1 + qvarIndex v < Ξ.length + 1 then 1 + qvarIndex v
        else if 1 + qvarIndex v = Ξ.length + 1 then Ξ.length + 1 + qvarIndex target
        else 1 + qvarIndex v - 1
      split_ifs <;> omega

/-- Reference count after removing the binding at depth `k` and redirecting
    it to the enclosing index `d`: counts below `k` are unchanged, the count
    at `k + d` absorbs the count of the removed binding, and deeper counts
    shift down. -/
def substCount (uc : ℕ → ℕ) (k d i : ℕ) : ℕ :=
  if i < k then uc i else (if i = k + d then uc k else 0) + uc (i + 1)

theorem substCount_add (f g : ℕ → ℕ) (k d i : ℕ) :
    substCount (fun j => f j + g j) k d i
      = substCount f k d i + substCount g k d i := by
  simp only [substCount]
  split_ifs <;> omega

theorem substCount_comp_succ (f : ℕ → ℕ) (k d i : ℕ) :
    substCount (fun j => f (j + 1)) k d i = substCount f (k + 1) d (i + 1) := by
  simp only [substCount]
  split_ifs <;> omega

theorem substCount_comp_succ_succ (f : ℕ → ℕ) (k d i : ℕ) :
    substCount (fun j => f (j + 2)) k d i = substCount f (k + 1 + 1) d (i + 2) :=
  (substCount_comp_succ (fun j => f (j + 1)) k d i).trans
    (substCount_comp_succ f (k + 1) d (i + 1))

/-- `substCount` distributes over pointwise `max` when the two counts agree
    at the two merged indices (the removed binding and its target). -/
theorem substCount_max (f g : ℕ → ℕ) (k d i : ℕ)
    (hk : f k = g k) (hd : f (k + d + 1) = g (k + d + 1)) :
    substCount (fun j => max (f j) (g j)) k d i
      = max (substCount f k d i) (substCount g k d i) := by
  simp only [substCount]
  split_ifs with h1 h2
  · rfl
  · subst h2
    omega
  · omega

theorem substCount_indicator {Γ : QCtx} (target : QVar Γ .qubit) (Ξ : QCtx)
    {t : QTy} (v : QVar (Ξ ++ .qubit :: Γ) t) (i : ℕ) :
    (if qvarIndex (liftSubstVar target Ξ t v) = i then 1 else 0) =
      substCount (fun j => if qvarIndex v = j then 1 else 0)
        Ξ.length (qvarIndex target) i := by
  have hv := qvarIndex_liftSubstVar target Ξ v
  simp only [substCount, hv]
  split_ifs <;> omega

/-! ### Linear positions around the removed binding -/

theorem LinearAt_append_lt {Ξ : QCtx} (l : QCtx) {i : ℕ} (h : i < Ξ.length) :
    LinearAt (Ξ ++ l) i = LinearAt Ξ i := by
  unfold LinearAt
  rw [getD_append_lt Ξ l h]

theorem LinearAt_append_qubit (Ξ Γ : QCtx) :
    LinearAt (Ξ ++ .qubit :: Γ) Ξ.length = true := by
  unfold LinearAt
  rw [getD_append_ge Ξ _ (Nat.le_refl _), Nat.sub_self]
  rfl

theorem LinearAt_append_target (Ξ : QCtx) {Γ : QCtx} (target : QVar Γ .qubit) :
    LinearAt (Ξ ++ .qubit :: Γ) (Ξ.length + qvarIndex target + 1) = true := by
  unfold LinearAt
  rw [getD_append_ge Ξ _ (by omega),
    (by omega : Ξ.length + qvarIndex target + 1 - Ξ.length = qvarIndex target + 1),
    List.getD_cons_succ, getD_qvarIndex target]
  rfl

theorem LinearAt_append_shift {Ξ Γ : QCtx} {i : ℕ} (h : Ξ.length ≤ i) :
    LinearAt (Ξ ++ Γ) i = LinearAt (Ξ ++ .qubit :: Γ) (i + 1) := by
  unfold LinearAt
  rw [getD_append_ge Ξ Γ h, getD_append_ge Ξ _ (by omega),
    (by omega : i + 1 - Ξ.length = (i - Ξ.length) + 1), List.getD_cons_succ]

/-! ### Counts and discipline under the substitution renaming -/

/-- Reference counts under the binding-removal renaming, at every depth.
    The `BodyLinear` hypothesis supplies the branch agreement that makes the
    `ifBit` maximum distribute over the merge. -/
theorem QSProg.useCount_renameProg_liftSubstVar {Γ : QCtx} (target : QVar Γ .qubit) :
    ∀ {β : QTy} (Ξ : QCtx) (p : QSProg (Ξ ++ .qubit :: Γ) β), p.BodyLinear →
      ∀ i, (renameProg (liftSubstVar target Ξ) p).useCount i =
        substCount p.useCount Ξ.length (qvarIndex target) i
  | _, Ξ, .ret v, _, i => by
      have hq := substCount_indicator target Ξ v i
      simp only [renameProg, useCount]
      rw [hq]
  | _, Ξ, .retN vs, _, i => by
      simp only [renameProg, useCount]
      exact vs.useCount_map _ (fun g => substCount g Ξ.length (qvarIndex target))
        (fun _ => by simp [substCount]) (fun g h j => substCount_add g h _ _ j)
        (fun _ v j => substCount_indicator target Ξ v j) i
  | _, Ξ, .letQ op q body, h, i => by
      have hb := useCount_renameProg_liftSubstVar target (.qubit :: Ξ) body h.2 (i + 1)
      have hb' : (renameProg (extendRename (liftSubstVar target Ξ)) body).useCount (i + 1)
          = substCount body.useCount (Ξ.length + 1) (qvarIndex target) (i + 1) := by
        rw [extendRename_liftSubstVar]
        exact hb
      have hq := substCount_indicator target Ξ q i
      have hcomp := substCount_comp_succ body.useCount Ξ.length (qvarIndex target) i
      have hadd := substCount_add (fun j => if qvarIndex q = j then 1 else 0)
        (fun j => body.useCount (j + 1)) Ξ.length (qvarIndex target) i
      simp only [renameProg, useCount]
      rw [hq, hb', hadd, hcomp]
  | _, Ξ, .letQ2 op q₁ q₂ body, h, i => by
      have hb := useCount_renameProg_liftSubstVar target
        (.qubit :: .qubit :: Ξ) body h.2.2 (i + 2)
      have hb' : (renameProg (extendRename (extendRename (liftSubstVar target Ξ))) body).useCount
            (i + 2)
          = substCount body.useCount (Ξ.length + 1 + 1) (qvarIndex target) (i + 2) := by
        rw [extendRename_liftSubstVar, extendRename_liftSubstVar]
        exact hb
      have hq1 := substCount_indicator target Ξ q₁ i
      have hq2 := substCount_indicator target Ξ q₂ i
      have hcomp := substCount_comp_succ_succ body.useCount Ξ.length (qvarIndex target) i
      have haddInner := substCount_add (fun j => if qvarIndex q₁ = j then 1 else 0)
        (fun j => if qvarIndex q₂ = j then 1 else 0) Ξ.length (qvarIndex target) i
      have haddOuter := substCount_add
        (fun j => (if qvarIndex q₁ = j then 1 else 0) + (if qvarIndex q₂ = j then 1 else 0))
        (fun j => body.useCount (j + 2)) Ξ.length (qvarIndex target) i
      simp only [renameProg, useCount]
      rw [hq1, hq2, hb', haddOuter, haddInner, hcomp]
  | _, Ξ, .letInit op body, h, i => by
      have hb := useCount_renameProg_liftSubstVar target (.qubit :: Ξ) body h.2 (i + 1)
      have hb' : (renameProg (extendRename (liftSubstVar target Ξ)) body).useCount (i + 1)
          = substCount body.useCount (Ξ.length + 1) (qvarIndex target) (i + 1) := by
        rw [extendRename_liftSubstVar]
        exact hb
      have hcomp := substCount_comp_succ body.useCount Ξ.length (qvarIndex target) i
      simp only [renameProg, useCount]
      rw [hb', hcomp]
  | _, Ξ, .letMeas q body, h, i => by
      have hb := useCount_renameProg_liftSubstVar target
        (.qubit :: .bit :: Ξ) body h.2 (i + 2)
      have hb' : (renameProg (extendRename (extendRename (liftSubstVar target Ξ))) body).useCount
            (i + 2)
          = substCount body.useCount (Ξ.length + 1 + 1) (qvarIndex target) (i + 2) := by
        rw [extendRename_liftSubstVar, extendRename_liftSubstVar]
        exact hb
      have hq := substCount_indicator target Ξ q i
      have hcomp := substCount_comp_succ_succ body.useCount Ξ.length (qvarIndex target) i
      have hadd := substCount_add (fun j => if qvarIndex q = j then 1 else 0)
        (fun j => body.useCount (j + 2)) Ξ.length (qvarIndex target) i
      simp only [renameProg, useCount]
      rw [hq, hb', hadd, hcomp]
  | _, Ξ, .ifBit v kt kf, h, i => by
      have ht := useCount_renameProg_liftSubstVar target Ξ kt h.2.1 i
      have hf := useCount_renameProg_liftSubstVar target Ξ kf h.2.2 i
      have hk : kt.useCount Ξ.length = kf.useCount Ξ.length :=
        h.1 _ (LinearAt_append_qubit Ξ Γ)
      have hd : kt.useCount (Ξ.length + qvarIndex target + 1)
          = kf.useCount (Ξ.length + qvarIndex target + 1) :=
        h.1 _ (LinearAt_append_target Ξ target)
      have hq := substCount_indicator target Ξ v i
      have hmax := substCount_max kt.useCount kf.useCount
        Ξ.length (qvarIndex target) i hk hd
      have hadd := substCount_add (fun j => if qvarIndex v = j then 1 else 0)
        (fun j => max (kt.useCount j) (kf.useCount j)) Ξ.length (qvarIndex target) i
      simp only [renameProg, useCount]
      rw [hq, ht, hf, hadd, hmax]
  | _, _, .fail, _, i => by simp [renameProg, useCount, substCount]
  | _, Ξ, .letDiscard q body, h, i => by
      have hb := useCount_renameProg_liftSubstVar target Ξ body h i
      have hq := substCount_indicator target Ξ q i
      have hadd := substCount_add (fun j => if qvarIndex q = j then 1 else 0)
        body.useCount Ξ.length (qvarIndex target) i
      simp only [renameProg, useCount]
      rw [hq, hb, hadd]
  termination_by _ Ξ p _ _ => sizeOf p
  decreasing_by
    all_goals
      simp only [QSProg.letQ.sizeOf_spec, QSProg.letQ2.sizeOf_spec,
        QSProg.letInit.sizeOf_spec, QSProg.letMeas.sizeOf_spec, QSProg.ifBit.sizeOf_spec,
        QSProg.letDiscard.sizeOf_spec]
      omega

/-- The binder-and-branch discipline is preserved by the binding-removal
    renaming, at every depth. -/
theorem QSProg.bodyLinear_renameProg_liftSubstVar {Γ : QCtx} (target : QVar Γ .qubit) :
    ∀ {β : QTy} (Ξ : QCtx) (p : QSProg (Ξ ++ .qubit :: Γ) β), p.BodyLinear →
      (renameProg (liftSubstVar target Ξ) p).BodyLinear
  | _, _, .ret _, _ => trivial
  | _, _, .retN _, _ => trivial
  | _, Ξ, .letQ op q body, h => by
      have hc := useCount_renameProg_liftSubstVar target (.qubit :: Ξ) body h.2 0
      refine ⟨?_, ?_⟩
      · show (renameProg (extendRename (liftSubstVar target Ξ)) body).useCount 0 = 1
        rw [extendRename_liftSubstVar]
        refine Eq.trans hc ?_
        have h0 : (0 : ℕ) < (QTy.qubit :: Ξ).length := by simp
        simp only [substCount, ite_eq_left h0]
        exact h.1
      · show (renameProg (extendRename (liftSubstVar target Ξ)) body).BodyLinear
        rw [extendRename_liftSubstVar]
        exact bodyLinear_renameProg_liftSubstVar target (.qubit :: Ξ) body h.2
  | _, Ξ, .letQ2 op q₁ q₂ body, h => by
      have hc0 := useCount_renameProg_liftSubstVar target
        (.qubit :: .qubit :: Ξ) body h.2.2 0
      have hc1 := useCount_renameProg_liftSubstVar target
        (.qubit :: .qubit :: Ξ) body h.2.2 1
      have h0 : (0 : ℕ) < (QTy.qubit :: QTy.qubit :: Ξ).length := by simp
      have h1 : (1 : ℕ) < (QTy.qubit :: QTy.qubit :: Ξ).length := by simp
      change (renameProg (extendRename (extendRename (liftSubstVar target Ξ))) body).useCount 0
          = 1 ∧ (renameProg (extendRename (extendRename (liftSubstVar target Ξ))) body).useCount 1
          = 1 ∧ (renameProg (extendRename (extendRename (liftSubstVar target Ξ))) body).BodyLinear
      rw [extendRename_liftSubstVar, extendRename_liftSubstVar]
      refine ⟨hc0.trans ?_, hc1.trans ?_,
        bodyLinear_renameProg_liftSubstVar target (.qubit :: .qubit :: Ξ) body h.2.2⟩
      · simp only [substCount, ite_eq_left h0]
        exact h.1
      · simp only [substCount, ite_eq_left h1]
        exact h.2.1
  | _, Ξ, .letInit op body, h => by
      have hc := useCount_renameProg_liftSubstVar target (.qubit :: Ξ) body h.2 0
      refine ⟨?_, ?_⟩
      · show (renameProg (extendRename (liftSubstVar target Ξ)) body).useCount 0 = 1
        rw [extendRename_liftSubstVar]
        refine Eq.trans hc ?_
        have h0 : (0 : ℕ) < (QTy.qubit :: Ξ).length := by simp
        simp only [substCount, ite_eq_left h0]
        exact h.1
      · show (renameProg (extendRename (liftSubstVar target Ξ)) body).BodyLinear
        rw [extendRename_liftSubstVar]
        exact bodyLinear_renameProg_liftSubstVar target (.qubit :: Ξ) body h.2
  | _, Ξ, .letMeas q body, h => by
      have hc := useCount_renameProg_liftSubstVar target
        (.qubit :: .bit :: Ξ) body h.2 0
      have h0 : (0 : ℕ) < (QTy.qubit :: QTy.bit :: Ξ).length := by simp
      change (renameProg (extendRename (extendRename (liftSubstVar target Ξ))) body).useCount 0
          = 1 ∧ (renameProg (extendRename (extendRename (liftSubstVar target Ξ))) body).BodyLinear
      rw [extendRename_liftSubstVar, extendRename_liftSubstVar]
      refine ⟨hc.trans ?_,
        bodyLinear_renameProg_liftSubstVar target (.qubit :: .bit :: Ξ) body h.2⟩
      simp only [substCount, ite_eq_left h0]
      exact h.1
  | _, Ξ, .ifBit v kt kf, h => by
      refine ⟨?_, bodyLinear_renameProg_liftSubstVar target Ξ kt h.2.1,
        bodyLinear_renameProg_liftSubstVar target Ξ kf h.2.2⟩
      intro i hi
      rw [useCount_renameProg_liftSubstVar target Ξ kt h.2.1 i,
        useCount_renameProg_liftSubstVar target Ξ kf h.2.2 i]
      simp only [substCount]
      split_ifs with h1 h2
      · refine h.1 i ?_
        rw [LinearAt_append_lt _ h1] at hi
        rw [LinearAt_append_lt _ h1]
        exact hi
      · have hk : kt.useCount Ξ.length = kf.useCount Ξ.length :=
          h.1 _ (LinearAt_append_qubit Ξ Γ)
        have hs : kt.useCount (i + 1) = kf.useCount (i + 1) :=
          h.1 _ (by rw [← LinearAt_append_shift (by omega : Ξ.length ≤ i)]; exact hi)
        omega
      · have hs : kt.useCount (i + 1) = kf.useCount (i + 1) :=
          h.1 _ (by rw [← LinearAt_append_shift (by omega : Ξ.length ≤ i)]; exact hi)
        omega
  | _, _, .fail, _ => trivial
  | _, Ξ, .letDiscard q body, h => bodyLinear_renameProg_liftSubstVar target Ξ body h
  termination_by _ Ξ p _ => sizeOf p
  decreasing_by
    all_goals
      simp only [QSProg.letQ.sizeOf_spec, QSProg.letQ2.sizeOf_spec,
        QSProg.letInit.sizeOf_spec, QSProg.letMeas.sizeOf_spec, QSProg.ifBit.sizeOf_spec,
        QSProg.letDiscard.sizeOf_spec]
      omega

/-! ### `substHere` corollaries -/

theorem substHere_eq {Γ : QCtx} {β : QTy} (p : QSProg (.qubit :: Γ) β)
    (target : QVar Γ .qubit) :
    substHere p target = renameProg (liftSubstVar target []) p := by
  have hfun : (fun t (v : QVar (.qubit :: Γ) t) => lowerVar v target)
      = liftSubstVar target [] := by
    funext t v
    rfl
  change renameProg (fun _ v => lowerVar v target) p = _
  rw [hfun]

/-- Reference counts under `substHere`: the count of the removed binding is
    absorbed at the target's index, and all other counts shift down. -/
theorem substHere_useCount {Γ : QCtx} {β : QTy} (p : QSProg (.qubit :: Γ) β)
    (target : QVar Γ .qubit) (h : p.BodyLinear) (i : ℕ) :
    (substHere p target).useCount i =
      (if qvarIndex target = i then p.useCount 0 else 0) + p.useCount (i + 1) := by
  rw [substHere_eq]
  refine Eq.trans (p.useCount_renameProg_liftSubstVar target [] h i) ?_
  simp [substCount, eq_comm]

theorem substHere_bodyLinear {Γ : QCtx} {β : QTy} {p : QSProg (.qubit :: Γ) β}
    {target : QVar Γ .qubit} (h : p.BodyLinear) :
    (substHere p target).BodyLinear := by
  rw [substHere_eq]
  exact QSProg.bodyLinear_renameProg_liftSubstVar target [] p h

/-! ## Section 7: Peephole rewrites preserve linearity -/

/-- The H∘H rewrite preserves the binder discipline and the reference counts
    of the free variables. -/
theorem rewriteHH_bodyLinear_useCount {Γ : QCtx} {β : QTy} (p : QSProg Γ β)
    (h : p.BodyLinear) :
    (rewriteHH p).BodyLinear ∧ ∀ i, (rewriteHH p).useCount i = p.useCount i := by
  revert h
  unfold rewriteHH
  split
  · rename_i q body
    intro h
    have hb0 : body.useCount 0 = 1 := h.2.1
    have hbl : body.BodyLinear := h.2.2
    have hb1 : body.useCount 1 = 0 := by
      have h1 := h.1
      simp [QSProg.useCount, qvarIndex] at h1
      omega
    have hs : (substHere body .here).BodyLinear := substHere_bodyLinear hbl
    refine ⟨substHere_bodyLinear hs, fun i => ?_⟩
    simp only [substHere_useCount _ q hs, substHere_useCount body .here hbl,
      QSProg.useCount, qvarIndex, Nat.zero_add, hb0, hb1]
    split_ifs <;> omega
  · intro h
    exact ⟨h, fun _ => rfl⟩

/-- The X∘X rewrite preserves the binder discipline and the reference counts
    of the free variables. -/
theorem rewriteXX_bodyLinear_useCount {Γ : QCtx} {β : QTy} (p : QSProg Γ β)
    (h : p.BodyLinear) :
    (rewriteXX p).BodyLinear ∧ ∀ i, (rewriteXX p).useCount i = p.useCount i := by
  revert h
  unfold rewriteXX
  split
  · rename_i q body
    intro h
    have hb0 : body.useCount 0 = 1 := h.2.1
    have hbl : body.BodyLinear := h.2.2
    have hb1 : body.useCount 1 = 0 := by
      have h1 := h.1
      simp [QSProg.useCount, qvarIndex] at h1
      omega
    have hs : (substHere body .here).BodyLinear := substHere_bodyLinear hbl
    refine ⟨substHere_bodyLinear hs, fun i => ?_⟩
    simp only [substHere_useCount _ q hs, substHere_useCount body .here hbl,
      QSProg.useCount, qvarIndex, Nat.zero_add, hb0, hb1]
    split_ifs <;> omega
  · intro h
    exact ⟨h, fun _ => rfl⟩

/-- The Z∘Z rewrite preserves the binder discipline and the reference counts
    of the free variables. -/
theorem rewriteZZ_bodyLinear_useCount {Γ : QCtx} {β : QTy} (p : QSProg Γ β)
    (h : p.BodyLinear) :
    (rewriteZZ p).BodyLinear ∧ ∀ i, (rewriteZZ p).useCount i = p.useCount i := by
  revert h
  unfold rewriteZZ
  split
  · rename_i q body
    intro h
    have hb0 : body.useCount 0 = 1 := h.2.1
    have hbl : body.BodyLinear := h.2.2
    have hb1 : body.useCount 1 = 0 := by
      have h1 := h.1
      simp [QSProg.useCount, qvarIndex] at h1
      omega
    have hs : (substHere body .here).BodyLinear := substHere_bodyLinear hbl
    refine ⟨substHere_bodyLinear hs, fun i => ?_⟩
    simp only [substHere_useCount _ q hs, substHere_useCount body .here hbl,
      QSProg.useCount, qvarIndex, Nat.zero_add, hb0, hb1]
    split_ifs <;> omega
  · intro h
    exact ⟨h, fun _ => rfl⟩

/-- The Rz-fusion rewrite preserves the binder discipline and the reference
    counts of the free variables. -/
theorem rewriteRzFusion_bodyLinear_useCount {Γ : QCtx} {β : QTy} (p : QSProg Γ β)
    (h : p.BodyLinear) :
    (rewriteRzFusion p).BodyLinear
      ∧ ∀ i, (rewriteRzFusion p).useCount i = p.useCount i := by
  revert h
  unfold rewriteRzFusion
  split
  · rename_i q body
    intro h
    have hb0 : body.useCount 0 = 1 := h.2.1
    have hbl : body.BodyLinear := h.2.2
    have hb1 : body.useCount 1 = 0 := by
      have h1 := h.1
      simp [QSProg.useCount, qvarIndex] at h1
      omega
    refine ⟨⟨?_, substHere_bodyLinear hbl⟩, fun i => ?_⟩
    · rw [substHere_useCount body .here hbl]
      simp [qvarIndex, hb0, hb1]
    · simp only [substHere_useCount body .here hbl, QSProg.useCount, qvarIndex, hb0]
      split_ifs <;> omega
  · intro h
    exact ⟨h, fun _ => rfl⟩

/-- The combined peephole pass preserves the binder discipline and the
    reference counts of all free variables. -/
theorem peepholePass_bodyLinear_useCount :
    ∀ {Γ : QCtx} {β : QTy} (p : QSProg Γ β), p.BodyLinear →
      (peepholePass p).BodyLinear
        ∧ ∀ i, (peepholePass p).useCount i = p.useCount i
  | _, _, .ret v, h => ⟨h, fun _ => rfl⟩
  | _, _, .retN _, h => ⟨h, fun _ => rfl⟩
  | _, _, .letQ op q body, h => by
      obtain ⟨hb', hc'⟩ := peepholePass_bodyLinear_useCount body h.2
      have hprog : (QSProg.letQ op q (peepholePass body)).BodyLinear :=
        ⟨(hc' 0).trans h.1, hb'⟩
      obtain ⟨hr, hrc⟩ :=
        rewriteHH_bodyLinear_useCount (QSProg.letQ op q (peepholePass body)) hprog
      constructor
      · change (rewriteHH (QSProg.letQ op q (peepholePass body))).BodyLinear
        exact hr
      · intro i
        change (rewriteHH (QSProg.letQ op q (peepholePass body))).useCount i
            = (QSProg.letQ op q body).useCount i
        rw [hrc i]
        simp only [QSProg.useCount, hc']
  | _, _, .letQ2 op q₁ q₂ body, h => by
      obtain ⟨hb', hc'⟩ := peepholePass_bodyLinear_useCount body h.2.2
      exact ⟨⟨(hc' 0).trans h.1, (hc' 1).trans h.2.1, hb'⟩,
        fun i => by simp only [peepholePass, QSProg.useCount, hc']⟩
  | _, _, .letInit op body, h => by
      obtain ⟨hb', hc'⟩ := peepholePass_bodyLinear_useCount body h.2
      exact ⟨⟨(hc' 0).trans h.1, hb'⟩,
        fun i => by simp only [peepholePass, QSProg.useCount, hc']⟩
  | _, _, .letMeas q body, h => by
      obtain ⟨hb', hc'⟩ := peepholePass_bodyLinear_useCount body h.2
      exact ⟨⟨(hc' 0).trans h.1, hb'⟩,
        fun i => by simp only [peepholePass, QSProg.useCount, hc']⟩
  | _, _, .ifBit v kt kf, h => by
      obtain ⟨hbt, hct⟩ := peepholePass_bodyLinear_useCount kt h.2.1
      obtain ⟨hbf, hcf⟩ := peepholePass_bodyLinear_useCount kf h.2.2
      exact ⟨⟨fun i hi => by rw [hct i, hcf i]; exact h.1 i hi, hbt, hbf⟩,
        fun i => by simp only [peepholePass, QSProg.useCount, hct, hcf]⟩
  | _, _, .fail, h => ⟨h, fun _ => rfl⟩
  | _, _, .letDiscard q body, h => by
      obtain ⟨hb', hc'⟩ := peepholePass_bodyLinear_useCount body h
      exact ⟨hb', fun i => by simp only [peepholePass, QSProg.useCount, hc']⟩

theorem rewriteHH_wellLinear {Γ : QCtx} {β : QTy} {p : QSProg Γ β}
    (h : p.WellLinear) : (rewriteHH p).WellLinear :=
  let ⟨hb, hc⟩ := rewriteHH_bodyLinear_useCount p h.1
  ⟨hb, fun i hi => by rw [hc i]; exact h.2 i hi⟩

theorem rewriteXX_wellLinear {Γ : QCtx} {β : QTy} {p : QSProg Γ β}
    (h : p.WellLinear) : (rewriteXX p).WellLinear :=
  let ⟨hb, hc⟩ := rewriteXX_bodyLinear_useCount p h.1
  ⟨hb, fun i hi => by rw [hc i]; exact h.2 i hi⟩

theorem rewriteZZ_wellLinear {Γ : QCtx} {β : QTy} {p : QSProg Γ β}
    (h : p.WellLinear) : (rewriteZZ p).WellLinear :=
  let ⟨hb, hc⟩ := rewriteZZ_bodyLinear_useCount p h.1
  ⟨hb, fun i hi => by rw [hc i]; exact h.2 i hi⟩

theorem rewriteRzFusion_wellLinear {Γ : QCtx} {β : QTy} {p : QSProg Γ β}
    (h : p.WellLinear) : (rewriteRzFusion p).WellLinear :=
  let ⟨hb, hc⟩ := rewriteRzFusion_bodyLinear_useCount p h.1
  ⟨hb, fun i hi => by rw [hc i]; exact h.2 i hi⟩

/-- The peephole optimizer preserves the linear-use discipline. -/
theorem peepholePass_wellLinear {Γ : QCtx} {β : QTy} {p : QSProg Γ β}
    (h : p.WellLinear) : (peepholePass p).WellLinear :=
  let ⟨hb, hc⟩ := peepholePass_bodyLinear_useCount p h.1
  ⟨hb, fun i hi => by rw [hc i]; exact h.2 i hi⟩

/-! ## Section 8: Linearity of the QPL → QSSA lowering -/

theorem qvarIndex_mkQubitVar :
    ∀ (i k : ℕ) (h : i < k), qvarIndex (mkQubitVar i k h) = i
  | 0, _ + 1, _ => rfl
  | i + 1, k + 1, h => by
      have := qvarIndex_mkQubitVar i k (by omega)
      simp [mkQubitVar, qvarIndex, this]
      omega

/-- De Bruijn index of the variable of wire `j` after a two-qubit gate on
    wires `c` and `t`. -/
theorem qvarIndex_envGate2 {n : ℕ} {Γ : QCtx} (env : Fin n → QVar Γ .qubit)
    (c t j : Fin n) :
    qvarIndex (envGate2 env c t j) =
      if j = t then 0 else if j = c then 1 else qvarIndex (env j) + 2 := by
  unfold envGate2
  by_cases hjt : j = t
  · subst hjt
    simp [qvarIndex]
  · by_cases hjc : j = c
    · subst hjc
      simp [hjt, qvarIndex]
    · simp only [Function.update_of_ne hjt, Function.update_of_ne hjc, hjt, hjc,
        ↓reduceIte, qvarIndex]
      omega

/-- De Bruijn index of the variable of wire `j` after a measurement of wire
    `i`. -/
theorem qvarIndex_envMeas {n : ℕ} {Γ : QCtx} (env : Fin n → QVar Γ .qubit)
    (i j : Fin n) :
    qvarIndex (envMeas env i j) = if j = i then 0 else qvarIndex (env j) + 2 := by
  unfold envMeas
  by_cases hji : j = i
  · subst hji
    simp [qvarIndex]
  · simp only [Function.update_of_ne hji, hji, ↓reduceIte, qvarIndex]
    omega

/-- The variable list of a wire assignment whose variables are distinct
    references an index once when some wire holds it, and otherwise not at
    all. -/
theorem envVars_useCount {Γ : QCtx} :
    ∀ {n : ℕ} (env : Fin n → QVar Γ .qubit),
      (∀ a b, qvarIndex (env a) = qvarIndex (env b) → a = b) → ∀ j,
        (envVars env).useCount j = if ∃ i, qvarIndex (env i) = j then 1 else 0
  | 0, _, _, j => by simp [envVars, QVars.useCount]
  | _ + 1, env, hinj, j => by
      have ih := envVars_useCount (fun i => env i.succ)
        (fun a b h => Fin.succ_injective _ (hinj _ _ h)) j
      simp only [envVars, QVars.useCount, Fin.exists_fin_succ]
      change (if _ then 1 else 0) + (envVars fun i => env i.succ).useCount j = _
      rw [ih]
      by_cases h0 : qvarIndex (env 0) = j
      · have hno : ¬ ∃ i : Fin _, qvarIndex (env i.succ) = j := fun ⟨i, hi⟩ =>
          Fin.succ_ne_zero i (hinj _ _ (hi.trans h0.symm))
        simp [h0, hno]
      · simp [h0]

/-- Discarding the wires of an environment references each wire variable as
    often as the variable list `envVars env` does, followed by the references
    of the continuation. -/
theorem discardAll_useCount {Γ : QCtx} {β : QTy} :
    ∀ {n : ℕ} (env : Fin n → QVar Γ .qubit) (k : QSProg Γ β) (j : ℕ),
      (discardAll env k).useCount j = (envVars env).useCount j + k.useCount j
  | 0, _, k, j => by simp [discardAll, envVars, QVars.useCount]
  | _ + 1, env, k, j => by
      have ih := discardAll_useCount (fun i => env i.succ) k j
      simp only [discardAll, QSProg.useCount, ih]
      change _ = (if qvarIndex (env 0) = j then 1 else 0)
        + (envVars fun i => env i.succ).useCount j + _
      omega

/-- Discarding wires binds nothing: the binder discipline of the result is that
    of the continuation. -/
theorem discardAll_bodyLinear {Γ : QCtx} {β : QTy} :
    ∀ {n : ℕ} (env : Fin n → QVar Γ .qubit) (k : QSProg Γ β),
      (discardAll env k).BodyLinear ↔ k.BodyLinear
  | 0, _, _ => Iff.rfl
  | _ + 1, env, k => discardAll_bodyLinear (fun i => env i.succ) k

/-! ### Affine discipline for the general lowering -/

/-- At-most-once binder discipline (no-cloning without the obligation to
    consume). The arms of an `ifBit` need no agreement: at most one arm
    executes, and the maximum in `useCount` bounds both. -/
def QSProg.AffineBody : ∀ {Γ : QCtx} {β : QTy}, QSProg Γ β → Prop
  | _, _, .ret _ => True
  | _, _, .retN _ => True
  | _, _, .letQ _ _ body => body.useCount 0 ≤ 1 ∧ body.AffineBody
  | _, _, .letQ2 _ _ _ body =>
      body.useCount 0 ≤ 1 ∧ body.useCount 1 ≤ 1 ∧ body.AffineBody
  | _, _, .letInit _ body => body.useCount 0 ≤ 1 ∧ body.AffineBody
  | _, _, .letMeas _ body => body.useCount 0 ≤ 1 ∧ body.AffineBody
  | _, _, .ifBit _ kt kf => kt.AffineBody ∧ kf.AffineBody
  | _, _, .fail => True
  | _, _, .letDiscard _ body => body.AffineBody

/-- At-most-once discipline for free variables of linear type: no cloning,
    but a linear variable may be discarded. -/
def QSProg.Affine {Γ : QCtx} {β : QTy} (p : QSProg Γ β) : Prop :=
  p.AffineBody ∧ ∀ i, LinearAt Γ i = true → p.useCount i ≤ 1

/-- Strict linearity implies the affine discipline. -/
theorem QSProg.WellLinear.affine {Γ : QCtx} {β : QTy} {p : QSProg Γ β}
    (h : p.WellLinear) : p.Affine := by
  have aux : ∀ {Γ : QCtx} {β : QTy} (p : QSProg Γ β), p.BodyLinear → p.AffineBody := by
    intro Γ β p
    induction p with
    | ret _ => exact fun _ => trivial
    | retN _ => exact fun _ => trivial
    | letQ _ _ _ ih => exact fun h => ⟨Nat.le_of_eq h.1, ih h.2⟩
    | letQ2 _ _ _ _ ih => exact fun h => ⟨Nat.le_of_eq h.1, Nat.le_of_eq h.2.1, ih h.2.2⟩
    | letInit _ _ ih => exact fun h => ⟨Nat.le_of_eq h.1, ih h.2⟩
    | letMeas _ _ ih => exact fun h => ⟨Nat.le_of_eq h.1, ih h.2⟩
    | ifBit _ _ _ iht ihf => exact fun h => ⟨iht h.2.1, ihf h.2.2⟩
    | fail => exact fun _ => trivial
    | letDiscard _ _ ih => exact ih
  exact ⟨aux p h.1, fun i hi => Nat.le_of_eq (h.2 i hi)⟩

/-- The operand wires of a gate are distinct: a two-qubit gate acts on two
    different wires. A single-qubit gate satisfies it trivially. -/
def GateWiresDistinct {n : ℕ} (g : Gate n) : Prop :=
  match gateQOp g with
  | .inl _ => True
  | .inr (_, c, t) => c ≠ t

/-- Sources whose lowering is affine: every two-qubit gate acts on two
    distinct wires. Measurements may occur, with both branches. -/
def AffineSource {n : ℕ} : QPL n Unit → Prop
  | .gate g k => GateWiresDistinct g ∧ AffineSource k
  | .meas _ kt kf => AffineSource kt ∧ AffineSource kf
  | _ => True

/-- For an `AffineSource` program and a wire assignment `env` whose variables
    are distinct, the lowering satisfies the binder discipline and references
    each variable of a wire exactly once and no other variable. -/
theorem lowerAux_bodyLinear_useCount {n : ℕ} (hn : 0 < n) (p : QPL n Unit)
    (hp : AffineSource p) :
    ∀ (Γ : QCtx) (env : Fin n → QVar Γ .qubit),
      (∀ a b, qvarIndex (env a) = qvarIndex (env b) → a = b) →
      (lowerAux hn Γ env p).BodyLinear ∧
        ∀ j, (lowerAux hn Γ env p).useCount j =
          if ∃ i, qvarIndex (env i) = j then 1 else 0 := by
  induction p with
  | custom e => exact e.elim
  | ret a =>
    intro Γ env hinj
    exact ⟨trivial, envVars_useCount env hinj⟩
  | fail =>
    intro Γ env hinj
    refine ⟨(discardAll_bodyLinear env _).mpr trivial, fun j => ?_⟩
    simp only [lowerAux]
    rw [discardAll_useCount, envVars_useCount env hinj]
    simp [QSProg.useCount]
  | meas i kt kf iht ihf =>
    intro Γ env hinj
    have hinj' : ∀ a b, qvarIndex (envMeas env i a) = qvarIndex (envMeas env i b) →
        a = b := by
      intro a b h
      simp only [qvarIndex_envMeas] at h
      split_ifs at h <;> first | omega | exact hinj _ _ (by omega)
    obtain ⟨hbt, hct⟩ := iht hp.1 _ _ hinj'
    obtain ⟨hbf, hcf⟩ := ihf hp.2 _ _ hinj'
    have key : ∀ j, (∃ i', qvarIndex (envMeas env i i') = j + 2) ↔
        ∃ i', i' ≠ i ∧ qvarIndex (env i') = j := by
      intro j
      simp only [qvarIndex_envMeas]
      constructor
      · rintro ⟨i', h⟩
        by_cases hi : i' = i
        · rw [ite_eq_left hi] at h; omega
        · rw [ite_eq_right hi] at h; exact ⟨i', hi, by omega⟩
      · rintro ⟨i', hi, h⟩
        exact ⟨i', by rw [ite_eq_right hi]; omega⟩
    have h0 : ∃ i', qvarIndex (envMeas env i i') = 0 := ⟨i, by simp [qvarIndex_envMeas]⟩
    simp only [lowerAux]
    refine ⟨⟨?_, fun j _ => by rw [hct, hcf], hbt, hbf⟩, fun j => ?_⟩
    · simp [QSProg.useCount, qvarIndex, hct, hcf, h0]
    · have hz : ¬ (1 + 0 = j + 2) := by omega
      simp only [QSProg.useCount, qvarIndex, hz, ↓reduceIte, Nat.zero_add, hct, hcf, key,
        max_self]
      by_cases h1 : qvarIndex (env i) = j
      · have hno : ¬ ∃ i', ¬ i' = i ∧ qvarIndex (env i') = j :=
          fun ⟨i', hi, h⟩ => hi (hinj _ _ (h.trans h1.symm))
        rw [ite_eq_left (⟨i, h1⟩ : ∃ a, qvarIndex (env a) = j)]
        simp [h1, hno]
      · by_cases hP : ∃ i', ¬ i' = i ∧ qvarIndex (env i') = j
        · obtain ⟨i', hi, h⟩ := hP
          rw [ite_eq_left (⟨i', h⟩ : ∃ a, qvarIndex (env a) = j)]
          simp only [h1, ↓reduceIte, Nat.zero_add]
          exact ite_eq_left ⟨i', hi, h⟩
        · have hno : ¬ ∃ a, qvarIndex (env a) = j := fun ⟨a, ha⟩ =>
            if hai : a = i then h1 (hai ▸ ha) else hP ⟨a, hai, ha⟩
          simp [h1, hP, hno]
  | gate g k ih =>
    intro Γ env hinj
    rcases hg : gateQOp g with ⟨op, i⟩ | ⟨op, c, t⟩
    swap
    · have hct : c ≠ t := by
        have h := hp.1
        simp only [GateWiresDistinct, hg] at h
        exact h
      rw [lowerAux_gate_inr hn env g k hg]
      have hinj' : ∀ a b, qvarIndex (envGate2 env c t a) = qvarIndex (envGate2 env c t b) →
          a = b := by
        intro a b h
        simp only [qvarIndex_envGate2] at h
        split_ifs at h <;> first | omega | exact hinj _ _ (by omega)
      obtain ⟨hb, hc⟩ := ih hp.2 _ _ hinj'
      have h0 : ∃ i', qvarIndex (envGate2 env c t i') = 0 :=
        ⟨t, by simp [qvarIndex_envGate2]⟩
      have h1 : ∃ i', qvarIndex (envGate2 env c t i') = 1 :=
        ⟨c, by simp [qvarIndex_envGate2, hct]⟩
      refine ⟨⟨by rw [hc 0, ite_eq_left h0], by rw [hc 1, ite_eq_left h1], hb⟩, fun j => ?_⟩
      have key : (∃ i', qvarIndex (envGate2 env c t i') = j + 2) ↔
          ∃ i', i' ≠ c ∧ i' ≠ t ∧ qvarIndex (env i') = j := by
        simp only [qvarIndex_envGate2]
        constructor
        · rintro ⟨i', h⟩
          by_cases hit : i' = t
          · rw [ite_eq_left hit] at h; omega
          · by_cases hic : i' = c
            · rw [ite_eq_right hit, ite_eq_left hic] at h; omega
            · rw [ite_eq_right hit, ite_eq_right hic] at h; exact ⟨i', hic, hit, by omega⟩
        · rintro ⟨i', hic, hit, h⟩
          exact ⟨i', by rw [ite_eq_right hit, ite_eq_right hic]; omega⟩
      have hcj := hc (j + 2)
      simp only [key] at hcj
      simp only [QSProg.useCount]
      by_cases hP : ∃ i', i' ≠ c ∧ i' ≠ t ∧ qvarIndex (env i') = j
      · obtain ⟨i', hic, hit, hi'⟩ := hP
        have h1 : qvarIndex (env c) ≠ j := fun h => hic (hinj _ _ (hi'.trans h.symm))
        have h2 : qvarIndex (env t) ≠ j := fun h => hit (hinj _ _ (hi'.trans h.symm))
        rw [ite_eq_left ⟨i', hic, hit, hi'⟩] at hcj
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left ⟨i', hi'⟩]
        omega
      · rw [ite_eq_right hP] at hcj
        by_cases h1 : qvarIndex (env c) = j
        · have h2 : qvarIndex (env t) ≠ j := fun h2 => hct (hinj _ _ (h1.trans h2.symm))
          rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left ⟨c, h1⟩]
          omega
        · by_cases h2 : qvarIndex (env t) = j
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left ⟨t, h2⟩]
            omega
          · have hno : ¬ ∃ a, qvarIndex (env a) = j := fun ⟨a, ha⟩ =>
              if hac : a = c then h1 (hac ▸ ha) else
                if hat : a = t then h2 (hat ▸ ha) else hP ⟨a, hac, hat, ha⟩
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hno]
            omega
    rw [lowerAux_gate_inl hn env g k hg]
    have hinj' : ∀ a b, qvarIndex (Function.update (fun j => QVar.there (env j)) i
        (QVar.here (Γ := Γ)) a) = qvarIndex (Function.update (fun j => QVar.there (env j)) i
        (QVar.here (Γ := Γ)) b) → a = b := by
      intro a b h
      by_cases ha : a = i <;> by_cases hb : b = i <;>
        simp_all [Function.update_of_ne, qvarIndex] <;> grind
    obtain ⟨hb, hc⟩ := ih hp.2 _ _ hinj'
    refine ⟨⟨?_, hb⟩, fun j => ?_⟩
    · rw [hc 0, ite_eq_left ⟨i, by simp [qvarIndex]⟩]
    · simp only [QSProg.useCount]
      have hcj := hc (j + 1)
      have key : (∃ i', qvarIndex (Function.update (fun j => QVar.there (env j)) i
          (QVar.here (Γ := Γ)) i') = j + 1) ↔ ∃ i', i' ≠ i ∧ qvarIndex (env i') = j := by
        constructor
        · rintro ⟨i', h⟩
          by_cases hi : i' = i
          · subst hi; simp [qvarIndex] at h
          · simp only [Function.update_of_ne hi, qvarIndex] at h
            exact ⟨i', hi, by omega⟩
        · rintro ⟨i', hi, h⟩
          exact ⟨i', by simp only [Function.update_of_ne hi, qvarIndex]; omega⟩
      simp only [key] at hcj
      by_cases hP : qvarIndex (env i) = j
      · have hno : ¬ ∃ i', i' ≠ i ∧ qvarIndex (env i') = j :=
          fun ⟨i', hi, h⟩ => hi (hinj _ _ (h.trans hP.symm))
        have hex : ∃ i', qvarIndex (env i') = j := ⟨i, hP⟩
        simp only [hno, hP, hex, ↓reduceIte] at hcj ⊢
        omega
      · simp only [hP, ↓reduceIte, zero_add]
        split_ifs at hcj ⊢ <;> grind

/-- The lowering is strictly linear: for any qubit count and any source whose
    two-qubit gates act on distinct wires, every context qubit and every binder
    is consumed exactly once. Measurements are lowered with both branches, and
    `ret` returns the variables of all wires and `fail` discards them before
    aborting. -/
theorem lowerQPL_wellLinear {n : ℕ} (hn : 0 < n) (p : QPL n Unit)
    (hp : AffineSource p) : (lowerQPL hn p).WellLinear := by
  obtain ⟨hb, hc⟩ := lowerAux_bodyLinear_useCount hn p hp (initCtx n)
    (fun i => mkQubitVar i.val n i.isLt)
    (fun a b h => Fin.ext ((qvarIndex_mkQubitVar a.val n a.isLt).symm.trans
      (h.trans (qvarIndex_mkQubitVar b.val n b.isLt))))
  refine ⟨hb, fun j hj => ?_⟩
  have hjn : j < n := by
    by_contra h
    rw [LinearAt_eq_false_of_ge (by simp only [initCtx, List.length_replicate]; omega)] at hj
    cases hj
  rw [lowerQPL, hc, ite_eq_left ⟨⟨j, hjn⟩, qvarIndex_mkQubitVar j n hjn⟩]

/-- The lowering never clones: every qubit variable is used at most once. -/
theorem lowerQPL_affine {n : ℕ} (hn : 0 < n) (p : QPL n Unit)
    (hp : AffineSource p) : (lowerQPL hn p).Affine :=
  (lowerQPL_wellLinear hn p hp).affine

/-! ## Section 9: Weakening -/

/-- Weakening of a variable by one extra context entry at the tail. -/
def QVar.wk1 {Γ : QCtx} {t s : QTy} : QVar Γ t → QVar (Γ ++ [s]) t
  | .here => .here
  | .there v => .there v.wk1

theorem qvarIndex_wk1 : ∀ {Γ : QCtx} {t s : QTy} (v : QVar Γ t),
    qvarIndex (v.wk1 (s := s)) = qvarIndex v
  | _, _, _, .here => rfl
  | _, _, _, .there v => by simp [QVar.wk1, qvarIndex, qvarIndex_wk1 v]

/-- Weakening of a program by one extra context entry at the tail. The new
    entry is not referenced. -/
def QSProg.wk1 {Γ : QCtx} {β : QTy} (s : QTy) (p : QSProg Γ β) :
    QSProg (Γ ++ [s]) β :=
  renameProg (fun _ v => v.wk1) p

theorem QSProg.useCount_wk1 {Γ : QCtx} {β : QTy} (s : QTy) (p : QSProg Γ β)
    (i : ℕ) : (p.wk1 s).useCount i = p.useCount i :=
  p.useCount_renameProg_of_idx _ (fun _ v => qvarIndex_wk1 v) i

theorem extendRename_wk1 {Γ : QCtx} {s s' : QTy} :
    (extendRename (s := s') (fun t (v : QVar Γ t) => v.wk1 (s := s)))
      = fun t (v : QVar (s' :: Γ) t) => v.wk1 := by
  funext t v
  cases v <;> rfl

theorem QSProg.bodyLinear_wk1 : ∀ {Γ : QCtx} {β : QTy} {s : QTy}
    (p : QSProg Γ β), p.BodyLinear → (p.wk1 s).BodyLinear
  | _, _, _, .ret _, _ => trivial
  | _, _, _, .retN _, _ => trivial
  | _, _, s, .letQ op q body, h => by
      refine ⟨?_, ?_⟩
      · show (renameProg (extendRename fun _ v => v.wk1) body).useCount 0 = 1
        rw [extendRename_wk1]
        exact (body.useCount_wk1 s 0).trans h.1
      · show (renameProg (extendRename fun _ v => v.wk1) body).BodyLinear
        rw [extendRename_wk1]
        exact body.bodyLinear_wk1 h.2
  | _, _, s, .letQ2 op q₁ q₂ body, h => by
      change (renameProg (extendRename (extendRename fun _ v => v.wk1)) body).useCount 0 = 1
        ∧ (renameProg (extendRename (extendRename fun _ v => v.wk1)) body).useCount 1 = 1
        ∧ (renameProg (extendRename (extendRename fun _ v => v.wk1)) body).BodyLinear
      rw [extendRename_wk1, extendRename_wk1]
      exact ⟨(body.useCount_wk1 s 0).trans h.1, (body.useCount_wk1 s 1).trans h.2.1,
        body.bodyLinear_wk1 h.2.2⟩
  | _, _, s, .letInit op body, h => by
      refine ⟨?_, ?_⟩
      · show (renameProg (extendRename fun _ v => v.wk1) body).useCount 0 = 1
        rw [extendRename_wk1]
        exact (body.useCount_wk1 s 0).trans h.1
      · show (renameProg (extendRename fun _ v => v.wk1) body).BodyLinear
        rw [extendRename_wk1]
        exact body.bodyLinear_wk1 h.2
  | _, _, s, .letMeas q body, h => by
      change (renameProg (extendRename (extendRename fun _ v => v.wk1)) body).useCount 0 = 1
        ∧ (renameProg (extendRename (extendRename fun _ v => v.wk1)) body).BodyLinear
      rw [extendRename_wk1, extendRename_wk1]
      exact ⟨(body.useCount_wk1 s 0).trans h.1, body.bodyLinear_wk1 h.2⟩
  | Γ, _, s, .ifBit v kt kf, h => by
      refine ⟨?_, kt.bodyLinear_wk1 h.2.1, kf.bodyLinear_wk1 h.2.2⟩
      intro i hi
      change (kt.wk1 s).useCount i = (kf.wk1 s).useCount i
      rw [kt.useCount_wk1 s i, kf.useCount_wk1 s i]
      rcases Nat.lt_or_ge i Γ.length with hlt | hge
      · refine h.1 i ?_
        rw [LinearAt_append_lt _ hlt] at hi
        exact hi
      · rw [kt.useCount_eq_zero_of_ge hge, kf.useCount_eq_zero_of_ge hge]
  | _, _, _, .fail, _ => trivial
  | _, _, s, .letDiscard q body, h => body.bodyLinear_wk1 (s := s) h

/-- Weakening: a well-linear program remains well-linear when the context is
    extended at the tail by a classical variable (which it does not
    reference). Extension by a linear variable cannot preserve strict
    linearity: the new variable would be referenced zero times. -/
theorem QSProg.WellLinear.wk1 {Γ : QCtx} {β : QTy} {s : QTy}
    {p : QSProg Γ β} (hs : s.isLinear = false) (h : p.WellLinear) :
    (p.wk1 s).WellLinear := by
  refine ⟨p.bodyLinear_wk1 h.1, fun i hi => ?_⟩
  rw [p.useCount_wk1 s i]
  rcases Nat.lt_or_ge i Γ.length with hlt | hge
  · refine h.2 i ?_
    rw [LinearAt_append_lt _ hlt] at hi
    exact hi
  · exfalso
    rcases Nat.lt_or_ge i (Γ ++ [s]).length with hlt' | hge'
    · have hi' : i = Γ.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlt'
        omega
      subst hi'
      rw [LinearAt, getD_append_ge Γ _ hge, Nat.sub_self,
        List.getD_cons_zero, hs] at hi
      cases hi
    · rw [LinearAt_eq_false_of_ge hge'] at hi
      cases hi

/-! ## Section 10: Validation on the example programs -/

/-- `bellPair` (H then CNOT on two fresh qubits) is well-linear. -/
theorem bellPair_wellLinear : bellPair.WellLinear := by decide

/-- `measureHadamard` consumes its context qubit exactly once. -/
theorem measureHadamard_wellLinear : measureHadamard.WellLinear := by decide

/-- The two-qubit CNOT example of the circuit lowering consumes both context
    qubits exactly once. -/
theorem exCNOT_wellLinear : QSSAToCircuit.exCNOT.WellLinear := by decide

/-- The single-Hadamard example in a two-qubit context leaves its second
    qubit unused: it is affine but not strictly linear. -/
theorem exHadamard_not_wellLinear : ¬ QSSAToCircuit.exHadamard.WellLinear := by
  decide

theorem exHadamard_affine : QSSAToCircuit.exHadamard.Affine := by
  constructor
  · change (QSProg.letQ (Γ := [.qubit, .qubit]) .hadamard .here
      (.ret .here)).AffineBody
    exact ⟨by simp [QSProg.useCount, qvarIndex], trivial⟩
  · intro i _
    change (QSProg.letQ (Γ := [.qubit, .qubit]) .hadamard .here
      (.ret .here)).useCount i ≤ 1
    simp only [QSProg.useCount, qvarIndex]
    split_ifs <;> simp_all

end CatCrypt.Quantum.QuantumSSA
