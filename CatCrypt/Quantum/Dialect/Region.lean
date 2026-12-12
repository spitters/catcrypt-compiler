/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Structured control flow over an operation alphabet

A program is a term of one control-flow layer `Prog O` over an operation alphabet `O`: operations,
conditionals on a bit with joined values, and loops on a bit with carried values. Values are SSA
names (natural numbers) of the types `Ty`. The layer has a denotation in any effect, a linear-use
check with single assignment, and a peak count of live qubit values, each for every alphabet with
a signature.

## Main definitions

* `Ty`, `OpSig`, `Prog`: value types, signatures of alphabets and the layer.
* `Effect`, `OpDenote`, `OpEval`, `Prog.denote`: the denotation in an effect.
* `LinSt`, `linGo`, `Linear`: the linear-use check with single assignment.
* `peakGo`, `peakLive`: the peak number of live qubit values.

## Main results

* `OpDenote.ofPure_run`: a lifted pure operation runs as its value.
* `linGo_defd_mono`, `linGo_live_sub`, `linGo_live_nodup`: the check only adds defined names,
  keeps the live values defined and keeps them pairwise distinct.
* `le_peakGo`: the peak is at least the number of live values at the start.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Dialect

/-- The types of SSA values. -/
inductive Ty where
  /-- A qubit, used once. -/
  | qubit
  /-- A classical bit. -/
  | bit
  /-- An integer. -/
  | int
  /-- An angle. -/
  | angle
  deriving DecidableEq, Repr

/-- The signature of an operation alphabet: operand types, result types, and the validity of
    the attributes of an operation. -/
class OpSig (O : Type) where
  /-- The types of the operands. -/
  ins : O → List Ty
  /-- The types of the results. -/
  outs : O → List Ty
  /-- The attributes of the operation are valid. -/
  ok : O → Bool := fun _ => true

/-- The signature of a sum of alphabets. -/
instance {O₁ O₂ : Type} [OpSig O₁] [OpSig O₂] : OpSig (O₁ ⊕ O₂) where
  ins := Sum.elim OpSig.ins OpSig.ins
  outs := Sum.elim OpSig.outs OpSig.outs
  ok := Sum.elim OpSig.ok OpSig.ok

/-- A value joined after a conditional: its type, the result and the values the two arms
    yield. -/
structure Join where
  /-- The type of the value. -/
  ty : Ty
  /-- The value after the conditional. -/
  out : ℕ
  /-- The value at the end of the first arm. -/
  thn : ℕ
  /-- The value at the end of the second arm. -/
  els : ℕ
  deriving DecidableEq, Repr

/-- A value carried by a loop: its type, the value after the loop, the value at the head of a
    pass, the value before the loop and the value at the end of a pass. -/
structure Carry where
  /-- The type of the value. -/
  ty : Ty
  /-- The value after the loop. -/
  out : ℕ
  /-- The value at the head of a pass. -/
  param : ℕ
  /-- The value before the loop. -/
  init : ℕ
  /-- The value at the end of a pass. -/
  yld : ℕ
  deriving DecidableEq, Repr

/-- A structured program over the operation alphabet `O`. Values are natural numbers; every
    constructor but `done` ends with the rest of the program. -/
inductive Prog (O : Type) : Type where
  /-- The end of a program or of a region. -/
  | done
  /-- The operation `o` on the values `ins`, with the results `outs`. -/
  | op (o : O) (ins outs : List ℕ) (k : Prog O)
  /-- A conditional on the bit `b`. -/
  | ifBit (b : ℕ) (t e : Prog O) (js : List Join) (k : Prog O)
  /-- A loop while the bit `b` is set; `b` is the head value of a carried bit. -/
  | whileBit (b : ℕ) (body : Prog O) (cs : List Carry) (k : Prog O)

/-- An effect: a monad with a computation for a loop that has run out of fuel. -/
class Effect (M : Type → Type) extends Monad M where
  /-- The computation of a loop out of fuel. -/
  out : {α : Type} → M α

instance : Effect Option where
  out := none

/-- The meaning of the operations of `O` in the effect `M` on values `V`. -/
class OpDenote (O : Type) (M : Type → Type) (V : Type) where
  /-- The results of an operation at the values of its operands. -/
  run : O → List V → M (List V)

/-- The meaning of a sum of alphabets. -/
instance {O₁ O₂ : Type} {M : Type → Type} {V : Type} [OpDenote O₁ M V] [OpDenote O₂ M V] :
    OpDenote (O₁ ⊕ O₂) M V where
  run := Sum.elim OpDenote.run OpDenote.run

/-- The pure meaning of the operations of `O`: a partial function on values. -/
class OpEval (O : Type) (V : Type) where
  /-- The results of an operation, when it is defined at the operands. -/
  eval : O → List V → Option (List V)

/-- **The lift of a pure alphabet** into an effect. -/
@[reducible] def OpDenote.ofPure (O : Type) (M : Type → Type) (V : Type) [Effect M] [OpEval O V] :
    OpDenote O M V where
  run o vs := match OpEval.eval o vs with
    | some r => pure r
    | none => Effect.out

/-- The store with the names `ns` at the values `vs`. -/
def setAll {V : Type} (s : ℕ → V) : List ℕ → List V → ℕ → V
  | n :: ns, v :: vs => fun i => if i = n then v else setAll s ns vs i
  | _, _ => s

/-- At most `f` passes of `step` while `c` holds. -/
def iter {M : Type → Type} [Effect M] {S : Type} (c : S → Bool) (step : S → M S) : ℕ → S → M S
  | 0, s => if c s then Effect.out else pure s
  | f + 1, s => if c s then step s >>= iter c step f else pure s

/-- **The denotation of the layer** in an effect, at the fuel `f` for each loop: a store
    transformer. -/
def Prog.denote {O : Type} {M : Type → Type} {V : Type} [Effect M] [OpDenote O M V]
    (toBool : V → Bool) (f : ℕ) : Prog O → (ℕ → V) → M (ℕ → V)
  | .done, s => pure s
  | .op o ins outs k, s =>
      OpDenote.run o (ins.map s) >>= fun vs => k.denote toBool f (setAll s outs vs)
  | .ifBit b t e js k, s =>
      (if toBool (s b) then
        t.denote toBool f s >>= fun s' => pure (setAll s (js.map (·.out)) (js.map (s' ·.thn)))
      else
        e.denote toBool f s >>= fun s' => pure (setAll s (js.map (·.out)) (js.map (s' ·.els))))
        >>= k.denote toBool f
  | .whileBit b body cs k, s =>
      iter (fun s => toBool (s b))
        (fun s => body.denote toBool f s >>= fun s' =>
          pure (setAll s (cs.map (·.param)) (cs.map (s' ·.yld))))
        f (setAll s (cs.map (·.param)) (cs.map (s ·.init)))
        >>= fun s' => k.denote toBool f (setAll s (cs.map (·.out)) (cs.map (s' ·.param)))

/-- A lifted pure operation runs as its value. -/
theorem OpDenote.ofPure_run {O : Type} {M : Type → Type} {V : Type} [Effect M] [OpEval O V]
    (o : O) (vs r : List V) (h : OpEval.eval o vs = some r) :
    (OpDenote.ofPure O M V).run o vs = pure r := by
  change (match OpEval.eval o vs with | some r => pure r | none => Effect.out) = pure r
  rw [h]

/-! ### Linearity with single assignment -/

/-- The state of the linear-use check: the live qubit values and all names defined so far. -/
structure LinSt where
  /-- The live qubit values. -/
  live : List ℕ
  /-- The names defined so far. -/
  defd : List ℕ

/-- The names of the type `τ` among `vs` at the types `tys`. -/
def ofTy (τ : Ty) (tys : List Ty) (vs : List ℕ) : List ℕ :=
  (tys.zip vs).filterMap fun p => if p.1 = τ then some p.2 else none

/-- The state after the qubit uses `us`: each is live and used once. -/
def LinSt.use (st : LinSt) (us : List ℕ) : Option LinSt :=
  if us.Nodup ∧ us.all (· ∈ st.live) then some ⟨st.live.filter (· ∉ us), st.defd⟩ else none

/-- The state after the definitions `ds`, of which `qs` are qubits: each name is new. -/
def LinSt.define (st : LinSt) (ds qs : List ℕ) : Option LinSt :=
  if ds.Nodup ∧ ds.all (· ∉ st.defd) then some ⟨qs ++ st.live, ds ++ st.defd⟩ else none

/-- The qubit values of the joins or carries read by `f`. -/
def qsel {α : Type} (ty : α → Ty) (f : α → ℕ) (l : List α) : List ℕ :=
  (l.filter (ty · = .qubit)).map f

/-- **The linear-use check.** Every name is defined once in the program; every qubit value is
    used once on every path; a classical operand is defined before its use; both arms of a
    conditional, and a pass of a loop, leave the same qubits live; the guard of a loop is the head
    value of a carried bit. -/
def linGo {O : Type} [OpSig O] : LinSt → Prog O → Option LinSt
  | st, .done => some st
  | st, .op o ins outs k =>
      if OpSig.ok o = true ∧ ins.length = (OpSig.ins o).length ∧
          outs.length = (OpSig.outs o).length ∧
          (ofTy .bit (OpSig.ins o) ins ++ ofTy .int (OpSig.ins o) ins ++
            ofTy .angle (OpSig.ins o) ins).all (· ∈ st.defd) then
        ((st.use (ofTy .qubit (OpSig.ins o) ins)).bind
          (·.define outs (ofTy .qubit (OpSig.outs o) outs))).bind (linGo · k)
      else none
  | st, .ifBit b t e js k =>
      if b ∈ st.defd then
        ((linGo st t).bind (·.use (qsel (·.ty) (·.thn) js))).bind fun lt =>
        ((linGo ⟨st.live, lt.defd⟩ e).bind (·.use (qsel (·.ty) (·.els) js))).bind fun le =>
        if lt.live.all (· ∈ le.live) ∧ le.live.all (· ∈ lt.live) then
          (LinSt.define ⟨lt.live, le.defd⟩ (js.map (·.out)) (qsel (·.ty) (·.out) js)).bind
            (linGo · k)
        else none
      else none
  | st, .whileBit b body cs k =>
      if b ∈ (cs.filter (·.ty = .bit)).map (·.param) then
        (st.use (qsel (·.ty) (·.init) cs)).bind fun l₁ =>
        (((l₁.define (cs.map (·.param)) (qsel (·.ty) (·.param) cs)).bind (linGo · body)).bind
          (·.use (qsel (·.ty) (·.yld) cs))).bind fun lb =>
        if lb.live.all (· ∈ l₁.live) ∧ l₁.live.all (· ∈ lb.live) then
          (LinSt.define ⟨l₁.live, lb.defd⟩ (cs.map (·.out)) (qsel (·.ty) (·.out) cs)).bind
            (linGo · k)
        else none
      else none

/-- A closed program is linear. -/
def Linear {O : Type} [OpSig O] (p : Prog O) : Prop := (linGo ⟨[], []⟩ p).isSome = true

instance {O : Type} [OpSig O] : DecidablePred (Linear (O := O)) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

/-- The number of qubits among the types. -/
def nQ (tys : List Ty) : ℕ := tys.count .qubit

/-- The largest number of qubit values live at once, from `c` live values. -/
def peakGo {O : Type} [OpSig O] : ℕ → Prog O → ℕ
  | c, .done => c
  | c, .op o _ _ k => max c (peakGo (c - nQ (OpSig.ins o) + nQ (OpSig.outs o)) k)
  | c, .ifBit _ t e _ k => max (max (peakGo c t) (peakGo c e)) (peakGo c k)
  | c, .whileBit _ body _ k => max (peakGo c body) (peakGo c k)

/-- The peak number of live qubit values of a closed program. -/
def peakLive {O : Type} [OpSig O] (p : Prog O) : ℕ := peakGo 0 p

/-- The peak is at least the number of live values at the start. -/
theorem le_peakGo {O : Type} [OpSig O] (p : Prog O) (c : ℕ) : c ≤ peakGo c p := by
  induction p generalizing c with
  | done => simp [peakGo]
  | op o ins outs k ih => simp only [peakGo]; omega
  | ifBit b t e js k iht ihe ihk => simp only [peakGo]; have := iht c; omega
  | whileBit b body cs k ihb ihk => simp only [peakGo]; have := ihb c; omega

/-! ### Invariants of the linear-use check -/

/-- The state after a successful use: the used values leave the live list. -/
theorem LinSt.use_eq {st st' : LinSt} {us : List ℕ} (h : st.use us = some st') :
    st' = ⟨st.live.filter (· ∉ us), st.defd⟩ := by
  unfold LinSt.use at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- The state after a successful definition, and its side conditions. -/
theorem LinSt.define_eq {st st' : LinSt} {ds qs : List ℕ} (h : st.define ds qs = some st') :
    st' = ⟨qs ++ st.live, ds ++ st.defd⟩ ∧ ds.Nodup ∧ ∀ d ∈ ds, d ∉ st.defd := by
  unfold LinSt.define at h
  split_ifs at h with hc
  exact ⟨(Option.some.inj h).symm, hc.1, by simpa using hc.2⟩

/-- A use keeps the defined names. -/
theorem LinSt.use_defd {st st' : LinSt} {us : List ℕ} (h : st.use us = some st') :
    st'.defd = st.defd := by
  rw [LinSt.use_eq h]

/-- A definition adds its names to the defined names. -/
theorem LinSt.define_defd {st st' : LinSt} {ds qs : List ℕ} (h : st.define ds qs = some st') :
    st'.defd = ds ++ st.defd := by
  rw [(LinSt.define_eq h).1]

/-- A use keeps the live values defined. -/
theorem LinSt.use_sub {st st' : LinSt} {us : List ℕ} (h : st.use us = some st')
    (hl : ∀ x ∈ st.live, x ∈ st.defd) : ∀ x ∈ st'.live, x ∈ st'.defd := by
  obtain rfl := LinSt.use_eq h
  grind

/-- A use keeps the live values pairwise distinct. -/
theorem LinSt.use_nodup {st st' : LinSt} {us : List ℕ} (h : st.use us = some st')
    (hn : st.live.Nodup) : st'.live.Nodup := by
  obtain rfl := LinSt.use_eq h
  exact hn.filter _

/-- A definition of the qubits `qs` among the names `ds` keeps the live values defined. -/
theorem LinSt.define_sub {st st' : LinSt} {ds qs : List ℕ} (h : st.define ds qs = some st')
    (hq : ∀ x ∈ qs, x ∈ ds) (hl : ∀ x ∈ st.live, x ∈ st.defd) :
    ∀ x ∈ st'.live, x ∈ st'.defd := by
  obtain ⟨rfl, -, -⟩ := LinSt.define_eq h
  grind

/-- A definition of the qubits `qs` among the new names `ds` keeps the live values pairwise
    distinct. -/
theorem LinSt.define_nodup {st st' : LinSt} {ds qs : List ℕ} (h : st.define ds qs = some st')
    (hq : qs.Sublist ds) (hn : st.live.Nodup) (hl : ∀ x ∈ st.live, x ∈ st.defd) :
    st'.live.Nodup := by
  obtain ⟨rfl, hd, hdn⟩ := LinSt.define_eq h
  grind [List.nodup_append, List.Nodup.sublist, List.Sublist.subset]

/-- The names of one type are a sublist of the names. -/
theorem ofTy_sublist (τ : Ty) (tys : List Ty) (vs : List ℕ) : (ofTy τ tys vs).Sublist vs := by
  induction tys generalizing vs with
  | nil => simp [ofTy]
  | cons t tys ih =>
    cases vs with
    | nil => simp [ofTy]
    | cons v vs =>
      have := ih vs
      by_cases ht : t = τ <;> simp_all [ofTy]

/-- The selected qubit values are a sublist of all values read. -/
theorem qsel_sublist {α : Type} (ty : α → Ty) (f : α → ℕ) (l : List α) :
    (qsel ty f l).Sublist (l.map f) :=
  (List.filter_sublist (p := (ty · = .qubit))).map f

/-- The check at an operation, read backwards. -/
theorem linGo_op {O : Type} [OpSig O] {l l' : LinSt} {o : O} {ins outs : List ℕ} {k : Prog O}
    (h : linGo l (.op o ins outs k) = some l') :
    ∃ l₁ l₂, l.use (ofTy .qubit (OpSig.ins o) ins) = some l₁ ∧
      l₁.define outs (ofTy .qubit (OpSig.outs o) outs) = some l₂ ∧ linGo l₂ k = some l' := by
  simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
  grind

/-- The check at a conditional, read backwards. -/
theorem linGo_ifBit {O : Type} [OpSig O] {l l' : LinSt} {b : ℕ} {t e k : Prog O}
    {js : List Join} (h : linGo l (.ifBit b t e js k) = some l') :
    ∃ t₁ t₂ e₁ e₂ l₂, linGo l t = some t₁ ∧ t₁.use (qsel (·.ty) (·.thn) js) = some t₂ ∧
      linGo ⟨l.live, t₂.defd⟩ e = some e₁ ∧ e₁.use (qsel (·.ty) (·.els) js) = some e₂ ∧
      LinSt.define ⟨t₂.live, e₂.defd⟩ (js.map (·.out)) (qsel (·.ty) (·.out) js) = some l₂ ∧
      linGo l₂ k = some l' := by
  simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
  obtain ⟨-, t₂, ⟨t₁, ht, htu⟩, e₂, ⟨e₁, he, heu⟩, -, l₂, hd, hk⟩ := h
  exact ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩

/-- The check at a loop, read backwards. -/
theorem linGo_whileBit {O : Type} [OpSig O] {l l' : LinSt} {b : ℕ} {body k : Prog O}
    {cs : List Carry} (h : linGo l (.whileBit b body cs k) = some l') :
    ∃ l₁ l₂ b₁ b₂ l₃, l.use (qsel (·.ty) (·.init) cs) = some l₁ ∧
      l₁.define (cs.map (·.param)) (qsel (·.ty) (·.param) cs) = some l₂ ∧
      linGo l₂ body = some b₁ ∧ b₁.use (qsel (·.ty) (·.yld) cs) = some b₂ ∧
      LinSt.define ⟨l₁.live, b₂.defd⟩ (cs.map (·.out)) (qsel (·.ty) (·.out) cs) = some l₃ ∧
      linGo l₃ k = some l' := by
  simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
  obtain ⟨-, l₁, hu, b₂, ⟨b₁, ⟨l₂, hd, hb⟩, hbu⟩, -, l₃, hd', hk⟩ := h
  exact ⟨l₁, l₂, b₁, b₂, l₃, hu, hd, hb, hbu, hd', hk⟩

/-- The linear-use check only adds defined names. -/
theorem linGo_defd_mono {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt}
    (h : linGo l p = some l') : ∀ x ∈ l.defd, x ∈ l'.defd := by
  induction p generalizing l l' with
  | done =>
    obtain rfl := Option.some.inj h
    exact fun _ hx => hx
  | op o ins outs k ih =>
    obtain ⟨l₁, l₂, hu, hd, hk⟩ := linGo_op h
    intro x hx
    apply ih hk
    rw [LinSt.define_defd hd, LinSt.use_defd hu]
    exact List.mem_append_right _ hx
  | ifBit b t e js k iht ihe ihk =>
    obtain ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩ := linGo_ifBit h
    intro x hx
    have h₁ : x ∈ t₂.defd := by rw [LinSt.use_defd htu]; exact iht ht x hx
    have h₂ : x ∈ e₂.defd := by rw [LinSt.use_defd heu]; exact ihe he x h₁
    apply ihk hk
    rw [LinSt.define_defd hd]
    exact List.mem_append_right _ h₂
  | whileBit b body cs k ihb ihk =>
    obtain ⟨l₁, l₂, b₁, b₂, l₃, hu, hd, hb, hbu, hd', hk⟩ := linGo_whileBit h
    intro x hx
    have h₁ : x ∈ l₂.defd := by
      rw [LinSt.define_defd hd, LinSt.use_defd hu]; exact List.mem_append_right _ hx
    have h₂ : x ∈ b₂.defd := by rw [LinSt.use_defd hbu]; exact ihb hb x h₁
    apply ihk hk
    rw [LinSt.define_defd hd']
    exact List.mem_append_right _ h₂

/-- Every live value of the result of the check is defined, if it is so at the start. -/
theorem linGo_live_sub {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt}
    (hl : ∀ x ∈ l.live, x ∈ l.defd) (h : linGo l p = some l') : ∀ x ∈ l'.live, x ∈ l'.defd := by
  induction p generalizing l l' with
  | done =>
    obtain rfl := Option.some.inj h
    exact hl
  | op o ins outs k ih =>
    obtain ⟨l₁, l₂, hu, hd, hk⟩ := linGo_op h
    exact ih (LinSt.define_sub hd (fun x hx => (ofTy_sublist _ _ _).subset hx)
      (LinSt.use_sub hu hl)) hk
  | ifBit b t e js k iht _ ihk =>
    obtain ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩ := linGo_ifBit h
    have ht₂ := LinSt.use_sub htu (iht hl ht)
    refine ihk (LinSt.define_sub hd (fun x hx => (qsel_sublist _ _ _).subset hx) ?_) hk
    intro x hx
    rw [LinSt.use_defd heu]
    exact linGo_defd_mono he x (ht₂ x hx)
  | whileBit b body cs k _ ihk =>
    obtain ⟨l₁, l₂, b₁, b₂, l₃, hu, hd, hb, hbu, hd', hk⟩ := linGo_whileBit h
    have hl₁ := LinSt.use_sub hu hl
    refine ihk (LinSt.define_sub hd' (fun x hx => (qsel_sublist _ _ _).subset hx) ?_) hk
    intro x hx
    rw [LinSt.use_defd hbu]
    refine linGo_defd_mono hb x ?_
    rw [LinSt.define_defd hd]
    exact List.mem_append_right _ (hl₁ x hx)

/-- The live values of the result of the check are pairwise distinct, if they are so and are
    defined at the start. -/
theorem linGo_live_nodup {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt}
    (hn : l.live.Nodup) (hl : ∀ x ∈ l.live, x ∈ l.defd) (h : linGo l p = some l') :
    l'.live.Nodup := by
  induction p generalizing l l' with
  | done =>
    obtain rfl := Option.some.inj h
    exact hn
  | op o ins outs k ih =>
    obtain ⟨l₁, l₂, hu, hd, hk⟩ := linGo_op h
    have hl₁ := LinSt.use_sub hu hl
    exact ih (LinSt.define_nodup hd (ofTy_sublist _ _ _) (LinSt.use_nodup hu hn) hl₁)
      (LinSt.define_sub hd (fun x hx => (ofTy_sublist _ _ _).subset hx) hl₁) hk
  | ifBit b t e js k iht _ ihk =>
    obtain ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩ := linGo_ifBit h
    have ht₂ := LinSt.use_sub htu (linGo_live_sub hl ht)
    have hs : ∀ x ∈ t₂.live, x ∈ e₂.defd := fun x hx => by
      rw [LinSt.use_defd heu]; exact linGo_defd_mono he x (ht₂ x hx)
    have hn₂ : t₂.live.Nodup := LinSt.use_nodup htu (iht hn hl ht)
    exact ihk (LinSt.define_nodup hd (qsel_sublist _ _ _) hn₂ hs)
      (LinSt.define_sub hd (fun x hx => (qsel_sublist _ _ _).subset hx) hs) hk
  | whileBit b body cs k _ ihk =>
    obtain ⟨l₁, l₂, b₁, b₂, l₃, hu, hd, hb, hbu, hd', hk⟩ := linGo_whileBit h
    have hl₁ := LinSt.use_sub hu hl
    have hs : ∀ x ∈ l₁.live, x ∈ b₂.defd := fun x hx => by
      rw [LinSt.use_defd hbu]
      refine linGo_defd_mono hb x ?_
      rw [LinSt.define_defd hd]
      exact List.mem_append_right _ (hl₁ x hx)
    have hn₁ : l₁.live.Nodup := LinSt.use_nodup hu hn
    exact ihk (LinSt.define_nodup hd' (qsel_sublist _ _ _) hn₁ hs)
      (LinSt.define_sub hd' (fun x hx => (qsel_sublist _ _ _).subset hx) hs) hk

end CatCrypt.Quantum.Dialect
