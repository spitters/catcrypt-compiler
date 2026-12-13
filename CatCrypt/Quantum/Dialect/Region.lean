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
* `LinSt`, `linGo`, `Linear`: the linear-use check with single assignment and typed, scoped
  classical values.
* `yldOk`: the classical values a loop pass yields are assigned to the head values at once.
* `defsTy`, `readsTy`: the names a program defines and its classical reads, with their types.
* `peakGo`, `peakLive`: the peak number of live qubit values.

## Main results

* `OpDenote.ofPure_run`: a lifted pure operation runs as its value.
* `linGo_defd_mono`, `linGo_live_sub`, `linGo_live_nodup`: the check only adds defined names,
  keeps the live values defined and keeps them pairwise distinct.
* `linGo_cls_defd`, `linGo_reads`: the names in scope are defined; every classical read is in
  scope or defined by the program at its type.
* `linear_readsOk`: the classical reads of a linear program are definitions of it at their
  types, and no name is defined twice.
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
    pass, the value before the loop, the value at the end of a pass and the value at the end of
    the guard region. -/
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
  /-- The value at the end of the guard region, read after the loop. -/
  exit : ℕ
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
  /-- A loop with the guard region `g`: run `g`, then while the bit `b` is set, run the body
      and `g` again. -/
  | whileBit (g : Prog O) (b : ℕ) (body : Prog O) (cs : List Carry) (k : Prog O)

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

/-- Fewer than `f` passes of `step` while `c` holds; at fuel zero the loop is out of fuel,
    whatever the test. -/
def iter {M : Type → Type} [Effect M] {S : Type} (c : S → Bool) (step : S → M S) : ℕ → S → M S
  | 0, _ => Effect.out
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
  | .whileBit g b body cs k, s =>
      g.denote toBool f (setAll s (cs.map (·.param)) (cs.map (s ·.init))) >>= fun s₁ =>
      iter (fun s => toBool (s b))
        (fun s => body.denote toBool f s >>= fun s' =>
          g.denote toBool f (setAll s (cs.map (·.param)) (cs.map (s' ·.yld))))
        f s₁
        >>= fun s' => k.denote toBool f (setAll s (cs.map (·.out)) (cs.map (s' ·.exit)))

/-- A lifted pure operation runs as its value. -/
theorem OpDenote.ofPure_run {O : Type} {M : Type → Type} {V : Type} [Effect M] [OpEval O V]
    (o : O) (vs r : List V) (h : OpEval.eval o vs = some r) :
    (OpDenote.ofPure O M V).run o vs = pure r := by
  change (match OpEval.eval o vs with | some r => pure r | none => Effect.out) = pure r
  rw [h]

/-! ### Linearity with single assignment -/

/-- The state of the linear-use check: the live qubit values, all names defined so far, and the
    classical names in scope with their types. -/
structure LinSt where
  /-- The live qubit values. -/
  live : List ℕ
  /-- The names defined so far. -/
  defd : List ℕ
  /-- The classical names in scope, each with its type. -/
  cls : List (ℕ × Ty)

/-- The names of the type `τ` among `vs` at the types `tys`. -/
def ofTy (τ : Ty) (tys : List Ty) (vs : List ℕ) : List ℕ :=
  (tys.zip vs).filterMap fun p => if p.1 = τ then some p.2 else none

/-- The classical names among `vs` at the types `tys`, each with its type. -/
def clsOf (tys : List Ty) (vs : List ℕ) : List (ℕ × Ty) :=
  (vs.zip tys).filter (·.2 ≠ .qubit)

/-- Every classical name among `vs` at the types `tys` is in the scope `c` at its type. -/
def clsOk (c : List (ℕ × Ty)) (tys : List Ty) (vs : List ℕ) : Bool :=
  (clsOf tys vs).all (· ∈ c)

/-- The state after the qubit uses `us`: each is live and used once. -/
def LinSt.use (st : LinSt) (us : List ℕ) : Option LinSt :=
  if us.Nodup ∧ us.all (· ∈ st.live) then some ⟨st.live.filter (· ∉ us), st.defd, st.cls⟩
  else none

/-- The state after the definitions `ds`, of which `qs` are qubits: each name is new. -/
def LinSt.define (st : LinSt) (ds qs : List ℕ) : Option LinSt :=
  if ds.Nodup ∧ ds.all (· ∉ st.defd) then some ⟨qs ++ st.live, ds ++ st.defd, st.cls⟩ else none

/-- The qubit values of the joins or carries read by `f`. -/
def qsel {α : Type} (ty : α → Ty) (f : α → ℕ) (l : List α) : List ℕ :=
  (l.filter (ty · = .qubit)).map f

/-- The classical values of the joins or carries read by `f`, each with its type. -/
def csel {α : Type} (ty : α → Ty) (f : α → ℕ) (l : List α) : List (ℕ × Ty) :=
  (l.filter (ty · ≠ .qubit)).map fun a => (f a, ty a)

/-- A pass assigns its yielded values to the head values at once: a yielded classical value that
    is the head value of a carry is the head value of its own carry. -/
def yldOk (cs : List Carry) : Bool :=
  cs.all fun c => c.ty = .qubit ∨ c.yld ∉ cs.map (·.param) ∨ c.yld = c.param

/-- **The linear-use check.** Every name is defined once in the program; every qubit value is
    used once on every path; a classical operand, the guard of a conditional and the value a
    classical join or carry reads are in scope at their types; the classical names an arm or a
    loop body defines leave the scope at its end; both arms of a conditional, and a pass of a
    loop, leave the same qubits live; the guard region of a loop, with the values it passes on
    taken out, leaves the qubits live before the loop; the guard of a loop is a bit in scope after
    the guard region; the yielded classical values satisfy `yldOk`. -/
def linGo {O : Type} [OpSig O] : LinSt → Prog O → Option LinSt
  | st, .done => some st
  | st, .op o ins outs k =>
      if OpSig.ok o = true ∧ ins.length = (OpSig.ins o).length ∧
          outs.length = (OpSig.outs o).length ∧ clsOk st.cls (OpSig.ins o) ins = true then
        ((st.use (ofTy .qubit (OpSig.ins o) ins)).bind
          (·.define outs (ofTy .qubit (OpSig.outs o) outs))).bind
            fun s => linGo ⟨s.live, s.defd, clsOf (OpSig.outs o) outs ++ s.cls⟩ k
      else none
  | st, .ifBit b t e js k =>
      if (b, Ty.bit) ∈ st.cls then
        ((linGo st t).bind (·.use (qsel (·.ty) (·.thn) js))).bind fun lt =>
        ((linGo ⟨st.live, lt.defd, st.cls⟩ e).bind (·.use (qsel (·.ty) (·.els) js))).bind fun le =>
        if lt.live.all (· ∈ le.live) ∧ le.live.all (· ∈ lt.live) ∧
            (csel (·.ty) (·.thn) js).all (· ∈ lt.cls) ∧
            (csel (·.ty) (·.els) js).all (· ∈ le.cls) then
          (LinSt.define ⟨lt.live, le.defd, st.cls⟩ (js.map (·.out)) (qsel (·.ty) (·.out) js)).bind
            fun s => linGo ⟨s.live, s.defd, csel (·.ty) (·.out) js ++ s.cls⟩ k
        else none
      else none
  | st, .whileBit g b body cs k =>
      if (csel (·.ty) (·.init) cs).all (· ∈ st.cls) ∧ yldOk cs = true then
        (st.use (qsel (·.ty) (·.init) cs)).bind fun l₁ =>
        ((l₁.define (cs.map (·.param)) (qsel (·.ty) (·.param) cs)).bind
          fun l₂ => linGo ⟨l₂.live, l₂.defd, csel (·.ty) (·.param) cs ++ l₂.cls⟩ g).bind fun lg =>
        (lg.use (qsel (·.ty) (·.exit) cs)).bind fun lx =>
        ((linGo lg body).bind (·.use (qsel (·.ty) (·.yld) cs))).bind fun lb =>
        if (b, Ty.bit) ∈ lg.cls ∧ (csel (·.ty) (·.exit) cs).all (· ∈ lg.cls) ∧
            lx.live.all (· ∈ l₁.live) ∧ l₁.live.all (· ∈ lx.live) ∧
            lb.live.all (· ∈ l₁.live) ∧ l₁.live.all (· ∈ lb.live) ∧
            (csel (·.ty) (·.yld) cs).all (· ∈ lb.cls) then
          (LinSt.define ⟨l₁.live, lb.defd, l₁.cls⟩ (cs.map (·.out)) (qsel (·.ty) (·.out) cs)).bind
            fun s => linGo ⟨s.live, s.defd, csel (·.ty) (·.out) cs ++ s.cls⟩ k
        else none
      else none

/-- A closed program is linear. -/
def Linear {O : Type} [OpSig O] (p : Prog O) : Prop := (linGo ⟨[], [], []⟩ p).isSome = true

instance {O : Type} [OpSig O] : DecidablePred (Linear (O := O)) :=
  fun _ => inferInstanceAs (Decidable (_ = true))

/-- The names a program defines, each with its type, in the order in which the linear-use check
    adds them to the front of the defined names. -/
def defsTy {O : Type} [OpSig O] : Prog O → List (ℕ × Ty)
  | .done => []
  | .op o _ outs k => defsTy k ++ outs.zip (OpSig.outs o)
  | .ifBit _ t e js k => defsTy k ++ js.map (fun j => (j.out, j.ty)) ++ defsTy e ++ defsTy t
  | .whileBit g _ body cs k =>
      defsTy k ++ cs.map (fun c => (c.out, c.ty)) ++ defsTy body ++ defsTy g ++
        cs.map (fun c => (c.param, c.ty))

/-- The classical reads of a program, each with the type at which it is read: the operands of a
    classical type, the guards, and the values a classical join or carry reads. -/
def readsTy {O : Type} [OpSig O] : Prog O → List (ℕ × Ty)
  | .done => []
  | .op o ins _ k => clsOf (OpSig.ins o) ins ++ readsTy k
  | .ifBit b t e js k =>
      (b, .bit) :: csel (·.ty) (·.thn) js ++ csel (·.ty) (·.els) js ++ readsTy t ++
        readsTy e ++ readsTy k
  | .whileBit g b body cs k =>
      (b, .bit) :: csel (·.ty) (·.param) cs ++ csel (·.ty) (·.init) cs ++
        csel (·.ty) (·.yld) cs ++ csel (·.ty) (·.exit) cs ++ readsTy g ++ readsTy body ++
        readsTy k

/-- The number of qubits among the types. -/
def nQ (tys : List Ty) : ℕ := tys.count .qubit

/-- The largest number of qubit values live at once, from `c` live values. -/
def peakGo {O : Type} [OpSig O] : ℕ → Prog O → ℕ
  | c, .done => c
  | c, .op o _ _ k => max c (peakGo (c - nQ (OpSig.ins o) + nQ (OpSig.outs o)) k)
  | c, .ifBit _ t e _ k => max (max (peakGo c t) (peakGo c e)) (peakGo c k)
  | c, .whileBit g _ body _ k => max (max (peakGo c g) (peakGo c body)) (peakGo c k)

/-- The peak number of live qubit values of a closed program. -/
def peakLive {O : Type} [OpSig O] (p : Prog O) : ℕ := peakGo 0 p

/-- The peak is at least the number of live values at the start. -/
theorem le_peakGo {O : Type} [OpSig O] (p : Prog O) (c : ℕ) : c ≤ peakGo c p := by
  induction p generalizing c with
  | done => simp [peakGo]
  | op o ins outs k ih => simp only [peakGo]; omega
  | ifBit b t e js k iht ihe ihk => simp only [peakGo]; have := iht c; omega
  | whileBit g b body cs k ihg ihb ihk => simp only [peakGo]; have := ihg c; have := ihb c; omega

/-! ### Invariants of the linear-use check -/

/-- The state after a successful use: the used values leave the live list. -/
theorem LinSt.use_eq {st st' : LinSt} {us : List ℕ} (h : st.use us = some st') :
    st' = ⟨st.live.filter (· ∉ us), st.defd, st.cls⟩ := by
  unfold LinSt.use at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- The state after a successful definition, and its side conditions. -/
theorem LinSt.define_eq {st st' : LinSt} {ds qs : List ℕ} (h : st.define ds qs = some st') :
    st' = ⟨qs ++ st.live, ds ++ st.defd, st.cls⟩ ∧ ds.Nodup ∧ ∀ d ∈ ds, d ∉ st.defd := by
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

/-- A use keeps the scope. -/
theorem LinSt.use_cls {st st' : LinSt} {us : List ℕ} (h : st.use us = some st') :
    st'.cls = st.cls := by
  rw [LinSt.use_eq h]

/-- A definition keeps the scope. -/
theorem LinSt.define_cls {st st' : LinSt} {ds qs : List ℕ} (h : st.define ds qs = some st') :
    st'.cls = st.cls := by
  rw [(LinSt.define_eq h).1]

/-- A definition keeps the defined names pairwise distinct. -/
theorem LinSt.define_defd_nodup {st st' : LinSt} {ds qs : List ℕ}
    (h : st.define ds qs = some st') (hn : st.defd.Nodup) : st'.defd.Nodup := by
  obtain ⟨rfl, hd, hdn⟩ := LinSt.define_eq h
  grind [List.nodup_append]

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

/-- A classical name among values is one of the values at its type. -/
theorem mem_clsOf {tys : List Ty} {vs : List ℕ} {x : ℕ × Ty} (h : x ∈ clsOf tys vs) :
    x ∈ vs.zip tys := by
  grind [clsOf]

/-- A selected classical value is one of the values with its type. -/
theorem mem_csel {α : Type} {ty : α → Ty} {f : α → ℕ} {l : List α} {x : ℕ × Ty}
    (h : x ∈ csel ty f l) : x ∈ l.map fun a => (f a, ty a) := by
  grind [csel]

/-- The check at an operation, read backwards. -/
theorem linGo_op {O : Type} [OpSig O] {l l' : LinSt} {o : O} {ins outs : List ℕ} {k : Prog O}
    (h : linGo l (.op o ins outs k) = some l') :
    ∃ l₁ l₂, l.use (ofTy .qubit (OpSig.ins o) ins) = some l₁ ∧
      l₁.define outs (ofTy .qubit (OpSig.outs o) outs) = some l₂ ∧
      linGo ⟨l₂.live, l₂.defd, clsOf (OpSig.outs o) outs ++ l₂.cls⟩ k = some l' := by
  simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
  grind

/-- The side conditions of the check at an operation: the classical operands are in scope, and
    the results match the signature in number. -/
theorem linGo_op_scope {O : Type} [OpSig O] {l l' : LinSt} {o : O} {ins outs : List ℕ}
    {k : Prog O} (h : linGo l (.op o ins outs k) = some l') :
    clsOk l.cls (OpSig.ins o) ins = true ∧ outs.length = (OpSig.outs o).length := by
  simp only [linGo, Option.ite_none_right_eq_some] at h
  exact ⟨h.1.2.2.2, h.1.2.2.1⟩

/-- The check at a conditional, read backwards. -/
theorem linGo_ifBit {O : Type} [OpSig O] {l l' : LinSt} {b : ℕ} {t e k : Prog O}
    {js : List Join} (h : linGo l (.ifBit b t e js k) = some l') :
    ∃ t₁ t₂ e₁ e₂ l₂, linGo l t = some t₁ ∧ t₁.use (qsel (·.ty) (·.thn) js) = some t₂ ∧
      linGo ⟨l.live, t₂.defd, l.cls⟩ e = some e₁ ∧ e₁.use (qsel (·.ty) (·.els) js) = some e₂ ∧
      LinSt.define ⟨t₂.live, e₂.defd, l.cls⟩ (js.map (·.out)) (qsel (·.ty) (·.out) js) =
        some l₂ ∧
      linGo ⟨l₂.live, l₂.defd, csel (·.ty) (·.out) js ++ l₂.cls⟩ k = some l' := by
  simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
  obtain ⟨-, t₂, ⟨t₁, ht, htu⟩, e₂, ⟨e₁, he, heu⟩, -, l₂, hd, hk⟩ := h
  exact ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩

/-- The scope conditions of the check at a conditional: the guard is a bit in scope, and the
    values a classical join reads are in scope at the end of their arms. -/
theorem linGo_ifBit_scope {O : Type} [OpSig O] {l l' : LinSt} {b : ℕ} {t e k : Prog O}
    {js : List Join} (h : linGo l (.ifBit b t e js k) = some l') :
    ∃ t₁ t₂ e₁ e₂, linGo l t = some t₁ ∧ t₁.use (qsel (·.ty) (·.thn) js) = some t₂ ∧
      linGo ⟨l.live, t₂.defd, l.cls⟩ e = some e₁ ∧ e₁.use (qsel (·.ty) (·.els) js) = some e₂ ∧
      (b, Ty.bit) ∈ l.cls ∧ (∀ x ∈ csel (·.ty) (·.thn) js, x ∈ t₂.cls) ∧
      ∀ x ∈ csel (·.ty) (·.els) js, x ∈ e₂.cls := by
  simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
  obtain ⟨hb, t₂, ⟨t₁, ht, htu⟩, e₂, ⟨e₁, he, heu⟩, hc, -⟩ := h
  simp only [List.all_eq_true, decide_eq_true_eq] at hc
  exact ⟨t₁, t₂, e₁, e₂, ht, htu, he, heu, hb, hc.2.2.1, hc.2.2.2⟩

/-- The check at a loop, read backwards. -/
theorem linGo_whileBit {O : Type} [OpSig O] {l l' : LinSt} {b : ℕ} {g body k : Prog O}
    {cs : List Carry} (h : linGo l (.whileBit g b body cs k) = some l') :
    ∃ l₁ l₂ lg lx b₁ b₂ l₃, l.use (qsel (·.ty) (·.init) cs) = some l₁ ∧
      l₁.define (cs.map (·.param)) (qsel (·.ty) (·.param) cs) = some l₂ ∧
      linGo ⟨l₂.live, l₂.defd, csel (·.ty) (·.param) cs ++ l₂.cls⟩ g = some lg ∧
      lg.use (qsel (·.ty) (·.exit) cs) = some lx ∧
      linGo lg body = some b₁ ∧
      b₁.use (qsel (·.ty) (·.yld) cs) = some b₂ ∧
      LinSt.define ⟨l₁.live, b₂.defd, l₁.cls⟩ (cs.map (·.out)) (qsel (·.ty) (·.out) cs) =
        some l₃ ∧
      linGo ⟨l₃.live, l₃.defd, csel (·.ty) (·.out) cs ++ l₃.cls⟩ k = some l' := by
  simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
  obtain ⟨-, l₁, hu, lg, ⟨l₂, hd, hg⟩, lx, hx, b₂, ⟨b₁, hb, hbu⟩, -, l₃, hd', hk⟩ := h
  exact ⟨l₁, l₂, lg, lx, b₁, b₂, l₃, hu, hd, hg, hx, hb, hbu, hd', hk⟩

/-- The side conditions of the check at a loop: the guard is a bit in scope after the guard
    region; the classical values before the loop are in scope; the classical values at the end
    of the guard region and of a pass are in scope there; the yielded values satisfy `yldOk`;
    the guard region with the values it passes on taken out, and a pass, leave the qubits live
    before the loop. -/
theorem linGo_whileBit_scope {O : Type} [OpSig O] {l l' : LinSt} {b : ℕ} {g body k : Prog O}
    {cs : List Carry} (h : linGo l (.whileBit g b body cs k) = some l') :
    ∃ l₁ l₂ lg lx b₁ b₂, l.use (qsel (·.ty) (·.init) cs) = some l₁ ∧
      l₁.define (cs.map (·.param)) (qsel (·.ty) (·.param) cs) = some l₂ ∧
      linGo ⟨l₂.live, l₂.defd, csel (·.ty) (·.param) cs ++ l₂.cls⟩ g = some lg ∧
      lg.use (qsel (·.ty) (·.exit) cs) = some lx ∧
      linGo lg body = some b₁ ∧
      b₁.use (qsel (·.ty) (·.yld) cs) = some b₂ ∧
      (b, Ty.bit) ∈ lg.cls ∧ (∀ x ∈ csel (·.ty) (·.init) cs, x ∈ l.cls) ∧
      (∀ x ∈ csel (·.ty) (·.exit) cs, x ∈ lg.cls) ∧
      (∀ x ∈ csel (·.ty) (·.yld) cs, x ∈ b₂.cls) ∧ yldOk cs = true ∧
      (∀ x ∈ lx.live, x ∈ l₁.live) ∧ (∀ x ∈ l₁.live, x ∈ lx.live) ∧
      (∀ x ∈ b₂.live, x ∈ l₁.live) ∧ ∀ x ∈ l₁.live, x ∈ b₂.live := by
  simp only [linGo, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h
  obtain ⟨⟨hi, hy⟩, l₁, hu, lg, ⟨l₂, hd, hg⟩, lx, hx, b₂, ⟨b₁, hb, hbu⟩, hc, -⟩ := h
  simp only [List.all_eq_true, decide_eq_true_eq] at hi hc
  exact ⟨l₁, l₂, lg, lx, b₁, b₂, hu, hd, hg, hx, hb, hbu, hc.1, hi, hc.2.1, hc.2.2.2.2.2.2, hy,
    hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1⟩

/-- The defined names after the check: the names the program defines, before those defined at
    the start. -/
theorem linGo_defd_eq {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt}
    (h : linGo l p = some l') : l'.defd = (defsTy p).map Prod.fst ++ l.defd := by
  induction p generalizing l l' with
  | done =>
    obtain rfl := Option.some.inj h
    simp [defsTy]
  | op o ins outs k ih =>
    obtain ⟨l₁, l₂, hu, hd, hk⟩ := linGo_op h
    have hlen := (linGo_op_scope h).2
    rw [ih hk]
    grind [defsTy, LinSt.define_defd, LinSt.use_defd, List.map_fst_zip]
  | ifBit b t e js k iht ihe ihk =>
    obtain ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩ := linGo_ifBit h
    rw [ihk hk]
    simp [defsTy, LinSt.define_defd hd, LinSt.use_defd heu, ihe he, LinSt.use_defd htu, iht ht]
  | whileBit g b body cs k ihg ihb ihk =>
    obtain ⟨l₁, l₂, lg, lx, b₁, b₂, l₃, hu, hd, hg, hx, hb, hbu, hd', hk⟩ := linGo_whileBit h
    rw [ihk hk]
    simp [defsTy, LinSt.define_defd hd', LinSt.use_defd hbu, ihb hb, ihg hg,
      LinSt.define_defd hd, LinSt.use_defd hu, Function.comp_def]

/-- The linear-use check only adds defined names. -/
theorem linGo_defd_mono {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt}
    (h : linGo l p = some l') : ∀ x ∈ l.defd, x ∈ l'.defd := by
  intro x hx
  rw [linGo_defd_eq h]
  exact List.mem_append_right _ hx

/-- The check keeps the defined names pairwise distinct. -/
theorem linGo_defd_nodup {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt}
    (hn : l.defd.Nodup) (h : linGo l p = some l') : l'.defd.Nodup := by
  induction p generalizing l l' with
  | done =>
    obtain rfl := Option.some.inj h
    grind
  | op o ins outs k ih =>
    obtain ⟨l₁, l₂, hu, hd, hk⟩ := linGo_op h
    have h₁ : l₂.defd.Nodup := by grind [LinSt.define_defd_nodup, LinSt.use_defd]
    grind
  | ifBit b t e js k iht ihe ihk =>
    obtain ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩ := linGo_ifBit h
    have h₁ : t₂.defd.Nodup := by grind [LinSt.use_defd]
    have h₂ : e₂.defd.Nodup := by grind [LinSt.use_defd]
    have h₃ : l₂.defd.Nodup := by grind [LinSt.define_defd_nodup]
    grind
  | whileBit g b body cs k ihg ihb ihk =>
    obtain ⟨l₁, l₂, lg, lx, b₁, b₂, l₃, hu, hd, hg, hx, hb, hbu, hd', hk⟩ := linGo_whileBit h
    have h₁ : l₂.defd.Nodup := by grind [LinSt.define_defd_nodup, LinSt.use_defd]
    have h₀ : lg.defd.Nodup :=
      ihg (l := ⟨l₂.live, l₂.defd, csel (·.ty) (·.param) cs ++ l₂.cls⟩) h₁ hg
    have h₂ : b₂.defd.Nodup := by grind [LinSt.use_defd]
    have h₃ : l₃.defd.Nodup := by grind [LinSt.define_defd_nodup]
    grind

/-- The scope after the check: the scope at the start and names the program defines, at their
    types. -/
theorem linGo_cls_sub {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt}
    (h : linGo l p = some l') : ∀ x ∈ l'.cls, x ∈ l.cls ∨ x ∈ defsTy p := by
  induction p generalizing l l' with
  | done =>
    obtain rfl := Option.some.inj h
    exact fun x hx => Or.inl hx
  | op o ins outs k ih =>
    obtain ⟨l₁, l₂, hu, hd, hk⟩ := linGo_op h
    have h₁ := LinSt.use_cls hu
    have h₂ := LinSt.define_cls hd
    intro x hx
    have := ih hk x hx
    grind [defsTy, mem_clsOf]
  | ifBit b t e js k iht ihe ihk =>
    obtain ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩ := linGo_ifBit h
    have h₁ := LinSt.define_cls hd
    intro x hx
    have := ihk hk x hx
    grind [defsTy, mem_csel]
  | whileBit g b body cs k ihg ihb ihk =>
    obtain ⟨l₁, l₂, lg, lx, b₁, b₂, l₃, hu, hd, hg, hx, hb, hbu, hd', hk⟩ := linGo_whileBit h
    have h₁ := LinSt.use_cls hu
    have h₂ := LinSt.define_cls hd'
    intro x hx
    have := ihk hk x hx
    grind [defsTy, mem_csel]

/-- **The scope holds defined names**: every name in scope after the check is defined, if it is
    so at the start. -/
theorem linGo_cls_defd {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt}
    (hc : ∀ x ∈ l.cls, x.1 ∈ l.defd) (h : linGo l p = some l') :
    ∀ x ∈ l'.cls, x.1 ∈ l'.defd := by
  intro x hx
  rw [linGo_defd_eq h]
  rcases linGo_cls_sub h x hx with h₁ | h₁
  · exact List.mem_append_right _ (hc x h₁)
  · exact List.mem_append_left _ (List.mem_map_of_mem h₁)

/-- Every classical read of a program passing the check is in scope at the start, or a name the
    program defines, at the type at which it is read. -/
theorem linGo_reads {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt}
    (h : linGo l p = some l') : ∀ x ∈ readsTy p, x ∈ l.cls ∨ x ∈ defsTy p := by
  induction p generalizing l l' with
  | done => simp [readsTy]
  | op o ins outs k ih =>
    obtain ⟨l₁, l₂, hu, hd, hk⟩ := linGo_op h
    have hs := (linGo_op_scope h).1
    have h₁ := LinSt.use_cls hu
    have h₂ := LinSt.define_cls hd
    have hk' := ih hk
    intro x hx
    grind [readsTy, defsTy, clsOk, mem_clsOf]
  | ifBit b t e js k iht ihe ihk =>
    obtain ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩ := linGo_ifBit h
    obtain ⟨t₁', t₂', e₁', e₂', ht', htu', he', heu', hb, hthn, hels⟩ := linGo_ifBit_scope h
    have ht₂ := LinSt.use_cls htu
    have he₂ := LinSt.use_cls heu
    have h₁ := LinSt.define_cls hd
    have hct := linGo_cls_sub ht
    have hce := linGo_cls_sub he
    have hrt := iht ht
    have hre := ihe he
    have hrk := ihk hk
    intro x hx
    grind [readsTy, defsTy, mem_csel]
  | whileBit g b body cs k ihg ihb ihk =>
    obtain ⟨l₁, l₂, lg, lx, b₁, b₂, l₃, hu, hd, hg, hx, hb, hbu, hd', hk⟩ := linGo_whileBit h
    obtain ⟨l₁', l₂', lg', lx', b₁', b₂', hu', hd'', hg', hx', hb', hbu', hgd, hini, hext, hyld,
      -⟩ := linGo_whileBit_scope h
    have h₁ := LinSt.use_cls hu
    have h₂ := LinSt.define_cls hd
    have hb₂ := LinSt.use_cls hbu
    have h₃ := LinSt.define_cls hd'
    have hcg := linGo_cls_sub hg
    have hcb := linGo_cls_sub hb
    have hrg := ihg hg
    have hrb := ihb hb
    have hrk := ihk hk
    intro x hx
    grind [readsTy, defsTy, mem_csel]

/-- **The classical reads of a linear program are well typed and defined**: every classical
    read is a name the program defines at the type at which it is read, and no name is defined
    twice. -/
theorem linear_readsOk {O : Type} [OpSig O] {p : Prog O} (h : Linear p) :
    (∀ x ∈ readsTy p, x ∈ defsTy p) ∧ ((defsTy p).map Prod.fst).Nodup := by
  obtain ⟨l', hl⟩ := Option.isSome_iff_exists.mp h
  refine ⟨fun x hx => ?_, ?_⟩
  · simpa using linGo_reads hl x hx
  · have := linGo_defd_nodup List.nodup_nil hl
    rw [linGo_defd_eq hl] at this
    simpa using this

/-- Every live value of the result of the check is defined, if it is so at the start. -/
theorem linGo_live_sub {O : Type} [OpSig O] {p : Prog O} {l l' : LinSt}
    (hl : ∀ x ∈ l.live, x ∈ l.defd) (h : linGo l p = some l') : ∀ x ∈ l'.live, x ∈ l'.defd := by
  induction p generalizing l l' with
  | done =>
    obtain rfl := Option.some.inj h
    exact hl
  | op o ins outs k ih =>
    obtain ⟨l₁, l₂, hu, hd, hk⟩ := linGo_op h
    have hA : ∀ x ∈ l₂.live, x ∈ l₂.defd :=
      LinSt.define_sub hd (fun x hx => (ofTy_sublist _ _ _).subset hx) (LinSt.use_sub hu hl)
    refine ih ?_ hk
    exact hA
  | ifBit b t e js k iht _ ihk =>
    obtain ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩ := linGo_ifBit h
    have ht₂ := LinSt.use_sub htu (iht hl ht)
    have hA : ∀ x ∈ l₂.live, x ∈ l₂.defd := by
      refine LinSt.define_sub hd (fun x hx => (qsel_sublist _ _ _).subset hx) ?_
      intro x hx
      rw [LinSt.use_defd heu]
      exact linGo_defd_mono he x (ht₂ x hx)
    refine ihk ?_ hk
    exact hA
  | whileBit g b body cs k _ _ ihk =>
    obtain ⟨l₁, l₂, lg, lx, b₁, b₂, l₃, hu, hd, hg, hx, hb, hbu, hd', hk⟩ := linGo_whileBit h
    have hl₁ := LinSt.use_sub hu hl
    have hA : ∀ x ∈ l₃.live, x ∈ l₃.defd := by
      refine LinSt.define_sub hd' (fun x hx => (qsel_sublist _ _ _).subset hx) ?_
      intro x hx
      rw [LinSt.use_defd hbu]
      refine linGo_defd_mono hb x (linGo_defd_mono hg x ?_)
      change x ∈ l₂.defd
      rw [LinSt.define_defd hd]
      exact List.mem_append_right _ (hl₁ x hx)
    refine ihk ?_ hk
    exact hA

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
    have hA : l₂.live.Nodup :=
      LinSt.define_nodup hd (ofTy_sublist _ _ _) (LinSt.use_nodup hu hn) hl₁
    have hB : ∀ x ∈ l₂.live, x ∈ l₂.defd :=
      LinSt.define_sub hd (fun x hx => (ofTy_sublist _ _ _).subset hx) hl₁
    refine ih ?_ ?_ hk
    · exact hA
    · exact hB
  | ifBit b t e js k iht _ ihk =>
    obtain ⟨t₁, t₂, e₁, e₂, l₂, ht, htu, he, heu, hd, hk⟩ := linGo_ifBit h
    have ht₂ := LinSt.use_sub htu (linGo_live_sub hl ht)
    have hs : ∀ x ∈ t₂.live, x ∈ e₂.defd := fun x hx => by
      rw [LinSt.use_defd heu]; exact linGo_defd_mono he x (ht₂ x hx)
    have hn₂ : t₂.live.Nodup := LinSt.use_nodup htu (iht hn hl ht)
    have hA : l₂.live.Nodup := LinSt.define_nodup hd (qsel_sublist _ _ _) hn₂ hs
    have hB : ∀ x ∈ l₂.live, x ∈ l₂.defd :=
      LinSt.define_sub hd (fun x hx => (qsel_sublist _ _ _).subset hx) hs
    refine ihk ?_ ?_ hk
    · exact hA
    · exact hB
  | whileBit g b body cs k _ _ ihk =>
    obtain ⟨l₁, l₂, lg, lx, b₁, b₂, l₃, hu, hd, hg, hx, hb, hbu, hd', hk⟩ := linGo_whileBit h
    have hl₁ := LinSt.use_sub hu hl
    have hs : ∀ x ∈ l₁.live, x ∈ b₂.defd := fun x hx => by
      rw [LinSt.use_defd hbu]
      refine linGo_defd_mono hb x (linGo_defd_mono hg x ?_)
      change x ∈ l₂.defd
      rw [LinSt.define_defd hd]
      exact List.mem_append_right _ (hl₁ x hx)
    have hn₁ : l₁.live.Nodup := LinSt.use_nodup hu hn
    have hA : l₃.live.Nodup := LinSt.define_nodup hd' (qsel_sublist _ _ _) hn₁ hs
    have hB : ∀ x ∈ l₃.live, x ∈ l₃.defd :=
      LinSt.define_sub hd' (fun x hx => (qsel_sublist _ _ _).subset hx) hs
    refine ihk ?_ ?_ hk
    · exact hA
    · exact hB

end CatCrypt.Quantum.Dialect
