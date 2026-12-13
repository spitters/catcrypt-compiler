/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Dialect.Region
public import CatCrypt.Crypto.SecureCompilation.VIR.NFProgM

/-!
# Normal-form programs of VIR as value-level programs

A structured program `NFProg d Γ ts` of a VIR dialect `d` erases to a program `Prog d.Op` of the
control-flow layer: the values of all types are one value type, a variable is a name, a binding is
an operation with one result, a branch is `ifBit` with one join per result, and an exit-flag loop
is `whileBit` with the loop body as guard region and an empty loop body. Counted loops and calls
have no counterpart in `Prog` and are refused.

## Main definitions

* `SVal`, `valList`, `decodeArgs`: the one value type of a dialect and valuations as lists.
* `effectOf`, `opDenoteOfDialect`: the effect of a monad with an out-of-fuel computation, and the
  operations of a dialect as an alphabet of the value level.
* `eraseGo`: the erasure, from a naming of the context and the next unused name.

## Main results

* `eraseGo_spec`: the erasure advances the next unused name and returns one name per result.
* `eraseGo_denoteK`, `eraseGo_denote`: the erased program runs as `NFProg.denoteM` when the
  out-of-fuel computation is a left and a right zero of the monad.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.Dialect

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt (Var Valuation)
open CatCrypt.Crypto.SecureCompilation.VIR.MultiBlockLowering (hvAppend)

section Erase

variable {d : CatCrypt.Crypto.SecureCompilation.VIR.Dialect.{0, 0}}

/-- The values of all types of a dialect: the one value type of the erased programs. -/
abbrev SVal (d : CatCrypt.Crypto.SecureCompilation.VIR.Dialect.{0, 0}) [TyDenote d.Ty] : Type :=
  Σ t : d.Ty, ⟦t⟧

/-- A valuation as a list of values. -/
def valList [TyDenote d.Ty] : {ts : List d.Ty} → Valuation ts → List (SVal d)
  | [], .nil => []
  | t :: _, .cons x xs => ⟨t, x⟩ :: valList xs

/-- A list of values as a valuation, when the types agree. -/
def decodeArgs [TyDenote d.Ty] [DecidableEq d.Ty] :
    (ts : List d.Ty) → List (SVal d) → Option (Valuation ts)
  | [], [] => some .nil
  | t :: ts, ⟨t', x⟩ :: vs =>
      if h : t' = t then (decodeArgs ts vs).map (.cons (h ▸ x)) else none
  | _, _ => none

/-- The effect of a monad with an out-of-fuel computation. -/
@[reducible] def effectOf (M : Type → Type) [Monad M] [FuelOut M] : Effect M where
  toMonad := inferInstance
  out := FuelOut.out

/-- The operations of a dialect as an alphabet of the value level: the operands are decoded
    against the signature, the single result is a one-element list. -/
@[reducible] def opDenoteOfDialect (d : CatCrypt.Crypto.SecureCompilation.VIR.Dialect.{0, 0})
    [DialectSignature d] [TyDenote d.Ty] (M : Type → Type) [Monad M] [FuelOut M]
    [DecidableEq d.Ty] [DialectDenoteM d M] : OpDenote d.Op M (SVal d) where
  run o vs := match decodeArgs (DialectSignature.sig o) vs with
    | some args =>
        (fun r => [(⟨DialectSignature.ret o, r⟩ : SVal d)]) <$> DialectDenoteM.denoteM o args
    | none => FuelOut.out

/-- The position of a variable in its context. -/
def varIx {Γ : Ctxt d} {t : d.Ty} : Var Γ t → ℕ
  | .here => 0
  | .there v => varIx v + 1

/-- The names of a tuple of variables under the naming `ρ` of the context. -/
def argNames {Γ : Ctxt d} (ρ : List ℕ) : {ts : List d.Ty} → HVector (fun t => Var Γ t) ts →
    List ℕ
  | [], .nil => []
  | _ :: _, .cons v vs => ρ.getD (varIx v) 0 :: argNames ρ vs

/-- The joins of a conditional, from their types, results and the values of the two arms. -/
def joinsOf : List Ty → List ℕ → List ℕ → List ℕ → List Join
  | t :: ts, o :: os, x :: xs, y :: ys => ⟨t, o, x, y⟩ :: joinsOf ts os xs ys
  | _, _, _, _ => []

/-- The carried values of a loop, from their types, results, head values, initial values,
    yielded values and exit values. -/
def carriesOf : List Ty → List ℕ → List ℕ → List ℕ → List ℕ → List ℕ → List Carry
  | t :: ts, o :: os, p :: ps, i :: is, y :: ys, x :: xs =>
      ⟨t, o, p, i, y, x⟩ :: carriesOf ts os ps is ys xs
  | _, _, _, _, _, _ => []

/-- The erasure of a normal-form program. From the naming `ρ` of the context and the next
    unused name it returns the next unused name, the names of the results and the program as a
    prefix of a continuation. A binding becomes an operation with one result. A branch becomes
    `ifBit` with one join per result. An exit-flag loop becomes `whileBit` whose guard region is
    the body and whose loop body is empty: the guard region computes the flag and the next
    tuple, which the carries pass to the head values and read after the loop. `forLoop` and
    `call` are refused. -/
def eraseGo [DialectSignature d] [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d] (tyMap : d.Ty → Ty) :
    {Γ : Ctxt d} → {ts : List d.Ty} → NFProg d Γ ts → List ℕ → ℕ →
    Option (ℕ × List ℕ × (Prog d.Op → Prog d.Op))
  | _, _, .ret vs, ρ, n => some (n, argNames ρ vs, id)
  | _, _, .var e k, ρ, n =>
      (eraseGo tyMap k (n :: ρ) (n + 1)).map fun r =>
        (r.1, r.2.1, fun q => .op e.op (argNames ρ e.args) [n] (r.2.2 q))
  | _, _, .ifThenElse (rs := rs) c thn els k, ρ, n =>
      (eraseGo tyMap thn ρ n).bind fun a =>
      (eraseGo tyMap els ρ a.1).bind fun b =>
      (eraseGo tyMap k (List.range' b.1 rs.length ++ ρ) (b.1 + rs.length)).map fun r =>
        (r.1, r.2.1, fun q => .ifBit (ρ.getD (varIx c) 0) (a.2.2 .done) (b.2.2 .done)
          (joinsOf (rs.map tyMap) (List.range' b.1 rs.length) a.2.1 b.2.1) (r.2.2 q))
  | _, _, .whileLoop (cs := cs) inits body k, ρ, n =>
      (eraseGo tyMap body (List.range' n cs.length ++ ρ) (n + cs.length)).bind fun b =>
      (eraseGo tyMap k (List.range' b.1 cs.length ++ ρ) (b.1 + cs.length)).map fun r =>
        (r.1, r.2.1, fun q => .whileBit (b.2.2 .done) (b.2.1.headD 0) .done
          (carriesOf (cs.map tyMap) (List.range' b.1 cs.length) (List.range' n cs.length)
            (argNames ρ inits) b.2.1.tail b.2.1.tail) (r.2.2 q))
  | _, _, .forLoop .., _, _ => none
  | _, _, .call .., _, _ => none

/-! ### Lemmas on names and stores -/

/-- The names of a tuple of variables are as many as its types. -/
theorem argNames_length {Γ : Ctxt d} (ρ : List ℕ) {ts : List d.Ty}
    (vs : HVector (fun t => Var Γ t) ts) : (argNames ρ vs).length = ts.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => grind [argNames]

/-- The erasure advances the next unused name and returns one name per result. -/
theorem eraseGo_spec [DialectSignature d] [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d]
    (tyMap : d.Ty → Ty) {Γ : Ctxt d} {ts : List d.Ty} (p : NFProg d Γ ts) :
    ∀ (ρ : List ℕ) (n n' : ℕ) (rs : List ℕ) (f : Prog d.Op → Prog d.Op),
      eraseGo tyMap p ρ n = some (n', rs, f) → n ≤ n' ∧ rs.length = ts.length := by
  induction p with
  | ret vs => grind [eraseGo, argNames_length]
  | var e k ih =>
    intro ρ n n' rs f h
    simp only [eraseGo, Option.map_eq_some_iff] at h
    obtain ⟨⟨a, b, c⟩, ha, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    have := ih _ _ _ _ _ ha
    omega
  | forLoop count inits body k => simp [eraseGo]
  | ifThenElse c thn els k iht ihe ihk =>
    intro ρ n n' rs f h
    simp only [eraseGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨a1, a2, a3⟩, ha, ⟨b1, b2, b3⟩, hb, ⟨r1, r2, r3⟩, hr, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    have := iht _ _ _ _ _ ha
    have := ihe _ _ _ _ _ hb
    have := ihk _ _ _ _ _ hr
    omega
  | whileLoop inits body k ihb ihk =>
    intro ρ n n' rs f h
    simp only [eraseGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨b1, b2, b3⟩, hb, ⟨r1, r2, r3⟩, hr, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    have := ihb _ _ _ _ _ hb
    have := ihk _ _ _ _ _ hr
    omega
  | call f args k => simp [eraseGo]

/-- A store set at the names `ns` agrees with the old store outside them. -/
theorem setAll_apply_of_not_mem {W : Type} (s : ℕ → W) (ns : List ℕ) (ws : List W) {i : ℕ}
    (h : i ∉ ns) : setAll s ns ws i = s i := by
  induction ns generalizing ws with
  | nil => cases ws <;> rfl
  | cons v vs ih =>
    cases ws with
    | nil => rfl
    | cons w ws => grind [setAll]

/-- A store set at distinct names reads the values back there. -/
theorem map_setAll_self {W : Type} (s : ℕ → W) (ns : List ℕ) (ws : List W) (hn : ns.Nodup)
    (hl : ns.length = ws.length) : ns.map (setAll s ns ws) = ws := by
  induction ns generalizing ws with
  | nil => cases ws <;> simp_all
  | cons v vs ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      rw [List.nodup_cons] at hn
      simp only [List.map_cons, setAll, ↓reduceIte, List.cons.injEq, true_and]
      refine (List.map_congr_left fun x hx => ?_).trans (ih ws hn.2 (by simpa using hl))
      grind

/-- A store set at names off a list reads the old store on the list. -/
theorem map_setAll_of_disjoint {W : Type} (s : ℕ → W) (ns : List ℕ) (ws : List W) (l : List ℕ)
    (h : ∀ x ∈ l, x ∉ ns) : l.map (setAll s ns ws) = l.map s :=
  List.map_congr_left fun x hx => setAll_apply_of_not_mem s ns ws (h x hx)

/-- The value at the name of a variable is the value of the variable. -/
theorem apply_getD_varIx [TyDenote d.Ty] {Γ : Ctxt d} {t : d.Ty} (v : Var Γ t) (ρ : List ℕ)
    (V : Valuation Γ)
    (s : ℕ → SVal d) (h : ρ.map s = valList V) :
    s (ρ.getD (varIx v) 0) = ⟨t, v.lookup V⟩ := by
  induction v generalizing ρ with
  | here =>
    cases V with | cons x V =>
    cases ρ with
    | nil => simp [valList] at h
    | cons a ρ =>
      simp only [List.map_cons, valList, List.cons.injEq] at h
      simpa [varIx, Var.lookup] using h.1
  | there v ih =>
    cases V with | cons x V =>
    cases ρ with
    | nil => simp [valList] at h
    | cons a ρ =>
      simp only [List.map_cons, valList, List.cons.injEq] at h
      simpa [varIx, Var.lookup] using ih ρ V h.2

/-- The names of a tuple of variables read its looked-up values. -/
theorem map_argNames [TyDenote d.Ty] {Γ : Ctxt d} (ρ : List ℕ) (V : Valuation Γ) (s : ℕ → SVal d)
    (h : ρ.map s = valList V) {ts : List d.Ty} (vs : HVector (fun t => Var Γ t) ts) :
    (argNames ρ vs).map s = valList (Expr.lookupArgs vs V) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => grind [argNames, Expr.lookupArgs, valList, apply_getD_varIx]

/-- The list of an appended valuation is the appended list. -/
theorem valList_hvAppend [TyDenote d.Ty] {xs ys : List d.Ty} (A : Valuation xs) (B : Valuation ys) :
    valList (hvAppend A B) = valList A ++ valList B := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [hvAppend, valList, ih]

/-- The list of a valuation has one value per type. -/
theorem valList_length [TyDenote d.Ty] {ts : List d.Ty} (A : Valuation ts) :
    (valList A).length = ts.length := by
  induction A with
  | nil => rfl
  | cons a A ih => grind [valList]

/-- Decoding the list of a valuation returns the valuation. -/
theorem decodeArgs_valList [TyDenote d.Ty] [DecidableEq d.Ty] {ts : List d.Ty} (A : Valuation ts) :
    decodeArgs ts (valList A) = some A := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [valList, decodeArgs, ih]

/-- The joins of lists of one length project back to the lists. -/
theorem joinsOf_map (ts : List Ty) (os xs ys : List ℕ) (h₁ : os.length = ts.length)
    (h₂ : xs.length = ts.length) (h₃ : ys.length = ts.length) :
    (joinsOf ts os xs ys).map (·.out) = os ∧ (joinsOf ts os xs ys).map (·.thn) = xs ∧
      (joinsOf ts os xs ys).map (·.els) = ys := by
  induction ts generalizing os xs ys with
  | nil => simp_all; rfl
  | cons t ts ih =>
    cases os with
    | nil => simp at h₁
    | cons o os =>
    cases xs with
    | nil => simp at h₂
    | cons x xs =>
    cases ys with
    | nil => simp at h₃
    | cons y ys =>
    obtain ⟨e₁, e₂, e₃⟩ := ih os xs ys (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
    simp [joinsOf, e₁, e₂, e₃]

/-- The carries of lists of one length project back to the lists. -/
theorem carriesOf_map (ts : List Ty) (os ps is ys xs : List ℕ) (h₁ : os.length = ts.length)
    (h₂ : ps.length = ts.length) (h₃ : is.length = ts.length) (h₄ : ys.length = ts.length)
    (h₅ : xs.length = ts.length) :
    (carriesOf ts os ps is ys xs).map (·.out) = os ∧
      (carriesOf ts os ps is ys xs).map (·.param) = ps ∧
      (carriesOf ts os ps is ys xs).map (·.init) = is ∧
      (carriesOf ts os ps is ys xs).map (·.yld) = ys ∧
      (carriesOf ts os ps is ys xs).map (·.exit) = xs := by
  induction ts generalizing os ps is ys xs with
  | nil => simp_all; rfl
  | cons t ts ih =>
    cases os with
    | nil => simp at h₁
    | cons o os =>
    cases ps with
    | nil => simp at h₂
    | cons p ps =>
    cases is with
    | nil => simp at h₃
    | cons i is =>
    cases ys with
    | nil => simp at h₄
    | cons y ys =>
    cases xs with
    | nil => simp at h₅
    | cons x xs =>
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := ih os ps is ys xs (by simpa using h₁) (by simpa using h₂)
      (by simpa using h₃) (by simpa using h₄) (by simpa using h₅)
    simp [carriesOf, e₁, e₂, e₃, e₄, e₅]

/-- The operations of a dialect run on the list of a valuation as the dialect's operation. -/
theorem opDenoteOfDialect_run [DialectSignature d] [TyDenote d.Ty] {M : Type → Type} [Monad M]
    [FuelOut M] [DecidableEq d.Ty] [DialectDenoteM d M] (o : d.Op)
    (xs : Valuation (DialectSignature.sig o)) :
    (opDenoteOfDialect d M).run o (valList xs) =
      (fun r => [(⟨DialectSignature.ret o, r⟩ : SVal d)]) <$> DialectDenoteM.denoteM o xs := by
  grind [decodeArgs_valList]

/-- The unfolding of the out-of-fuel computation of `effectOf`: it is the monad's out-of-fuel
    computation. -/
@[simp, grind =] theorem effectOf_out {M : Type → Type} [Monad M] [FuelOut M] {α : Type} :
    (effectOf M).out (α := α) = (FuelOut.out : M α) := rfl

/-! ### The erasure keeps the denotation -/

/-- **The erasure keeps the denotation**, in continuation form. At a store that holds the
    valuation at the names of `ρ`, which are below the next unused name `n`, the erased prefix
    followed by a continuation `q` and a computation `K` runs as the program followed by `K'`,
    when `q` and `K` run as `K'` at every store that agrees with the first below `n` and holds
    the results at the result names. The out-of-fuel computation is a left and a right zero:
    the erased loop runs its guard region once more than the loop of `NFProg.denoteM` runs its
    body before it runs out of fuel. -/
theorem eraseGo_denoteK [DialectSignature d] [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d]
    [DecidableEq d.Ty] {M : Type → Type} [Monad M] [LawfulMonad M] [FuelOut M]
    (hZero : ∀ {α β : Type} (k : α → M β), (FuelOut.out : M α) >>= k = FuelOut.out)
    (hZeroR : ∀ {α β : Type} (m : M α), (m >>= fun _ => (FuelOut.out : M β)) = FuelOut.out)
    [DialectDenoteM d M] (tyMap : d.Ty → Ty) (toB : SVal d → Bool)
    (htoB : ∀ b : ⟦HasBitType.bit (d := d)⟧, toB ⟨_, b⟩ = HasBoolBit.toBool (d := d) b)
    (E : CallEnvM d M) (fuel : ℕ) {Γ : Ctxt d} {ts : List d.Ty} (p : NFProg d Γ ts) :
    ∀ (ρ : List ℕ) (n n' : ℕ) (ns : List ℕ) (f : Prog d.Op → Prog d.Op),
      eraseGo tyMap p ρ n = some (n', ns, f) →
      ∀ (V : Valuation Γ) (s : ℕ → SVal d), ρ.map s = valList V → (∀ x ∈ ρ, x < n) →
      ∀ {β : Type} (q : Prog d.Op) (K : (ℕ → SVal d) → M β) (K' : Valuation ts → M β),
      (∀ (s' : ℕ → SVal d) (r : Valuation ts), (∀ x < n, s' x = s x) → ns.map s' = valList r →
        (letI := effectOf M; letI := opDenoteOfDialect d M
         q.denote toB fuel s' >>= K) = K' r) →
      (letI := effectOf M; letI := opDenoteOfDialect d M
       (f q).denote toB fuel s >>= K) = p.denoteM E fuel V >>= K' := by
  induction p with
  | ret vs =>
    intro ρ n n' ns f h V s hρ _ β q K K' hq
    simp only [eraseGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [NFProg.denoteM_ret, pure_bind]
    exact hq s _ (fun _ _ => rfl) (map_argNames ρ V s hρ vs)
  | var e k ih =>
    intro ρ n n' ns f h V s hρ hf β q K K' hq
    obtain ⟨op, hop, args⟩ := e
    subst hop
    simp only [eraseGo, Option.map_eq_some_iff] at h
    obtain ⟨⟨a, b, c⟩, ha, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    have hk := ih (n :: ρ) (n + 1) _ _ c ha
    simp only [Prog.denote, NFProg.denoteM_var, Expr.denoteM, bind_assoc]
    rw [map_argNames ρ V s hρ args, opDenoteOfDialect_run, bind_map_left]
    refine bind_congr fun x => ?_
    have hnρ : ∀ y ∈ ρ, y ∉ [n] := fun y hy => by have := hf y hy; simp; omega
    refine hk (V.extend x) _ ?_ ?_ q K K' fun s' r hs hr => hq s' r (fun y hy => ?_) hr
    · rw [List.map_cons, map_setAll_of_disjoint s [n] _ ρ hnρ, hρ]
      simp [setAll, valList, Valuation.extend]
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · have := hf y hy; omega
    · rw [hs y (by omega), setAll_apply_of_not_mem _ _ _ (by simp; omega)]
  | forLoop count inits body k => intro ρ n n' ns f h; simp [eraseGo] at h
  | @ifThenElse Γ rs ts c thn els k iht ihe ihk =>
    intro ρ n n' ns f h V s hρ hf β q K K' hq
    let _ := effectOf M
    let _ := opDenoteOfDialect d M
    simp only [eraseGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨a1, a2, a3⟩, ha, ⟨b1, b2, b3⟩, hb, ⟨r1, r2, r3⟩, hr, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hna, hla⟩ := eraseGo_spec tyMap thn _ _ _ _ _ ha
    obtain ⟨hnb, hlb⟩ := eraseGo_spec tyMap els _ _ _ _ _ hb
    obtain ⟨hjo, hjt, hje⟩ := joinsOf_map (rs.map tyMap) (List.range' b1 rs.length) a2 b2
      (by simp) (by simp [hla]) (by simp [hlb])
    have hout : ∀ y ∈ List.range' b1 rs.length, n ≤ y := by
      intro y hy
      rw [List.mem_range'_1] at hy
      omega
    have hcont : ∀ r : Valuation rs,
        (r3 q).denote toB fuel (setAll s (List.range' b1 rs.length) (valList r)) >>= K =
          k.denoteM E fuel (hvAppend r V) >>= K' := by
      intro r
      refine ihk _ _ _ _ r3 hr (hvAppend r V) _ ?_ ?_ q K K' fun s' r' hs hr' => ?_
      · rw [List.map_append, map_setAll_self _ _ _ List.nodup_range' (by simp [valList_length]),
          map_setAll_of_disjoint _ _ _ _ (fun y hy hy' => by have := hf y hy; grind), hρ,
          valList_hvAppend]
      · intro y hy
        rw [List.mem_append, List.mem_range'_1] at hy
        rcases hy with hy | hy
        · omega
        · have := hf y hy; omega
      · refine hq s' r' (fun y hy => ?_) hr'
        rw [hs y (by omega), setAll_apply_of_not_mem _ _ _ (fun hy' => by grind)]
    simp only [Prog.denote, NFProg.denoteM_ifThenElse, bind_assoc]
    rw [apply_getD_varIx c ρ V s hρ, htoB]
    by_cases hc : HasBoolBit.toBool (d := d) (c.lookup V) = true
    · simp only [hc, ↓reduceIte, bind_assoc, pure_bind]
      refine iht ρ n _ _ a3 ha V s hρ hf .done _ _ fun s' r _ hr' => ?_
      simp only [Prog.denote, pure_bind]
      rw [hjo, show List.map (fun x : Join => s' x.thn)
        (joinsOf (List.map tyMap rs) (List.range' b1 rs.length) a2 b2) = a2.map s' from
          List.map_map.symm.trans (congrArg (List.map s') hjt), hr']
      exact hcont r
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
      refine ihe ρ _ _ _ b3 hb V s hρ (fun y hy => by have := hf y hy; omega) .done _ _
        fun s' r _ hr' => ?_
      simp only [Prog.denote, pure_bind]
      rw [hjo, show List.map (fun x : Join => s' x.els)
        (joinsOf (List.map tyMap rs) (List.range' b1 rs.length) a2 b2) = b2.map s' from
          List.map_map.symm.trans (congrArg (List.map s') hje), hr']
      exact hcont r
  | @whileLoop Γ cs ts inits body k ihb ihk =>
    intro ρ n n' ns f h V s hρ hf β q K K' hq
    let _ := effectOf M
    let _ := opDenoteOfDialect d M
    simp only [eraseGo, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨b1, b2, b3⟩, hb, ⟨r1, r2, r3⟩, hr, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hnb, hlb⟩ := eraseGo_spec tyMap body _ _ _ _ _ hb
    obtain ⟨fl, ys, rfl⟩ : ∃ fl ys, b2 = fl :: ys := by
      cases b2 with
      | nil => simp at hlb
      | cons fl ys => exact ⟨fl, ys, rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlb
    obtain ⟨hco, hcp, hci, hcy, hcx⟩ := carriesOf_map (cs.map tyMap) (List.range' b1 cs.length)
      (List.range' n cs.length) (argNames ρ inits) ys ys (by simp) (by simp)
      (by simp [argNames_length]) (by simp [hlb]) (by simp [hlb])
    have hci' : List.map (fun c : Carry => s c.init) (carriesOf (cs.map tyMap)
        (List.range' b1 cs.length) (List.range' n cs.length) (argNames ρ inits) ys ys) =
        valList (Expr.lookupArgs inits V) :=
      List.map_map.symm.trans ((congrArg (List.map s) hci).trans (map_argNames ρ V s hρ inits))
    have hcy' : ∀ u : ℕ → SVal d, List.map (fun c : Carry => u c.yld) (carriesOf (cs.map tyMap)
        (List.range' b1 cs.length) (List.range' n cs.length) (argNames ρ inits) ys ys) =
        ys.map u := fun u => List.map_map.symm.trans (congrArg (List.map u) hcy)
    have hcx' : ∀ u : ℕ → SVal d, List.map (fun c : Carry => u c.exit) (carriesOf (cs.map tyMap)
        (List.range' b1 cs.length) (List.range' n cs.length) (argNames ρ inits) ys ys) =
        ys.map u := fun u => List.map_map.symm.trans (congrArg (List.map u) hcx)
    have hcont : ∀ acc : Valuation cs,
        (r3 q).denote toB fuel (setAll s (List.range' b1 cs.length) (valList acc)) >>= K =
          k.denoteM E fuel (hvAppend acc V) >>= K' := by
      intro acc
      refine ihk _ _ _ _ r3 hr (hvAppend acc V) _ ?_ ?_ q K K' fun s' r' hs hr' => ?_
      · rw [List.map_append, map_setAll_self _ _ _ List.nodup_range' (by simp [valList_length]),
          map_setAll_of_disjoint _ _ _ _ (fun y hy hy' => by have := hf y hy; grind), hρ,
          valList_hvAppend]
      · intro y hy
        rw [List.mem_append, List.mem_range'_1] at hy
        rcases hy with hy | hy
        · omega
        · have := hf y hy; omega
      · refine hq s' r' (fun y hy => ?_) hr'
        rw [hs y (by omega), setAll_apply_of_not_mem _ _ _ (fun hy' => by grind)]
    have hG : ∀ (t : ℕ → SVal d), (∀ x < n, t x = s x) → ∀ (acc : Valuation cs) {γ : Type}
        (Kb : (ℕ → SVal d) → M γ) (Kb' : Valuation (HasBitType.bit (d := d) :: cs) → M γ),
        (∀ t' r, (∀ x < n, t' x = s x) → (fl :: ys).map t' = valList r → Kb t' = Kb' r) →
        (b3 .done).denote toB fuel (setAll t (List.range' n cs.length) (valList acc)) >>= Kb =
          body.denoteM E fuel (hvAppend acc V) >>= Kb' := by
      intro t ht acc γ Kb Kb' hK
      refine ihb _ _ _ _ b3 hb (hvAppend acc V) _ ?_ ?_ .done Kb Kb' fun t' r ht' hr' => ?_
      · rw [List.map_append, map_setAll_self _ _ _ List.nodup_range' (by simp [valList_length]),
          map_setAll_of_disjoint _ _ _ _ (fun y hy hy' => by have := hf y hy; grind),
          (List.map_congr_left fun y hy => ht y (hf y hy)).trans hρ, valList_hvAppend]
      · intro y hy
        rw [List.mem_append, List.mem_range'_1] at hy
        rcases hy with hy | hy
        · omega
        · have := hf y hy; omega
      · simp only [Prog.denote, pure_bind]
        refine hK t' r (fun x hx => ?_) hr'
        rw [ht' x (by omega), setAll_apply_of_not_mem _ _ _ (fun hx' => by grind), ht x hx]
    have hL : ∀ (m : ℕ) (t : ℕ → SVal d) (r : Valuation (HasBitType.bit (d := d) :: cs)),
        (∀ x < n, t x = s x) → (fl :: ys).map t = valList r →
        iter (fun s => toB (s fl))
            (fun s => (b3 .done).denote toB fuel (setAll s (List.range' n cs.length) (ys.map s)))
            (m + 1) t >>= (fun s' =>
              (r3 q).denote toB fuel (setAll s (List.range' b1 cs.length) (ys.map s')) >>= K) =
          (if HasBoolBit.toBool (d := d) r.head then
              whileIterM (fun acc => body.denoteM E fuel (hvAppend acc V)) m r.tail
            else pure r.tail) >>= fun acc => k.denoteM E fuel (hvAppend acc V) >>= K' := by
      intro m
      induction m with
      | zero =>
        intro t r ht hr
        cases r with | cons b acc =>
        simp only [List.map_cons, valList, List.cons.injEq] at hr
        by_cases hbt : HasBoolBit.toBool (d := d) b = true
        · simp only [iter, hr.1, htoB, hbt, HVector.head, ↓reduceIte, whileIterM, effectOf_out,
            hZero, hZeroR]
        · simp only [iter, hr.1, htoB, hbt, HVector.head, HVector.tail, Bool.false_eq_true,
            ↓reduceIte, pure_bind, hr.2]
          exact hcont acc
      | succ m ih =>
        intro t r ht hr
        cases r with | cons b acc =>
        simp only [List.map_cons, valList, List.cons.injEq] at hr
        by_cases hbt : HasBoolBit.toBool (d := d) b = true
        · simp only [iter, hr.1, htoB, hbt, HVector.head, HVector.tail, ↓reduceIte, whileIterM,
            bind_assoc, hr.2]
          exact hG t ht acc _ _ fun t' r' h1 h2 => ih t' r' h1 h2
        · simp only [iter, hr.1, htoB, hbt, HVector.head, HVector.tail, Bool.false_eq_true,
            ↓reduceIte, pure_bind, hr.2]
          exact hcont acc
    have hW : ∀ m : ℕ,
        (b3 .done).denote toB fuel
            (setAll s (List.range' n cs.length) (valList (Expr.lookupArgs inits V))) >>=
          (fun s₁ => iter (fun s => toB (s fl))
            (fun s => (b3 .done).denote toB fuel (setAll s (List.range' n cs.length) (ys.map s)))
            m s₁ >>= fun s' =>
              (r3 q).denote toB fuel (setAll s (List.range' b1 cs.length) (ys.map s')) >>= K) =
          whileIterM (fun acc => body.denoteM E fuel (hvAppend acc V)) m
            (Expr.lookupArgs inits V) >>= fun acc => k.denoteM E fuel (hvAppend acc V) >>= K' := by
      intro m
      cases m with
      | zero => simp only [iter, whileIterM, effectOf_out, hZero, hZeroR]
      | succ m =>
        simp only [whileIterM, bind_assoc]
        exact hG s (fun _ _ => rfl) _ _ _ fun t' r h1 h2 => hL m t' r h1 h2
    simp only [Prog.denote, NFProg.denoteM_whileLoop, bind_assoc, pure_bind, List.headD_cons,
      List.tail_cons, hco, hcp, hci', hcy', hcx']
    exact hW fuel
  | call g args k => intro ρ n n' ns f h; simp [eraseGo] at h

/-- **The erasure keeps the denotation.** At a store that holds the valuation at the names of
    `ρ`, which are below the next unused name, the erased program read at the result names runs
    as the program, when the out-of-fuel computation is a left and a right zero. -/
theorem eraseGo_denote [DialectSignature d] [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d]
    [DecidableEq d.Ty] {M : Type → Type} [Monad M] [LawfulMonad M] [FuelOut M]
    (hZero : ∀ {α β : Type} (k : α → M β), (FuelOut.out : M α) >>= k = FuelOut.out)
    (hZeroR : ∀ {α β : Type} (m : M α), (m >>= fun _ => (FuelOut.out : M β)) = FuelOut.out)
    [DialectDenoteM d M] (tyMap : d.Ty → Ty) (toB : SVal d → Bool)
    (htoB : ∀ b : ⟦HasBitType.bit (d := d)⟧, toB ⟨_, b⟩ = HasBoolBit.toBool (d := d) b)
    (E : CallEnvM d M) (fuel : ℕ) {Γ : Ctxt d} {ts : List d.Ty} (p : NFProg d Γ ts)
    (ρ : List ℕ) (n n' : ℕ) (ns : List ℕ) (f : Prog d.Op → Prog d.Op)
    (h : eraseGo tyMap p ρ n = some (n', ns, f)) (V : Valuation Γ) (s : ℕ → SVal d)
    (hρ : ρ.map s = valList V) (hfresh : ∀ x ∈ ρ, x < n) :
    letI := effectOf M
    letI := opDenoteOfDialect d M
    (fun s' : ℕ → SVal d => ns.map s') <$> (f .done).denote toB fuel s =
      valList <$> p.denoteM E fuel V := by
  have := eraseGo_denoteK hZero hZeroR tyMap toB htoB E fuel p ρ n n' ns f h V s hρ hfresh .done
    (fun s' => pure (ns.map s')) (fun r => pure (valList r)) fun s' r _ hr => by
      simp [Prog.denote, hr]
  simpa [map_eq_bind_pure_comp] using this

end Erase

end CatCrypt.Quantum.Dialect
