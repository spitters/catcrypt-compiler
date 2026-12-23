/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.RelationalCompile
public import CatCrypt.Crypto.SecureCompilation.RelationalCompileHigh
public import CatCrypt.Crypto.SecureCompilation.RelationalFront
public import CatCrypt.Crypto.SecureCompilation.Ascent.BytesOfCorres
public import RefinementWP
public import CatCryptCore.Refinement.WRPParam

/-!
# The relational compilers as refinement squares

The judgements of the relational compilers are stated as refinements `RefinementWP.Refines` of
an abstract program by a concrete program along a concretization.

* A continuation-passing fragment of `RelationalCompile` is the monotone predicate transformer
  `fragPT` on pairs of an environment and a valuation, indexed by their context.
  `RelationalCompile.Refines spec frag` is the refinement of the update `stepPT spec` by
  `fragPT frag` along the readout `readView` (`refines_iff_wrp`). The transformer of a
  sequence of two fragments is above the sequence of their transformers (`fragPT_seq`), so a
  refinement by the sequence of the transformers is a refinement by the sequenced fragment
  (`Refines.of_wp_le`).
* A fragment of `RelationalCompileHigh` is the transformer `ffragPT` on valuations indexed by
  their context, and `FRefines spec frag` is the refinement of `fstepPT spec` by `ffragPT frag`
  along the identity (`frefines_iff_wrp`, `ffragPT_seq`).
* A `RelationalFront.RealizedKernel` gives a registered square `Transfer.RelatedBinOp`
  (`RealizedKernel.relatedBinOp`) and the refinement of `pure (op a b)` by the pure program of
  the denotation of its emitted `Com` at the encoding relation (`realizedKernel_square`).
* `Hax.Ascent.FnCorres bi e entry G f` is the refinement of the guarded function `fnProg G f`
  by the eventual run `evalPT bi e` of the body, at the entry relation and the return relation
  `v = enc b` (`fnCorres_iff_refines`).

## Main definitions

* `fragPT`, `stepPT`, `viewRel`: the concrete program, abstract program and state relation of
  a fragment over `jasminDialect`.
* `ffragPT`, `fstepPT`: the same over `fieldDialect`.
* `evalPT`, `fnProg`, `entryRel`: the same for a reified `ImpExpr` body.

## Main results

* `refines_iff_wrp`, `frefines_iff_wrp`, `fnCorres_iff_refines`: the bridges.
* `fragPT_seq`, `ffragPT_seq`: sequencing of fragments against sequencing of transformers.
* `realizedKernel_square`: the square of a realized kernel.
* `Demo.dotFrag_refines_wrp`: the dot-product kernel of `RelationalCompileHigh` by `wrp_steps`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.RelationalWRP

open RefinementWP Std.WP Lean.Order
open CatCrypt.Crypto.SecureCompilation.VIR

/-! ## Fragments over `jasminDialect` -/

section Jasmin

open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.Sha2Emit
open CatCrypt.Crypto.SecureCompilation.RelationalCompile (View readView StateStep)

/-- The state of a fragment: a context with a builder environment and a valuation over it. -/
abbrev FragState (w : Nat) : Type :=
  Σ Γ : Ctxt jasminDialect, Env w Γ × Ctxt.Valuation Γ

/-- A continuation-passing fragment at word size `w` and return type `s`. -/
abbrev Frag (w : Nat) (s : JasminTy) : Type :=
  {Γ : Ctxt jasminDialect} → Env w Γ → SCont w s → Com jasminDialect Γ s

/-- The sequence of two fragments: the second is the continuation of the first. -/
abbrev Frag.seq {w : Nat} {s : JasminTy} (frag₁ frag₂ : Frag w s) : Frag w s :=
  fun e k => frag₁ e (fun e' => frag₂ e' k)

variable {w : Nat} {s : JasminTy}

/-- The program of a fragment as a monotone predicate transformer: it establishes `Q` at
    `(e, V)` when, for every continuation `k`, the fragment under `k` denotes `k` at some
    environment and valuation that satisfy `Q`. -/
def fragPT (frag : Frag w s) : MonoPT (FragState w) Unit where
  trans Q st := ∀ k : SCont w s, ∃ (Γ' : Ctxt jasminDialect) (envF : Env w Γ')
    (VF : Ctxt.Valuation Γ'),
    (frag st.2.1 k).denote st.2.2 = (k envF).denote VF ∧ Q () ⟨Γ', envF, VF⟩
  mono Q Q' h st H k := by
    obtain ⟨Γ', envF, VF, he, hq⟩ := H k
    exact ⟨Γ', envF, VF, he, h _ _ hq⟩

/-- The weakest precondition of `fragPT` (the unfolding lemma of `fragPT`). -/
theorem wp_fragPT_apply (frag : Frag w s) (Q : Unit → FragState w → Prop) (E : Unit)
    (st : FragState w) :
    wp (fragPT frag) Q E st ↔ ∀ k : SCont w s, ∃ (Γ' : Ctxt jasminDialect) (envF : Env w Γ')
      (VF : Ctxt.Valuation Γ'),
      (frag st.2.1 k).denote st.2.2 = (k envF).denote VF ∧ Q () ⟨Γ', envF, VF⟩ := by
  rw [MonoPT.wp_apply_eq]
  exact Iff.rfl

/-- The abstract program of a total update `f` of the abstract state. -/
def stepPT {A : Type} (f : A → A) : MonoPT A Unit :=
  optD fun a => some ((), f a)

/-- The state relation of the fragments: the abstract view is the readout of the environment
    and the valuation. -/
def viewRel (w : Nat) : FragState w → View w → Prop :=
  fun st vw => readView st.2.1 st.2.2 = vw

/-- `RelationalCompile.Refines spec frag` is the refinement of the update `stepPT spec` by the
    program `fragPT frag` of the fragment along the readout relation. -/
theorem refines_iff_wrp (spec : StateStep w) (frag : Frag w s) :
    RelationalCompile.Refines spec frag ↔
      RefinementWP.Refines top (Concretization.ofStateRel (viewRel w))
        (fun _ : Unit => (bot : Unit)) (fragPT frag) (stepPT spec) (fun _ _ _ => True) := by
  constructor
  · intro h
    refine wrp_intro fun Qa Ea st hs => ?_
    rw [meet_apply, meet_prop_eq_and] at hs
    obtain ⟨_, a, ha, hq⟩ := hs
    refine (wp_fragPT_apply ..).2 fun k => ?_
    obtain ⟨Γ', envF, VF, he, hv⟩ := h st.2.1 st.2.2 k
    refine ⟨Γ', envF, VF, he, (Concretization.post_apply ..).2 ⟨(), trivial, _, rfl, ?_⟩⟩
    grind [viewRel, stepPT, wp_optD_apply]
  · intro h Γ e V k
    have h1 := wrp_transport h (fun _ vw => vw = spec (readView e V)) () ⟨Γ, e, V⟩
    rw [meet_apply, meet_prop_eq_and] at h1
    obtain ⟨Γ', envF, VF, he, hpost⟩ := (wp_fragPT_apply ..).1
      (h1 ⟨by simp only [top_apply, top_prop_eq], _, rfl, by rw [stepPT, wp_optD_apply]⟩) k
    obtain ⟨_, _, a', hs', ha'⟩ := (Concretization.post_apply ..).1 hpost
    exact ⟨Γ', envF, VF, he, hs'.trans ha'⟩

/-- The transformer of a sequence of two fragments is above the sequence of their
    transformers. -/
theorem fragPT_seq (frag₁ frag₂ : Frag w s) (Q : Unit → FragState w → Prop) (E : Unit) :
    wp (fragPT frag₁ >>= fun _ => fragPT frag₂) Q E ⊑ wp (fragPT (frag₁.seq frag₂)) Q E := by
  intro st H
  rw [WPMonadExact.wp_bind_eq] at H
  refine (wp_fragPT_apply ..).2 fun k => ?_
  obtain ⟨Γ₁, env₁, V₁, he₁, H₂⟩ := (wp_fragPT_apply ..).1 H (fun e' => frag₂ e' k)
  obtain ⟨Γ₂, env₂, V₂, he₂, hq⟩ := (wp_fragPT_apply ..).1 H₂ k
  exact ⟨Γ₂, env₂, V₂, he₁.trans he₂, hq⟩

/-- `RelationalCompile.Refines.seq` by horizontal pasting of the two squares. -/
theorem refines_seq_of_wrp {spec₁ spec₂ : StateStep w} {frag₁ frag₂ : Frag w s}
    (h₁ : RelationalCompile.Refines spec₁ frag₁) (h₂ : RelationalCompile.Refines spec₂ frag₂) :
    RelationalCompile.Refines (fun vw => spec₂ (spec₁ vw)) (frag₁.seq frag₂) := by
  rw [refines_iff_wrp] at h₁ h₂ ⊢
  refine Refines.of_wp_le (fragPT_seq frag₁ frag₂) ?_
  change RefinementWP.Refines top _ _ _ (stepPT spec₁ >>= fun _ => stepPT spec₂) _
  exact RefinementWP.Refines.seq _ h₁ fun _ _ => h₂.mono (le_top _) fun _ _ => PartialOrder.rel_refl

end Jasmin

/-! ## Fragments over `fieldDialect` -/

section Field

open CatCrypt.Crypto.SecureCompilation.VIR.FieldDialect
open CatCrypt.Crypto.SecureCompilation.RelationalCompileHigh

/-- The state of a field fragment: a context with a valuation over it. -/
abbrev FState : Type := Σ Γ : Ctxt fieldDialect, Ctxt.Valuation Γ

variable {Γ Δ Δ₂ : Ctxt fieldDialect}

/-- The program of a field fragment from `Γ` to `Δ` as a monotone predicate transformer: at a
    valuation `V` over `Γ` it establishes `Q` when, for every continuation `k`, the fragment
    under `k` denotes `k` at some valuation over `Δ` that satisfies `Q`. At a valuation over
    another context it establishes nothing. -/
def ffragPT (frag : FFrag Γ Δ) : MonoPT FState Unit where
  trans Q st := ∃ h : st.1 = Γ, ∀ (s : FieldTy) (k : Com fieldDialect Δ s), ∃ V' : FView Δ,
    (frag k).denote (h ▸ st.2) = k.denote V' ∧ Q () ⟨Δ, V'⟩
  mono Q Q' hQ st := by
    rintro ⟨h, H⟩
    refine ⟨h, fun s k => ?_⟩
    obtain ⟨V', he, hq⟩ := H s k
    exact ⟨V', he, hQ _ _ hq⟩

/-- The weakest precondition of `ffragPT` (the unfolding lemma of `ffragPT`). -/
theorem wp_ffragPT_apply (frag : FFrag Γ Δ) (Q : Unit → FState → Prop) (E : Unit)
    (st : FState) :
    wp (ffragPT frag) Q E st ↔ ∃ h : st.1 = Γ, ∀ (s : FieldTy) (k : Com fieldDialect Δ s),
      ∃ V' : FView Δ, (frag k).denote (h ▸ st.2) = k.denote V' ∧ Q () ⟨Δ, V'⟩ := by
  rw [MonoPT.wp_apply_eq]
  exact Iff.rfl

/-- The abstract program of a state step from `Γ` to `Δ`: at a valuation `V` over `Γ` it
    establishes `Q` when `Q` holds at `spec V`. -/
def fstepPT (spec : FStateStep Γ Δ) : MonoPT FState Unit where
  trans Q st := ∃ h : st.1 = Γ, Q () ⟨Δ, spec (h ▸ st.2)⟩
  mono _ _ hQ _ := fun ⟨h, hq⟩ => ⟨h, hQ _ _ hq⟩

/-- The weakest precondition of `fstepPT` (the unfolding lemma of `fstepPT`). -/
theorem wp_fstepPT_apply (spec : FStateStep Γ Δ) (Q : Unit → FState → Prop) (E : Unit)
    (st : FState) :
    wp (fstepPT spec) Q E st ↔ ∃ h : st.1 = Γ, Q () ⟨Δ, spec (h ▸ st.2)⟩ := by
  rw [MonoPT.wp_apply_eq]
  exact Iff.rfl

/-- `FRefines spec frag` is the refinement of the step `fstepPT spec` by the program
    `ffragPT frag` of the fragment along the identity. -/
theorem frefines_iff_wrp (spec : FStateStep Γ Δ) (frag : FFrag Γ Δ) :
    FRefines spec frag ↔
      RefinementWP.Refines top (Concretization.id (APred := FState → Prop))
        (fun e : Unit => e) (ffragPT frag) (fstepPT spec) (fun _ _ _ => True) := by
  constructor
  · intro h
    refine wrp_intro fun Qa Ea st hs => ?_
    rw [meet_apply, meet_prop_eq_and] at hs
    obtain ⟨Γ', V⟩ := st
    have hpre : wp (fstepPT spec) Qa Ea ⟨Γ', V⟩ := hs.2
    obtain ⟨hΓ, hq⟩ := (wp_fstepPT_apply ..).1 hpre
    subst hΓ
    exact (wp_ffragPT_apply ..).2 ⟨rfl, fun s k =>
      ⟨spec V, h V k, (Concretization.post_apply ..).2 ⟨(), trivial, hq⟩⟩⟩
  · intro h s V k
    have h1 := wrp_transport h (fun _ st' => st' = ⟨Δ, spec V⟩) () ⟨Γ, V⟩
    rw [meet_apply, meet_prop_eq_and] at h1
    have hpre : wp (fstepPT spec) (fun _ st' => st' = ⟨Δ, spec V⟩) () ⟨Γ, V⟩ :=
      (wp_fstepPT_apply ..).2 ⟨rfl, rfl⟩
    obtain ⟨_, H⟩ := (wp_ffragPT_apply ..).1 (h1 ⟨by simp only [top_apply, top_prop_eq], hpre⟩)
    obtain ⟨V', he, hpost⟩ := H s k
    obtain ⟨_, _, hV⟩ := (Concretization.post_apply ..).1 hpost
    cases hV
    exact he

/-- The transformer of a sequence of two field fragments is above the sequence of their
    transformers. -/
theorem ffragPT_seq (frag₁ : FFrag Γ Δ) (frag₂ : FFrag Δ Δ₂) (Q : Unit → FState → Prop)
    (E : Unit) :
    wp (ffragPT frag₁ >>= fun _ => ffragPT frag₂) Q E ⊑
      wp (ffragPT (Δ := Δ₂) (fun {s} k => frag₁ (frag₂ (s := s) k))) Q E := by
  intro st H
  rw [WPMonadExact.wp_bind_eq] at H
  obtain ⟨h, H⟩ := (wp_ffragPT_apply ..).1 H
  refine (wp_ffragPT_apply ..).2 ⟨h, fun s k => ?_⟩
  obtain ⟨V₁, he₁, H₁⟩ := H s (frag₂ k)
  obtain ⟨_, H₂⟩ := (wp_ffragPT_apply ..).1 H₁
  obtain ⟨V₂, he₂, hq⟩ := H₂ s k
  exact ⟨V₂, he₁.trans he₂, hq⟩

/-- The abstract sequence of two steps is the step of their composite. -/
theorem wp_fstepPT_seq (spec₁ : FStateStep Γ Δ) (spec₂ : FStateStep Δ Δ₂)
    (Q : Unit → FState → Prop) (E : Unit) :
    wp (fstepPT (fun V => spec₂ (spec₁ V))) Q E ⊑
      wp (fstepPT spec₁ >>= fun _ => fstepPT spec₂) Q E := by
  intro st H
  obtain ⟨h, hq⟩ := (wp_fstepPT_apply ..).1 H
  rw [WPMonadExact.wp_bind_eq]
  exact (wp_fstepPT_apply ..).2 ⟨h, (wp_fstepPT_apply ..).2 ⟨rfl, hq⟩⟩

/-- The compilation lemma of one field operation, registered for `wrp_step`. -/
instance bindOp_call (op : FieldOp)
    (args : HVector (fun ty => Ctxt.Var Γ ty) (DialectSignature.sig (d := fieldDialect) op)) :
    RefinesCall (ffragPT (bindOp op args)) (fstepPT (fOpStep op args))
      (Concretization.id (APred := FState → Prop)) (fun e : Unit => e) True
      (fun _ _ _ => True) :=
  ⟨fun _ => (frefines_iff_wrp _ _).1 (FRefines.fieldOp op args)⟩

namespace Demo

open CatCrypt.Crypto.SecureCompilation.RelationalCompileHigh.Demo

/-- The three bindings of the dot-product kernel refine its three state steps: the sequence of
    the registered compilation lemmas, by `wrp_steps`. -/
theorem dotFrag_refines_wrp (p : Nat) :
    RefinementWP.Refines top (Concretization.id (APred := FState → Prop)) (fun e : Unit => e)
      (ffragPT (bindOp (.fMul p) (.cons (va (p := p)) (.cons vb .nil))) >>= fun _ =>
        ffragPT (Γ := FieldTy.fp p :: Γ₀ p)
          (bindOp (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil))) >>= fun _ =>
        ffragPT (Γ := FieldTy.fp p :: FieldTy.fp p :: Γ₀ p)
          (bindOp (.fAdd p) (.cons (.there .here) (.cons .here .nil))))
      (fstepPT (fOpStep (.fMul p) (.cons (va (p := p)) (.cons vb .nil))) >>= fun _ =>
        fstepPT (Γ := FieldTy.fp p :: Γ₀ p)
          (fOpStep (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil))) >>= fun _ =>
        fstepPT (Γ := FieldTy.fp p :: FieldTy.fp p :: Γ₀ p)
          (fOpStep (.fAdd p) (.cons (.there .here) (.cons .here .nil))))
      (fun _ _ _ => True) := by
  wrp_steps

/-- `RelationalCompileHigh.Demo.dotFrag_refines` from the refinement of the three bindings:
    the sequenced fragment is above the sequence of the transformers, and the composite step
    is below the sequence of the steps. -/
theorem dotFrag_refines_of_wrp (p : Nat) : FRefines (dotStep p) (dotFrag p) := by
  rw [frefines_iff_wrp]
  refine Refines.of_wp_le ?_ (Refines.of_abs_wp_le ?_ (dotFrag_refines_wrp p))
  · intro Q E st H
    refine ffragPT_seq (Γ := Γ₀ p) (bindOp (.fMul p) (.cons (va (p := p)) (.cons vb .nil)))
      (fun {s} k => bindOp (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil))
        (bindOp (.fAdd p) (.cons (.there .here) (.cons .here .nil)) k)) Q E st ?_
    rw [WPMonadExact.wp_bind_eq] at H ⊢
    exact WP.wp_monotone_post
      (fun _ => ffragPT_seq (Γ := FieldTy.fp p :: Γ₀ p)
        (bindOp (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil)))
        (bindOp (.fAdd p) (.cons (.there .here) (.cons .here .nil))) Q E) st H
  · intro Q E st H
    rw [WPMonadExact.wp_bind_eq]
    refine WP.wp_monotone_post
      (fun _ => wp_fstepPT_seq (Γ := FieldTy.fp p :: Γ₀ p)
        (fOpStep (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil)))
        (fOpStep (.fAdd p) (.cons (.there .here) (.cons .here .nil))) Q E) st ?_
    rw [← WPMonadExact.wp_bind_eq]
    exact wp_fstepPT_seq (Γ := Γ₀ p) (fOpStep (.fMul p) (.cons (va (p := p)) (.cons vb .nil)))
      (fun V => fOpStep (.fAdd p) (.cons (.there .here) (.cons .here .nil))
        (fOpStep (.fMul p) (.cons (.there vc) (.cons (.there vd) .nil)) V)) Q E st H

end Demo

end Field

/-! ## Realized kernels -/

section Kernel

open CatCrypt.Crypto.SecureCompilation.RelationalFront
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Refinement.WRPParam

universe u w w'

variable {A : Type} {op : A → A → A}

/-- The realization of a realized kernel as a registered square of ParamTransfer. -/
theorem _root_.CatCrypt.Crypto.SecureCompilation.RelationalFront.RealizedKernel.relatedBinOp
    (R : RealizedKernel op) :
    Transfer.RelatedBinOp R.realization.enc op R.bop :=
  ⟨R.realization.commutes⟩

variable {mc ma : Type → Type u} [Monad mc] [Monad ma] {CPred APred : Type w}
  {CE AE : Type w'} [Assertion CPred] [Assertion APred] [Assertion CE] [Assertion AE]
  [WPMonad mc CPred CE] [WPMonad ma APred AE] [Heyting CPred] [WPMonadExact ma]

/-- The square of a realized kernel: the pure program of the denotation of the emitted `Com`
    at the encodings of `a` and `b` refines `pure (op a b)` at the encoding relation. -/
theorem realizedKernel_square (R : RealizedKernel op) (γ : Concretization CPred APred)
    (eps : AE → CE) {x y : BitVec 64} {a b : A} (ha : R.realization.enc a = x)
    (hb : R.realization.enc b = y) :
    RefinementWP.Refines top γ eps
      (pure (Com.denote R.com (.cons y (.cons x .nil))) : mc (BitVec 64))
      (pure (op a b) : ma A)
      (fun c v => CompleteLattice.ofProp (encRelC R.realization.enc c v)) := by
  rw [R.com_denotes_bop]
  have := R.relatedBinOp
  exact refines_pure_binOp R.realization.enc γ eps ha hb

end Kernel

/-! ## Function correspondences of the ascent -/

section Ascent

open _root_.Hax _root_.Hax.Ascent

variable {A β : Type}

/-- The eventual run of an `ImpExpr` body as a monotone predicate transformer: it establishes
    `Q` at `env` when, from some fuel on, the run from `env` returns a value and an environment
    that satisfy `Q`. -/
def evalPT (bi : Builtins) (e : ImpExpr) : MonoPT Hax.Env Value where
  trans Q env := ∃ v env', Eval bi e env v env' ∧ Q v env'
  mono _ _ h _ := fun ⟨v, env', hE, hq⟩ => ⟨v, env', hE, h _ _ hq⟩

open Classical in
/-- The abstract program of a function `f` under the guard `G`, on an argument with a flag
    that is set by the call: the call returns `f a` when `G a` holds and the flag is clear. -/
noncomputable def fnProg (G : A → Prop) (f : A → β) : MonoPT (A × Bool) β :=
  optD fun x => if G x.1 ∧ x.2 = false then some (f x.1, (x.1, true)) else none

/-- The entry relation: before the call the environment is the entry environment of the
    argument; after the call it is unconstrained. -/
def entryRel (entry : A → Hax.Env) : Hax.Env → A × Bool → Prop :=
  fun env x => x.2 = true ∨ env = entry x.1

/-- `FnCorres bi e entry G f` is the refinement of the guarded function `fnProg G f` by the
    eventual run of the body `e`, at the entry relation and the return relation `v = enc b`. -/
theorem fnCorres_iff_refines [HaxEnc β] (bi : Builtins) (e : ImpExpr) (entry : A → Hax.Env)
    (G : A → Prop) (f : A → β) :
    FnCorres bi e entry G f ↔
      RefinementWP.Refines top (Concretization.ofStateRel (entryRel entry))
        (fun _ : Unit => (bot : Unit)) (evalPT bi e) (fnProg G f)
        (fun v b _ => v = enc b) := by
  refine Iff.trans ?_ (refines_optD_iff (T := Eval bi e) (Rv := fun b v => v = enc b)
    (evalPT bi e) fun Q s => by rw [MonoPT.wp_apply_eq]; exact Iff.rfl).symm
  constructor
  · intro h env x p hx hp
    obtain ⟨a, d⟩ := x
    split at hp
    · rename_i hG
      cases hp
      rcases hx with hd | rfl
      · exact absurd (hd.symm.trans hG.2) (by decide)
      · obtain ⟨f₀, hrun⟩ := h a hG.1
        have hv := hrun f₀ le_rfl
        exact ⟨_, (denote' bi f₀ e (entry a)).2, ⟨f₀, fun fuel hf => by
          rw [denote'_val_mono bi hv hf]
          exact Prod.ext hv rfl⟩, rfl, Or.inl rfl⟩
    · cases hp
  · intro h a hG
    obtain ⟨v, env', ⟨f₀, hrun⟩, hv, _⟩ :=
      h (entry a) (a, false) (f a, (a, true)) (Or.inr rfl) (by simp [hG])
    exact ⟨f₀, fun fuel hf => by rw [hrun fuel hf, hv]⟩

end Ascent

end CatCrypt.Crypto.SecureCompilation.RelationalWRP
