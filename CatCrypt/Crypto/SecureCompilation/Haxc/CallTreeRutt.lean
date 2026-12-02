/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkContract
public import CatCryptCore.Container.HFreeRelITree

/-!
# Finite call trees embedded in the interaction trees of PolyFun

The finite call tree `CallTree E R` of the chain of `compileA` embeds in the coinductive
interaction tree `_root_.ITree (sigPF E) R` of PolyFun: an event signature is a polynomial functor,
a leaf is a `pure` node and an event is a `query` node. The embedding `toITree` has no silent
steps, commutes with sequencing and is injective.

A call tree `CallTree E R` is the free monad `PFunctor.FreeM (sigPF E) R`. An event relation `RE`
and an answer relation `RA` form the signature relation `toSigRel RE RA` between `sigPF E₁` and
`sigPF E₂`, and `Rutt` at the empty failure predicate is the heterogeneous lift
`HFreeRel (toSigRel RE RA)` of the leaf relation.

On the images of finite trees the relation up to tau `ITree.CrossSignatureWeakBisim` is the
fragment of `Rutt` without failed source leaves: `Rutt` at the empty failure predicate is
equivalent to `CrossSignatureWeakBisim` of the images, at the event, answer and leaf relations
that `Rutt` carries. Bisimilar images give `RuttS` at every source handler and failure predicate.

## Main definitions

* `toITree`: the embedding of finite call trees in interaction trees.
* `toSigRel`: the signature relation given by an event and an answer relation.
* `sigRel`: the relation of event signatures of `toSigRel`.

## Main results

* `toITree_bind`: the embedding commutes with sequencing.
* `toITree_injective`: the embedding is injective.
* `rutt_false_iff_hFreeRel`: `Rutt` at the empty failure predicate is `HFreeRel`.
* `rutt_iff_crossSignatureWeakBisim`: `Rutt` at the empty failure predicate is
  `CrossSignatureWeakBisim` of the images.
* `ruttS_of_crossSignatureWeakBisim`: bisimilar images are related by `RuttS`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.CallTreeRutt

open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.TargetCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkContract
open _root_.ITree (CrossSignatureWeakBisim EventSignatureRel)
open PFunctor (SigRel HFreeRel)

/-! ## The embedding -/

/-- The interaction tree of a finite call tree: PolyFun's tau-free embedding
    `PFunctor.FreeM.toITree` of the free-monad program. -/
def toITree {E : EventSig} {R : Type} (t : CallTree E R) : _root_.ITree (sigPF E) R :=
  PFunctor.FreeM.toITree t

/-- A leaf is a `pure` node. -/
@[simp] theorem toITree_ret {E : EventSig} {R : Type} (r : R) :
    toITree (.ret r : CallTree E R) = _root_.ITree.pure r :=
  PFunctor.FreeM.toITree_pure r

/-- An event is a `query` node. -/
@[simp] theorem toITree_vis {E : EventSig} {R : Type} (e : E.Event) (c : E.Resp e → CallTree E R) :
    toITree (.vis e c) = _root_.ITree.query (F := sigPF E) e (fun a => toITree (c a)) :=
  PFunctor.FreeM.toITree_liftBind (E := sigPF E) e c

/-- The embedding commutes with sequencing. -/
theorem toITree_bind {E : EventSig} {α β : Type} (t : CallTree E α) (k : α → CallTree E β) :
    toITree (t.bind k) = _root_.ITree.bind (toITree t) (fun a => toITree (k a)) := by
  induction t with
  | ret a => simp only [CallTree.bind, toITree_ret, _root_.ITree.bind_pure_left]
  | vis e c ih =>
    simp only [CallTree.bind, toITree_vis]
    exact (congrArg (_root_.ITree.query (F := sigPF E) e) (funext ih)).trans
      (_root_.ITree.bind_query (F := sigPF E) e (fun a => toITree (c a)) _).symm

/-- The signature relation between `sigPF E₁` and `sigPF E₂` given by a relation on events and
    a relation on answers. -/
def toSigRel {E₁ E₂ : EventSig} (RE : E₁.Event → E₂.Event → Prop)
    (RA : (e₁ : E₁.Event) → (e₂ : E₂.Event) → E₁.Resp e₁ → E₂.Resp e₂ → Prop) :
    SigRel (sigPF E₁) (sigPF E₂) where
  pos := RE
  dir := RA

/-- The relation of event signatures given by a relation on events and a relation on answers:
    the signature relation `toSigRel RE RA` as a relation of event signatures. -/
def sigRel {E₁ E₂ : EventSig} (RE : E₁.Event → E₂.Event → Prop)
    (RA : (e₁ : E₁.Event) → (e₂ : E₂.Event) → E₁.Resp e₁ → E₂.Resp e₂ → Prop) :
    EventSignatureRel (sigPF E₁) (sigPF E₂) :=
  (toSigRel RE RA).toEventSignatureRel

/-! ## The relations on images of finite trees -/

section Relation

variable {E₁ E₂ : EventSig} {R₁ R₂ : Type} {RE : E₁.Event → E₂.Event → Prop}
  {RA : (e₁ : E₁.Event) → (e₂ : E₂.Event) → E₁.Resp e₁ → E₂.Resp e₂ → Prop}
  {RR : R₁ → R₂ → Prop}

/-- **`Rutt` at the empty failure predicate is the heterogeneous lift** of the leaf relation
    along `toSigRel RE RA`. -/
theorem rutt_false_iff_hFreeRel {t₁ : CallTree E₁ R₁} {t₂ : CallTree E₂ R₂} :
    Rutt RE RA RR (fun _ => False) t₁ t₂ ↔ HFreeRel (toSigRel RE RA) RR t₁ t₂ := by
  constructor
  · intro h
    induction h with
    | ret h => exact HFreeRel.pure h
    | fail h => exact h.elim
    | vis he _ ih => exact HFreeRel.liftBind he ih
  · intro h
    induction h with
    | pure h => exact Rutt.ret h
    | liftBind he _ ih => exact Rutt.vis he ih

/-- **`Rutt` at the empty failure predicate is `CrossSignatureWeakBisim` of the images**, at the
    event, answer and leaf relations that `Rutt` carries. -/
theorem rutt_iff_crossSignatureWeakBisim {t₁ : CallTree E₁ R₁} {t₂ : CallTree E₂ R₂} :
    Rutt RE RA RR (fun _ => False) t₁ t₂ ↔
      CrossSignatureWeakBisim (sigRel RE RA) RR (toITree t₁) (toITree t₂) :=
  rutt_false_iff_hFreeRel.trans PFunctor.hFreeRel_iff_crossSignatureWeakBisim_toITree

/-- `Rutt` at the empty failure predicate gives `CrossSignatureWeakBisim` of the images. -/
theorem crossSignatureWeakBisim_of_rutt {t₁ : CallTree E₁ R₁} {t₂ : CallTree E₂ R₂}
    (h : Rutt RE RA RR (fun _ => False) t₁ t₂) :
    CrossSignatureWeakBisim (sigRel RE RA) RR (toITree t₁) (toITree t₂) :=
  rutt_iff_crossSignatureWeakBisim.1 h

/-- `CrossSignatureWeakBisim` of the images gives `Rutt` at the empty failure predicate. -/
theorem rutt_of_crossSignatureWeakBisim {t₁ : CallTree E₁ R₁} {t₂ : CallTree E₂ R₂}
    (h : CrossSignatureWeakBisim (sigRel RE RA) RR (toITree t₁) (toITree t₂)) :
    Rutt RE RA RR (fun _ => False) t₁ t₂ :=
  rutt_iff_crossSignatureWeakBisim.2 h

/-- **Bisimilar images are related by `RuttS`**, at every source handler and every failure
    predicate. -/
theorem ruttS_of_crossSignatureWeakBisim (h₁ : ∀ e : E₁.Event, E₁.Resp e) (Fail : R₁ → Prop)
    {t₁ : CallTree E₁ R₁} {t₂ : CallTree E₂ R₂}
    (h : CrossSignatureWeakBisim (sigRel RE RA) RR (toITree t₁) (toITree t₂)) :
    RuttS h₁ RE RA RR Fail t₁ t₂ := by
  have hr := rutt_of_crossSignatureWeakBisim h
  clear h
  induction hr with
  | ret h => exact .ret h
  | fail h => exact h.elim
  | vis he _ ih => exact .vis he ih

end Relation

/-! ## Injectivity -/

/-- `Rutt` at equal events, answers and leaves and the empty failure predicate is equality. -/
theorem eq_of_rutt_eq {E : EventSig} {R : Type} {t s : CallTree E R}
    (h : Rutt (fun e₁ e₂ => e₁ = e₂) (fun _ _ a₁ a₂ => a₁ ≍ a₂) (fun r₁ r₂ => r₁ = r₂)
      (fun _ => False) t s) : t = s := by
  induction h with
  | ret h => rw [h]
  | fail h => exact h.elim
  | vis he _ ih =>
    cases he
    congr
    funext a
    exact ih a a HEq.rfl

/-- The embedding of finite call trees in interaction trees is injective. -/
theorem toITree_injective {E : EventSig} {R : Type} :
    Function.Injective (toITree : CallTree E R → _root_.ITree (sigPF E) R) := by
  intro t s hts
  have h : CrossSignatureWeakBisim (sigRel (fun e₁ e₂ => e₁ = e₂) (fun _ _ a₁ a₂ => a₁ ≍ a₂))
      (fun r₁ r₂ => r₁ = r₂) (toITree t) (toITree s) := by
    rw [← hts]
    exact CrossSignatureWeakBisim.refl (toITree t)
  exact eq_of_rutt_eq (rutt_of_crossSignatureWeakBisim h)

end CatCrypt.Crypto.SecureCompilation.Haxc.CallTreeRutt
