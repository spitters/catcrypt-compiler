/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.VIR.NFProgM
public import CatCrypt.Crypto.SecureCompilation.VIR.EffRefines
public import CatCrypt.Crypto.SecureCompilation.VIR.NFProgMapM

/-!
# Lowering `NFProg` along a partial block lowering, as a refinement square

`NFProg.map? P hT p ren` lowers a structured program along a partial block lowering `P`. This
module states its preservation theorem for the monadic denotation `NFProg.denoteM`: the source
program runs in an abstract monad `ma`, the lowered program in a concrete monad `mc`, and the
lowered program refines the source program (`RefinementWP.Refines`) at the graph of the transport
of result tuples. The leaves are refinements too: the block of each accepted expression, the
callees of the two call environments, and the two out-of-fuel computations.

A block spliced by `spliceNF?` has no equational denotation in a general monad, since the
continuation is only given at values the block can return. Its rule `NFProg.spliceNF?_wp` is a
`wp` inequality in an exact monad (`RefinementWP.WPMonadExact`).

## Main results

* `foldlM_map`: the fold of a map in a lawful monad.
* `refines_foldlM`, `refines_whileIterM`: the refinement rules of a monadic fold and of the
  loop iteration `whileIterM`.
* `NFProg.spliceNF?_wp`: the `wp` rule of a block spliced in front of a continuation.
* `NFProg.map?_refines`: preservation of `NFProg.map?` as a refinement square.
* `refines_option_iff`, `not_refines_option_some_none`: refinement at `Option` on both sides is
  equality with the image of the source computation.
* `NFProg.map?_denoteAtM_of_refines`, `NFProg.map?_refinesAtM_of_refines`: preservation of
  `NFProg.map?` at `Option`, from refinement leaves.
* `PassChain.StepCert.ofMapRefines`: the chain certificate of `NFProgPasses.mapStep` from
  refinement leaves at `Option`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.VIR

open Ctxt (Var Valuation)
open MultiBlockLowering (hvAppend)
open BlockLoweringExtend (transArgs)
open EffRefines (graphRel)
open RefinementWP Std.WP Lean.Order

universe w w'

/-! ## 1. Folds -/

/-- The fold of a map in a lawful monad: folding `g` from `h a` is the image under `h` of
    folding `f` from `a`, when `g` at `h a` is the image of `f` at `a`. -/
theorem foldlM_map {M : Type → Type} [Monad M] [LawfulMonad M] {α β ι : Type}
    (f : α → ι → M α) (g : β → ι → M β) (h : α → β) (hfg : ∀ a i, g (h a) i = h <$> f a i) :
    ∀ (l : List ι) (a : α), l.foldlM g (h a) = h <$> l.foldlM f a := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih => simp [hfg, ih, map_bind]

/-! ## 2. Refinement rules of loops -/

section Rules

variable {mc ma : Type → Type} [Monad mc] [Monad ma] {CPred APred : Type w} {CE AE : Type w'}
  [Assertion CPred] [Assertion APred] [Assertion CE] [Assertion AE]
  [WPMonad mc CPred CE] [WPMonad ma APred AE] {γ : Concretization CPred APred} {eps : AE → CE}

/-- **The refinement rule of a monadic fold.** If each step of the concrete fold refines the
    step of the abstract fold from `r`-related accumulators, at `r`, then the folds over a list
    refine from `r`-related accumulators, at `r`. -/
theorem refines_foldlM [Heyting CPred] [WPMonadExact ma] {α α' ι : Type}
    (r : α → α' → Prop) (g : α → ι → mc α) (f : α' → ι → ma α')
    (hstep : ∀ i c a, r c a →
      Refines top γ eps (g c i) (f a i) (fun c a => CompleteLattice.ofProp (r c a))) :
    ∀ (l : List ι) (c : α) (a : α'), r c a →
      Refines top γ eps (l.foldlM g c) (l.foldlM f a)
        (fun c a => CompleteLattice.ofProp (r c a))
  | [], _, _, h => Refines.compile_pure (CompleteLattice.le_ofProp _ _ h)
  | i :: l, c, a, h => by
      simp only [List.foldlM_cons]
      exact Refines.seq _ (hstep i c a h) fun c' a' =>
        EffRefines.Refines.of_prop_pre fun h' => refines_foldlM r g f hstep l c' a' h'

variable {d d' : Dialect.{0, 0}} [TyDenote d.Ty] [HasBoolBit d] [TyDenote d'.Ty] [HasBoolBit d']
  [FuelOut mc] [FuelOut ma]

/-- **The refinement rule of the loop iteration `whileIterM`.** If the concrete step refines the
    abstract step from `r`-related accumulators at a relation `s` whose related results carry
    the same exit decision and `r`-related tails, and the two out-of-fuel computations refine at
    `r`, then the iterations refine from `r`-related accumulators at every fuel. -/
theorem refines_whileIterM [Heyting CPred] [WPMonadExact ma] {cs : List d.Ty} {cs' : List d'.Ty}
    (r : Valuation cs' → Valuation cs → Prop)
    (s : Valuation (HasBitType.bit (d := d') :: cs') → Valuation (HasBitType.bit (d := d) :: cs) →
      Prop)
    (hs : ∀ cr ar, s cr ar → HasBoolBit.toBool (d := d') cr.head =
      HasBoolBit.toBool (d := d) ar.head ∧ r cr.tail ar.tail)
    (stepc : Valuation cs' → mc (Valuation (HasBitType.bit (d := d') :: cs')))
    (stepa : Valuation cs → ma (Valuation (HasBitType.bit (d := d) :: cs)))
    (hstep : ∀ c a, r c a →
      Refines top γ eps (stepc c) (stepa a) (fun c a => CompleteLattice.ofProp (s c a)))
    (hOut : Refines top γ eps (FuelOut.out : mc (Valuation cs')) (FuelOut.out : ma (Valuation cs))
      (fun c a => CompleteLattice.ofProp (r c a))) :
    ∀ (n : Nat) (c : Valuation cs') (a : Valuation cs), r c a →
      Refines top γ eps (whileIterM (d := d') stepc n c) (whileIterM (d := d) stepa n a)
        (fun c a => CompleteLattice.ofProp (r c a))
  | 0, _, _, _ => hOut
  | n + 1, c, a, h => by
      refine Refines.seq _ (hstep c a h) fun cr ar =>
        EffRefines.Refines.of_prop_pre fun hcs => ?_
      obtain ⟨hb, ht⟩ := hs cr ar hcs
      rw [hb]
      split
      · exact refines_whileIterM r s hs stepc stepa hstep hOut n _ _ ht
      · exact Refines.compile_pure (CompleteLattice.le_ofProp _ _ ht)

end Rules

namespace NFProg

/-! ## 3. Renamings in a monad -/

section Rename

variable {d : Dialect} [TyDenote d.Ty] [DialectSignature d] {M : Type → Type} [Monad M]
  [DialectDenoteM d M]

omit [Monad M] in
/-- A renamed expression denotes in a monad what the expression denotes at a valuation the
    renaming reads back. -/
theorem Expr.denoteM_rename_ofM {Γ Δ : Ctxt d} {ren : Ctxt.Hom Γ Δ} {W : Valuation Δ}
    {W₀ : Valuation Γ} (h : RenRel ren W W₀) {t : d.Ty} (e : Expr d Γ t) :
    (e.rename ren).denoteM (M := M) W = e.denoteM W₀ := by
  obtain ⟨op, rfl, args⟩ := e
  change DialectDenoteM.denoteM op (Expr.lookupArgs (HVector.renameVars ren args) W) =
    DialectDenoteM.denoteM op (Expr.lookupArgs args W₀)
  rw [lookupArgs_renameVars_of h args]

/-- A renamed block denotes in a monad what the block denotes at a valuation the renaming
    reads back. -/
theorem Com.denoteM_rename_ofM : {Γ Δ : Ctxt d} → {t : d.Ty} → (ren : Ctxt.Hom Γ Δ) →
    (c : Com d Γ t) → (W : Valuation Δ) → (W₀ : Valuation Γ) → RenRel ren W W₀ →
    (Com.rename ren c).denoteM (M := M) W = c.denoteM W₀
  | _, _, _, ren, .ret v, W, W₀, h => by
      change pure ((ren v).lookup W) = pure (v.lookup W₀)
      rw [h v]
  | _, _, _, ren, .var e body, W, W₀, h => by
      change (e.rename ren).denoteM W >>= _ = e.denoteM W₀ >>= _
      rw [Expr.denoteM_rename_ofM h e]
      congr 1
      funext x
      exact Com.denoteM_rename_ofM _ body _ _ (h.lift x)

end Rename

/-! ## 4. Splicing a block, and the first result carried along a type equality -/

section Splice

variable {mc : Type → Type} [Monad mc] [FuelOut mc] {CPred : Type w} {CE : Type w'}
  [Assertion CPred] [Assertion CE] [WPMonad mc CPred CE]
  {d : Dialect.{0, 0}} [DialectSignature d] [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d]
  [DialectDenoteM d mc]

/-- **The splice in `wp` form.** Let the postcondition `R y` of the block entail the `wp` of
    every continuation program at `y`, at every renaming that reads back `W` and every result
    variable that holds `y`. Then the `wp` of the block at `R` entails the `wp` of every program
    the splice returns. -/
theorem spliceNF?_wp [WPMonadExact mc] (E : CallEnvM d mc) (fuel : Nat) {ts : List d.Ty}
    (Q : Valuation ts → CPred) (Ex : CE) :
    {Δ : Ctxt d} → {a : d.Ty} → (blk : Com d Δ a) →
    (k : {Δ' : Ctxt d} → Ctxt.Hom Δ Δ' → Var Δ' a → Option (NFProg d Δ' ts)) →
    (W : Valuation Δ) → (R : ⟦a⟧ → CPred) →
    (∀ (y : ⟦a⟧) {Δ' : Ctxt d} (ren : Ctxt.Hom Δ Δ') (res : Var Δ' a) (W' : Valuation Δ'),
      RenRel ren W' W → res.lookup W' = y →
      ∀ q, k ren res = some q → R y ⊑ wp (q.denoteM E fuel W') Q Ex) →
    ∀ q, spliceNF? blk k = some q →
      wp (blk.denoteM (M := mc) W) R Ex ⊑ wp (q.denoteM E fuel W) Q Ex
  | _, _, .ret v, k, W, R, hk => fun q hq => by
      change wp (pure (v.lookup W) : mc _) R Ex ⊑ _
      rw [WPMonadExact.wp_pure_eq]
      exact hk _ (fun x => x) v W (renRel_id W) rfl q hq
  | _, _, .var e blk, k, W, R, hk => by
      intro q hq
      obtain ⟨q', hq', rfl⟩ := Option.map_eq_some_iff.mp hq
      change wp (e.denoteM W >>= fun x => blk.denoteM (W.extend x)) R Ex ⊑
        wp (e.denoteM W >>= fun x => q'.denoteM E fuel (W.extend x)) Q Ex
      rw [WPMonadExact.wp_bind_eq]
      refine PartialOrder.rel_trans ?_ (WPMonad.bind_le_wp_bind _ _ _ _)
      apply WP.wp_monotone_post
      intro x
      exact spliceNF?_wp E fuel Q Ex blk _ (W.extend x) R
        (fun y {_} ren res W' h1 h2 => hk y (fun v => ren (.there v)) res W'
          (fun v => h1 (.there v)) h2) q' hq'

variable {ma : Type → Type} [Monad ma] {APred : Type w} {AE : Type w'} [Assertion APred]
  [Assertion AE] [WPMonad ma APred AE] {γ : Concretization CPred APred} {eps : AE → CE}

/-- A refinement of a program carries over to the program with its first result type carried
    along an equality of types, at a return relation that reads the carried result. -/
theorem refines_castRetHead [Heyting CPred] {Δ : Ctxt d} {a b : d.Ty} {ts : List d.Ty}
    (h : a = b) (p : NFProg d Δ (a :: ts)) (E : CallEnvM d mc) (fuel : Nat) (W : Valuation Δ)
    {α' : Type} (x : ma α') (Q : Valuation (a :: ts) → α' → CPred)
    (Q' : Valuation (b :: ts) → α' → CPred)
    (hQ : ∀ r av, Q r av ⊑ Q' (.cons (tyCast h r.head) r.tail) av)
    (hp : Refines top γ eps (p.denoteM E fuel W) x Q) :
    Refines top γ eps ((castRetHead h p).denoteM E fuel W) x Q' := by
  subst h
  refine hp.mono PartialOrder.rel_refl fun r av => ?_
  cases r
  exact hQ _ av

end Splice

/-! ## 5. Preservation -/

section MapRefines

variable {mc ma : Type → Type} [Monad mc] [Monad ma] [FuelOut mc] [FuelOut ma]
  {CPred APred : Type w} {CE AE : Type w'}
  [Assertion CPred] [Assertion APred] [Assertion CE] [Assertion AE]
  [WPMonad mc CPred CE] [WPMonad ma APred AE]
  {d d' : Dialect.{0, 0}} [DialectSignature d] [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d]
  [DialectSignature d'] [TyDenote d'.Ty] [HasWord64 d'] [HasBoolBit d']

/-- **Preservation of `NFProg.map?` as a refinement square.** Under the variable leaf, the
    binding-threading leaf and `RegionTransports`, and with refinements as the leaves for the
    block of each accepted expression (`hBlk`), the callees of the call environments (`hCall`)
    and the out-of-fuel computations (`hOut`), every program that `map?` returns at a renaming
    reading back the transported valuation refines the source program, at every fuel, at the
    graph of the transport of result tuples. -/
theorem map?_refines [Heyting CPred] [WPMonadExact ma] [WPMonadExact mc]
    [DialectDenoteM d ma] [DialectDenoteM d' mc]
    (γ : Concretization CPred APred) (eps : AE → CE)
    (P : PartialBlockLowering d d') (transTy : P.TransTy) (mapVal : P.MapVal)
    (hT : P.RegionTypes) (hVar : P.VarTransports transTy mapVal)
    (hBlk : ∀ {Γ : Ctxt d} {t : d.Ty} (e : Expr d Γ t) blk, P.lowerExprBlock? e = some blk →
      ∀ V : Valuation Γ, Refines top γ eps (blk.denoteM (M := mc) (mapVal V))
        (e.denoteM (M := ma) V) (graphRel (transTy : ⟦t⟧ → ⟦P.mapTy t⟧)))
    (hExt : P.MapValExtends transTy mapVal) (hR : P.RegionTransports hT transTy)
    (E : CallEnvM d ma) (E' : CallEnvM d' mc)
    (hCall : ∀ (f : String) (as rs : List d.Ty) (x : Valuation as),
      Refines top γ eps (E'.call f (as.map P.mapTy) (rs.map P.mapTy) (transArgs P.mapTy transTy x))
        (E.call f as rs x) (graphRel (transArgs P.mapTy transTy)))
    (hOut : ∀ {α α' : Type} (Q : α → α' → CPred),
      Refines top γ eps (FuelOut.out : mc α) (FuelOut.out : ma α') Q)
    (fuel : Nat) {Γ : Ctxt d} {ts : List d.Ty} (p : NFProg d Γ ts) :
    ∀ {Δ : Ctxt d'} (ren : Ctxt.Hom (P.mapCtx Γ) Δ) (V : Valuation Γ) (W : Valuation Δ),
      RenRel ren W (mapVal V) → ∀ q, map? P hT p ren = some q →
      Refines top γ eps (q.denoteM E' fuel W) (p.denoteM E fuel V)
        (graphRel (transArgs P.mapTy transTy)) := by
  induction p with
  | ret vs =>
      intro Δ ren V W hren q hq
      cases hq
      rw [denoteM_ret, denoteM_ret]
      exact Refines.compile_pure (CompleteLattice.le_ofProp _ _
        (lookupArgs_mapArgs_of P transTy mapVal hVar ren V W hren vs))
  | var e k ih =>
      intro Δ ren V W hren q hq
      obtain ⟨blk, hblk, hq⟩ := Option.bind_eq_some_iff.mp hq
      apply wrp_intro
      intro Qa Ea
      refine PartialOrder.rel_trans (meet_le_right _ _) ?_
      rw [denoteM_var, WPMonadExact.wp_bind_eq]
      have hB := refines_top_iff.mp (hBlk e blk hblk V)
        (fun x => wp (k.denoteM E fuel (V.extend x)) Qa Ea) Ea
      rw [← Com.denoteM_rename_ofM ren blk W (mapVal V) hren] at hB
      refine PartialOrder.rel_trans hB ?_
      refine spliceNF?_wp E' fuel _ (eps Ea) (Com.rename ren blk) _ W _
        (fun y {_} ren' res W' h1 h2 q' hq' => ?_) q hq
      unfold Concretization.post Concretization.frame FConc.post graphRel
      apply Lean.Order.iSup_le
      intro x
      rw [CompleteLattice.ofProp_meet_le_eq_imp]
      intro hx
      subst hx
      exact refines_top_iff.mp (ih (P.bodyHom ren ren' res) (V.extend x) W'
        (renRel_bodyHom P transTy mapVal hExt ren ren' res V x W W' hren h1 h2) q' hq') Qa Ea
  | forLoop count inits body k ihb ihk =>
      intro Δ ren V W hren q hq
      obtain ⟨b, hbq, hq⟩ := Option.bind_eq_some_iff.mp hq
      obtain ⟨k', hkq, rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [denoteM_forLoop, denoteM_forLoop, lookup_varTyCast, hren, hVar, hR.toNat_trans,
        lookupArgs_mapArgs_of P transTy mapVal hVar ren V W hren]
      refine Refines.seq _ (refines_foldlM (fun c a => c = transArgs P.mapTy transTy a) _ _
          (fun i c a hca => ?_) _ _ _ rfl)
        fun c a => EffRefines.Refines.of_prop_pre fun hca => ?_
      · subst hca
        rw [← hR.ofNat_trans i]
        exact ihb _ _ _ (renRel_appHom P transTy mapVal hExt _ _ _
          (renRel_liftTo P transTy mapVal hExt _ ren V W _ _ hren rfl) _ a) b hbq
      · subst hca
        exact ihk _ _ _ (renRel_appHom P transTy mapVal hExt ren V W hren _ a) k' hkq
  | ifThenElse cond thn els k iht ihe ihk =>
      intro Δ ren V W hren q hq
      obtain ⟨a, haq, hq⟩ := Option.bind_eq_some_iff.mp hq
      obtain ⟨b, hbq, hq⟩ := Option.bind_eq_some_iff.mp hq
      obtain ⟨k', hkq, rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [denoteM_ifThenElse, denoteM_ifThenElse, lookup_varTyCast, hren, hVar, hR.toBool_trans]
      refine Refines.seq (graphRel (CPred := CPred) (transArgs P.mapTy transTy)) ?_
        fun c r => EffRefines.Refines.of_prop_pre fun hcr => ?_
      · split
        · exact iht ren V W hren a haq
        · exact ihe ren V W hren b hbq
      · subst hcr
        exact ihk _ _ _ (renRel_appHom P transTy mapVal hExt ren V W hren _ r) k' hkq
  | whileLoop inits body k ihb ihk =>
      intro Δ ren V W hren q hq
      obtain ⟨b, hbq, hq⟩ := Option.bind_eq_some_iff.mp hq
      obtain ⟨k', hkq, rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [denoteM_whileLoop, denoteM_whileLoop,
        lookupArgs_mapArgs_of P transTy mapVal hVar ren V W hren]
      refine Refines.seq _ (refines_whileIterM (fun c a => c = transArgs P.mapTy transTy a)
          (fun cr ar => cr = .cons (tyCast hT.bit_eq (transTy ar.head))
            (transArgs P.mapTy transTy ar.tail))
          (fun cr ar h => by subst h; exact ⟨hR.toBool_trans _, rfl⟩) _ _
          (fun c a hca => ?_) (hOut _) fuel _ _ rfl)
        fun c a => EffRefines.Refines.of_prop_pre fun hca => ?_
      · subst hca
        refine refines_castRetHead hT.bit_eq b E' fuel _ _ _ _ (fun r av => ?_)
          (ihb _ _ _ (renRel_appHom P transTy mapVal hExt ren V W hren _ a) b hbq)
        unfold graphRel
        rw [CompleteLattice.ofProp_le_eq_imp]
        intro hr
        subst hr
        exact CompleteLattice.top_le_ofProp _ (by cases av; rfl)
      · subst hca
        exact ihk _ _ _ (renRel_appHom P transTy mapVal hExt ren V W hren _ a) k' hkq
  | call f args k ih =>
      intro Δ ren V W hren q hq
      obtain ⟨k', hkq, rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [denoteM_call, denoteM_call, lookupArgs_mapArgs_of P transTy mapVal hVar ren V W hren]
      exact Refines.seq _ (hCall f _ _ _) fun c r => EffRefines.Refines.of_prop_pre fun hcr => by
        subst hcr
        exact ih _ _ _ (renRel_appHom P transTy mapVal hExt ren V W hren _ r) k' hkq

end MapRefines

end NFProg

/-! ## 6. Refinement at `Option` -/

section OptionRefines

/-- The weakest precondition of `none` (the unfolding lemma of `wp` at `Option`). -/
theorem wp_none_option {β : Type} (Q : β → Prop) (E : Unit → Prop) :
    wp (none : Option β) Q E = E () :=
  Option.wp_apply_eq _ _ _

/-- The weakest precondition of `some` (the unfolding lemma of `wp` at `Option`). -/
theorem wp_some_option {β : Type} (b : β) (Q : β → Prop) (E : Unit → Prop) :
    wp (some b : Option β) Q E = Q b :=
  Option.wp_apply_eq _ _ _

/-- The identity concretization does not change an assertion (the unfolding lemma of
    `Concretization.id`). -/
theorem pred_id_prop (p : Prop) : (Concretization.id (APred := Prop)).pred p = p := rfl

/-- The concrete postcondition at `Prop` of the graph of `f`. -/
theorem post_id_graphRel {α α' : Type} (f : α' → α) (Qa : α' → Prop) (cv : α) :
    Concretization.id.post (graphRel f) Qa cv ↔ ∃ av, cv = f av ∧ Qa av := by
  simp [Concretization.post, Concretization.frame, FConc.post, iSup_prop_eq_exists,
    meet_prop_eq_and, graphRel, Concretization.id,
    CompleteLattice.ofProp]

/-- At `Option` on both sides, through the identity concretization and exception map,
    refinement at the graph of `f` says that the concrete computation is the image under `f`
    of the abstract one. -/
theorem refines_option_iff {α α' : Type} (f : α' → α) (c : Option α) (a : Option α') :
    Refines top (Concretization.id (APred := Prop)) (fun e => e) c a (graphRel f) ↔
      c = a.map f := by
  rw [refines_top_iff]
  constructor
  · intro h
    rcases a with _ | x <;> rcases c with _ | y
    · rfl
    · have := h (fun _ => False) (fun _ => True)
      simp only [pred_id_prop, wp_none_option, wp_some_option, post_id_graphRel] at this
      obtain ⟨_, h1, h2⟩ := this trivial
      exact h2.elim
    · have := h (fun _ => True) (fun _ => False)
      simp only [pred_id_prop, wp_none_option, wp_some_option] at this
      exact (this trivial).elim
    · have := h (fun z => z = x) (fun _ => False)
      simp only [pred_id_prop, wp_some_option, post_id_graphRel] at this
      obtain ⟨z, hz, rfl⟩ := this trivial
      simp [hz]
  · rintro rfl Qa Ea
    rcases a with _ | x
    · rw [Option.map_none, wp_none_option, wp_none_option]
      exact id
    · intro hq
      simp only [pred_id_prop, Option.map_some, wp_some_option, post_id_graphRel] at hq ⊢
      exact ⟨x, rfl, hq⟩

/-- Through the identity concretization, a computation that fails does not refine one that
    succeeds: the abstract postcondition `fun _ => False` with the exception postcondition
    `fun _ => True` separates them. -/
theorem not_refines_option_some_none {α α' : Type} (f : α' → α) (y : α) :
    ¬ Refines top (Concretization.id (APred := Prop)) (fun e => e) (some y : Option α)
      (none : Option α') (graphRel f) := by
  intro h
  have := (refines_option_iff f (some y) none).mp h
  simp at this

end OptionRefines

namespace NFProg

section MapRefinesOption

variable {d d' : Dialect.{0, 0}} [DialectSignature d] [TyDenote d.Ty] [HasWord64 d] [HasBoolBit d]
  [DialectSignature d'] [TyDenote d'.Ty] [HasWord64 d'] [HasBoolBit d']
  [DialectDenoteM d Option] [DialectDenoteM d' Option]

/-- **Preservation at `Option` on both sides, as an equation of denotations.** Under the leaves of
    `map?_refines`, stated as refinements at `Option` (which are equations of the lowered
    computation with the image of the source computation), every program `map?` returns at a
    renaming reading back the transported valuation denotes the image of the source
    denotation. -/
theorem map?_denoteAtM_of_refines (P : PartialBlockLowering d d') (transTy : P.TransTy)
    (mapVal : P.MapVal) (hT : P.RegionTypes) (hVar : P.VarTransports transTy mapVal)
    (hBlk : ∀ {Γ : Ctxt d} {t : d.Ty} (e : Expr d Γ t) blk, P.lowerExprBlock? e = some blk →
      ∀ V : Valuation Γ, Refines top (Concretization.id (APred := Prop)) (fun e => e)
        (blk.denoteM (M := Option) (mapVal V)) (e.denoteM (M := Option) V)
        (graphRel (transTy : ⟦t⟧ → ⟦P.mapTy t⟧)))
    (hExt : P.MapValExtends transTy mapVal) (hR : P.RegionTransports hT transTy)
    (E : CallEnvM d Option) (E' : CallEnvM d' Option)
    (hCall : ∀ (f : String) (as rs : List d.Ty) (x : Valuation as),
      Refines top (Concretization.id (APred := Prop)) (fun e => e)
        (E'.call f (as.map P.mapTy) (rs.map P.mapTy) (transArgs P.mapTy transTy x))
        (E.call f as rs x) (graphRel (transArgs P.mapTy transTy)))
    (fuel : Nat) {Γ : Ctxt d} {ts : List d.Ty} (p : NFProg d Γ ts)
    {Δ : Ctxt d'} (ren : Ctxt.Hom (P.mapCtx Γ) Δ) (V : Valuation Γ) (W : Valuation Δ)
    (hren : RenRel ren W (mapVal V)) (q : NFProg d' Δ (ts.map P.mapTy))
    (hq : map? P hT p ren = some q) :
    q.denoteM E' fuel W = (p.denoteM E fuel V).map (transArgs P.mapTy transTy) :=
  (refines_option_iff _ _ _).mp
    (map?_refines (mc := Option) (ma := Option) Concretization.id (fun e => e) P transTy mapVal hT
      hVar hBlk hExt hR E E' hCall
      (fun _ => refines_top_iff.mpr fun _ _ => by
        change (Concretization.id (APred := Prop)).pred (wp (none : Option _) _ _) ⊑
          wp (none : Option _) _ _
        rw [wp_none_option, wp_none_option]
        exact id) fuel p ren V W hren q hq)

/-- **Preservation at `Option` on both sides, forward form.** The same hypotheses at the call
    environments `E` and `E'`: a successful source run gives the transported result
    on the lowered program. -/
theorem map?_refinesAtM_of_refines (P : PartialBlockLowering d d') (transTy : P.TransTy)
    (mapVal : P.MapVal) (hT : P.RegionTypes) (hVar : P.VarTransports transTy mapVal)
    (hBlk : ∀ {Γ : Ctxt d} {t : d.Ty} (e : Expr d Γ t) blk, P.lowerExprBlock? e = some blk →
      ∀ V : Valuation Γ, Refines top (Concretization.id (APred := Prop)) (fun e => e)
        (blk.denoteM (M := Option) (mapVal V)) (e.denoteM (M := Option) V)
        (graphRel (transTy : ⟦t⟧ → ⟦P.mapTy t⟧)))
    (hExt : P.MapValExtends transTy mapVal) (hR : P.RegionTransports hT transTy)
    (E : CallEnv d) (E' : CallEnv d')
    (hCall : ∀ (f : String) (as rs : List d.Ty) (x : Valuation as),
      Refines top (Concretization.id (APred := Prop)) (fun e => e)
        (E'.call f (as.map P.mapTy) (rs.map P.mapTy) (transArgs P.mapTy transTy x))
        (E.call f as rs x) (graphRel (transArgs P.mapTy transTy)))
    (fuel : Nat) {Γ : Ctxt d} {ts : List d.Ty} (p : NFProg d Γ ts)
    {Δ : Ctxt d'} (ren : Ctxt.Hom (P.mapCtx Γ) Δ) (V : Valuation Γ) (W : Valuation Δ)
    (hren : RenRel ren W (mapVal V)) (q : NFProg d' Δ (ts.map P.mapTy))
    (hq : map? P hT p ren = some q) (out : Valuation ts)
    (ho : p.denoteAt E fuel V = some out) :
    q.denoteAt E' fuel W = some (transArgs P.mapTy transTy out) := by
  have h := map?_denoteAtM_of_refines P transTy mapVal hT hVar hBlk hExt hR ⟨E.call⟩ ⟨E'.call⟩
    hCall fuel p ren V W hren q hq
  rw [denoteM_option, denoteM_option, ho] at h
  exact h

end MapRefinesOption

end NFProg

section MapCertOption

variable {d d' : Dialect.{0, 0}} [DialectSignature d] [TyDenote d.Ty] [HasWord64 d]
  [HasBoolBit d] [DialectSignature d'] [TyDenote d'.Ty] [HasWord64 d'] [HasBoolBit d']
  [DialectDenoteM d Option] [DialectDenoteM d' Option]

open NFProgPasses in
/-- **The certificate of the lowering along a partial block lowering at `Option`, from
    refinements.** The block leaf and the call agreement are refinements at `Option` through the
    identity concretization; the step `mapStep P hT Γ ts` is certified at the graph of `mapVal`
    as input relation and the graph of the transport of result tuples as output relation. -/
def PassChain.StepCert.ofMapRefines (P : PartialBlockLowering d d') (hT : P.RegionTypes)
    (transTy : P.TransTy) (mapVal : P.MapVal) (hVar : P.VarTransports transTy mapVal)
    (hBlk : ∀ {Γ : Ctxt d} {t : d.Ty} (e : Expr d Γ t) blk, P.lowerExprBlock? e = some blk →
      ∀ V : Valuation Γ, Refines top (Concretization.id (APred := Prop)) (fun e => e)
        (blk.denoteM (M := Option) (mapVal V)) (e.denoteM (M := Option) V)
        (graphRel (transTy : ⟦t⟧ → ⟦P.mapTy t⟧)))
    (hExt : P.MapValExtends transTy mapVal) (hR : P.RegionTransports hT transTy)
    (E : CallEnv d) (E' : CallEnv d')
    (hCall : ∀ (f : String) (as rs : List d.Ty) (x : Valuation as),
      Refines top (Concretization.id (APred := Prop)) (fun e => e)
        (E'.call f (as.map P.mapTy) (rs.map P.mapTy) (transArgs P.mapTy transTy x))
        (E.call f as rs x) (graphRel (transArgs P.mapTy transTy)))
    (fuel : Nat) (Γ : Ctxt d) (ts : List d.Ty) :
    PassChain.StepCert (mapStep P hT Γ ts).run (nfSemE E fuel Γ ts)
      (nfSemE E' fuel (P.mapCtx Γ) (ts.map P.mapTy)) where
  relIn V W := W = mapVal V
  relOut o o' := o' = transArgs P.mapTy transTy o
  sound := by
    intro p q V W o hf hVW hd
    subst hVW
    exact ⟨_, NFProg.map?_refinesAtM_of_refines P transTy mapVal hT hVar hBlk hExt hR E E' hCall
      fuel p _ V (mapVal V) (NFProg.renRel_id _) q hf o hd, rfl⟩

end MapCertOption

end CatCrypt.Crypto.SecureCompilation.VIR
