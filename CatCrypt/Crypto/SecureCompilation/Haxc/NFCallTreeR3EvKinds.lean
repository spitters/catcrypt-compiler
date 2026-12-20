/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3Ev
public import CatCrypt.Crypto.SecureCompilation.Haxc.R3UKinds

/-!
# The events of the narrowed chain program at linked kernels

Every call that `extChain` keeps in its output at the linked declarations of a module `m`, and
that `narrowPrep` keeps after it, is a call of a reduce-multiply or field head (`innerHead`), or
a call of a linked function `l` of `m` at the parameter kinds and the result type of `l`
(`kindCallB`): the kinds `kindOfTy` of its argument types are `linkedKinds l`, the result type of
`l` passes `linkResOk`, and the result types of the call are the one type of the result of `l`.

* the translation `nfToCatExt` calls only declarations of `fieldDeclsFor`; a linked declaration
  of `l` has argument types from `sigVariants`, which exchanges a `64`-bit word and an integer
  and so keeps the kinds (`kinds_sigVariants`);
* every later step of the chain keeps `callsLoopsAll`, and the montify pass adds only
  reduce-multiply heads;
* the widening keeps the kind of every type and fixes the `64`-bit result types.

When every call outside the inner heads names a symbol of a table `T` of data of linked kernels
(`hcov`), every event of the tree `mfTree` meets `EvOK T`: its array positions are the array
positions of the parameter kinds, and its result length is the length of the array result type,
which are the array positions and the result length of the data
(`R3UKinds.LinkedKernel.calleeData_kinds`).

## Main results

* `kindCallB`: the calls of linked kernels at their kinds.
* `extChain_callsAll_kindCallB`: the calls of the output of `extChain` at the linked
  declarations of a module.
* `narrowPrep_callsAll_kindCallB`: `narrowPrep` keeps `callsAll (kindCallB m)`.
* `allEv_mfTree_of_callsAllG`: the events of `mfTree` of a program of `callsAll C`.
* `allEv_evOK_of_kernels`: every event of the tree of the narrowed chain program meets `EvOK T`
  at a table `T` of data of linked kernels that covers the calls of the program.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3EvKinds

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.PassChain
open CatCrypt.Crypto.SecureCompilation.VIR.NFProgPasses
open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.CatCryptDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.DialectToJasminComCorrect (ctMapValD)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy mapCtx)
open CatCrypt.Crypto.SecureCompilation.VIR.NFProgCatToJasmin (catToJasmin
  catToJasmin_regionTypes)
open CatCrypt.Crypto.SecureCompilation.VIR.NarrowWords (wideTy narrowPrep)
open CatCrypt.Crypto.Hax.NFToCat
open CatCrypt.Crypto.Hax.ImpToNF (tableOf entryCtx hax64NFWordTy)
open CatCrypt.Crypto.Hax (HaxModule LinkedFn)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFToRoute (abiEntry)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTree
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTree (nfCallSig NFCall)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeMont (mfTree mfEnv innerHead)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeEvents (AllEv)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeRefChain (EvOK)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeWebs (resLen)
open CatCrypt.Crypto.SecureCompilation.Haxc.ChainTotal (callsAll)
open CatCrypt.Crypto.SecureCompilation.Haxc.ExportChainOps
open CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3Ev (callsAll_maskElimGo
  callsAll_carryPairGo allEv_obind allEv_ofoldl allEv_owhileIter)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel find?_name_of_nodup)
open _root_.Hax.FieldTag (fieldHeadB)
open Ctxt (Valuation)

/-! ## The calls of linked kernels at their kinds -/

/-- **The calls of linked kernels at their kinds**: a call of an inner head (`innerHead`),
    answered inside `mfTree`, or a call of the first linked function `l` of `m` with the symbol
    whose argument types have the kinds `linkedKinds l`, whose result type passes `linkResOk`,
    and whose result types are the one type of the result of `l`. -/
def kindCallB (m : HaxModule) (f : String) (as rs : List JasminTy) : Bool :=
  innerHead f || match m.linked.find? (·.name == f) with
    | some l => decide (as.map kindOfTy = linkedKinds l) && linkResOk l.res
        && decide (rs = [mapTy (catTy l.res)])
    | none => false

/-- The widening keeps the kind of a type. -/
@[simp] theorem kindOfTy_wideTy (t : JasminTy) : kindOfTy (wideTy t) = kindOfTy t := by
  cases t <;> rfl

/-- The widening fixes the type of a result type of `linkResOk`. -/
theorem wideTy_mapTy_of_linkResOk {r : NfTy} (h : linkResOk r = true) :
    wideTy (mapTy (catTy r)) = mapTy (catTy r) := by
  rcases linkResOk_iff.mp h with rfl | ⟨n, rfl⟩ <;> rfl

/-- The result length of the type of a result type of `linkResOk` is its array length. -/
theorem resLen_mapTy_of_linkResOk {r : NfTy} (h : linkResOk r = true) :
    resLen [mapTy (catTy r)] = arrLen? r := by
  rcases linkResOk_iff.mp h with rfl | ⟨n, rfl⟩ <;> rfl

/-- `kindCallB` holds after the widening of the signature. -/
theorem kindCallB_wideTy {m : HaxModule} {f : String} {as rs : List JasminTy}
    (h : kindCallB m f as rs = true) : kindCallB m f (as.map wideTy) (rs.map wideTy) = true := by
  unfold kindCallB at h ⊢
  cases hi : innerHead f with
  | true => simp
  | false =>
      simp only [hi, Bool.false_or] at h ⊢
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        obtain ⟨⟨hk, hr⟩, rfl⟩ := h
        refine ⟨⟨?_, hr⟩, ?_⟩
        · simpa [List.map_map, Function.comp_def] using hk
        · simp [wideTy_mapTy_of_linkResOk hr]
      · cases h

/-! ## The narrow-word stages -/

/-- **The narrow-word stages keep `callsAll (kindCallB m)`.** -/
theorem narrowPrep_callsAll_kindCallB {m : HaxModule} {Γ : Ctxt jasminDialect}
    {ts : List JasminTy} {p : NFProg jasminDialect Γ ts}
    {q : NFProg jasminDialect (Γ.map wideTy) (ts.map wideTy)}
    (hq : narrowPrep p = some q) (hp : callsAll (kindCallB m) p = true) :
    callsAll (kindCallB m) q = true := by
  obtain ⟨q₀, h₀, rfl⟩ := NarrowWords.narrowPrep_eq_some.mp hq
  have hw : callsAll (kindCallB m) q₀ = true := by
    refine ChainTotal.callsAll_map? NarrowWords.widenP NarrowWords.widenP_regionTypes
      (kindCallB m) p ?_ _ h₀
    exact FieldDialectStep.callsAll_mono (fun _ _ _ h => kindCallB_wideTy h) p hp
  rw [NarrowWords.carryPair, callsAll_carryPairGo]
  refine FieldDialectStep.callsAll_dce _ _ ?_
  rw [NarrowWords.maskElim, callsAll_maskElimGo]
  exact hw

/-! ## The calls of the chain -/

/-- The parameter kind of a type of `hax64NFWordTy` is a scalar. -/
theorem kindOfTy_of_hax64 {t : NfTy} (h : hax64NFWordTy t = true) :
    kindOfTy (mapTy (catTy t)) = .scalar := by
  cases t <;> simp_all [hax64NFWordTy] <;> rfl

/-- **The argument types `sigVariants` gives have the kinds of the parameter types**: it
    exchanges a type of `hax64NFWordTy` for the `64`-bit word or the integer, all three
    scalars. -/
theorem kinds_sigVariants : ∀ {ps as : List NfTy}, as ∈ sigVariants ps →
    as.map (fun t => kindOfTy (mapTy (catTy t))) = ps.map (fun t => kindOfTy (mapTy (catTy t)))
  | [], as, h => by
      simp only [sigVariants, List.mem_singleton] at h
      subst h
      rfl
  | p :: ps, as, h => by
      simp only [sigVariants, List.mem_flatMap, List.mem_map] at h
      obtain ⟨a, ha, as', has', rfl⟩ := h
      rw [List.map_cons, List.map_cons, kinds_sigVariants has']
      congr 1
      split at ha
      · rename_i hp
        rw [kindOfTy_of_hax64 hp]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> rfl
      · simp only [List.mem_singleton] at ha
        rw [ha]

/-- **The calls of the translation at the linked declarations of a module**: a call of a field
    head, or a call of a linked function at its kinds and its result type. -/
theorem kindCallB_of_mem_fieldDeclsFor {m : HaxModule} (hnd : (m.linked.map (·.name)).Nodup)
    {Γ : Ctxt nfDialect} {ts : List NfTy} (p : NFProg nfDialect Γ ts) {d : ExtDecl}
    (hd : d ∈ fieldDeclsFor (linkedDecls m CatCrypt.Crypto.Hax.hax64WExit) p) :
    kindCallB m d.name ((d.args.map catTy).map catToJasmin.mapTy)
      ([catTy d.ret].map catToJasmin.mapTy) = true := by
  unfold fieldDeclsFor at hd
  rcases List.mem_append.mp hd with hd | hd
  · have hd' := (List.mem_filter.mp hd).1
    simp only [linkedDecls, List.mem_flatMap, List.mem_filter, List.mem_map] at hd'
    obtain ⟨l, ⟨hl, hok⟩, as, ⟨has, -⟩, rfl⟩ := hd'
    have hr : linkResOk l.res = true := by
      simp only [Bool.and_eq_true] at hok
      exact hok.2
    have hk := kinds_sigVariants has
    unfold kindCallB
    rw [find?_name_of_nodup hnd hl]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
    refine ⟨⟨?_, hr⟩, rfl⟩
    simp only [linkedKinds, List.map_map, Function.comp_def] at hk ⊢
    exact hk
  · have hf : fieldHeadB d.name = true := by
      rcases mem_fieldDeclsOf p hd with ⟨m, q, ht, -⟩ | ⟨m, q, k, hm, -⟩
      · exact _root_.Hax.FieldTag.fieldHeadB_iff.mpr (Or.inl ⟨m, q, ht⟩)
      · exact _root_.Hax.FieldTag.fieldHeadB_iff.mpr (Or.inr ⟨m, q, k, hm⟩)
    simp [kindCallB, innerHead, hf]

/-- **Every call of a program `extChain` returns at the linked declarations of a module with
    distinct linked names is of `kindCallB`**: the translation calls declarations of
    `fieldDeclsFor` (`kindCallB_of_mem_fieldDeclsFor`), and every later step keeps
    `callsLoopsAll`. -/
theorem extChain_callsAll_kindCallB {m : HaxModule} (hnd : (m.linked.map (·.name)).Nodup)
    {Γ : Ctxt nfDialect} {t : NfTy}
    {p : NFProg nfDialect Γ [t]} {q : NFProg jasminDialect (mapCtx (Γ.map catTy))
      [mapTy (catTy t)]}
    (h : (extChain (linkedDecls m CatCrypt.Crypto.Hax.hax64WExit) Γ t).run p = some q) :
    callsAll (kindCallB m) q = true := by
  simp only [extChain, extChainCore, Chain.run, Option.bind_eq_some_iff] at h
  obtain ⟨p0, hp0, p1, hp1, p2, hp2, p3, hp3, r, hr, r1, hr1, j, hj, j1, hj1, j2, hj2, j3, hj3,
    j4, hj4, j5, hj5, j6, hj6, hq⟩ := h
  obtain rfl := Option.some.inj hq
  change some (NFProg.abortElim NfOp.isAbort p) = some p0 at hp0
  cases hp0
  change (if outTyB t then some p1 else none) = some p2 at hp2
  change some (NFProg.dce p2) = some p3 at hp3
  change nfToCatExt (fieldDeclsFor _ p3) p3 TRd.id = some r at hr
  cases hp3; cases hr1; cases hj1; cases hj3; cases hj4; cases hj5; cases hj6
  have h0 : callsLoopsAll (fun f as rs => kindCallB m f (as.map catToJasmin.mapTy)
      (rs.map catToJasmin.mapTy)) (fun _ => true) r = true := by
    refine callsLoopsAll_of_loops _ _ r (callsLoopsAll_true r) ?_
    intro f as rs hc
    obtain ⟨d, hd, rfl, rfl, rfl, -⟩ := nfToCatExt_calls _ _ TRd.id r hr f as rs hc
    exact kindCallB_of_mem_fieldDeclsFor hnd _ hd
  have h1 := (callsLoopsAll_nfGo (d := catCryptDialect) _ _
    CatCrypt.Crypto.Optimizer.Rewrite.AegraphCat.catRules (Ctxt.Hom.id _) (∅, ∅)
    r).trans h0
  have h2 := callsLoopsAll_map? catToJasmin catToJasmin_regionTypes (kindCallB m)
    (fun _ => true) _ h1 _ hj
  have h3 := callsLoopsAll_montifyPass _ _
    (fun p hp => by simp [kindCallB, innerHead, hp]) _ h2
  have h4 := callsLoopsAll_fieldDialect _ _ h3 hj2
  have h5 := callsLoopsAll_lowerSel _ _ _ h4 (fun v => v)
  refine callsAll_of_callsLoopsAll (d := jasminDialect) (kindCallB m) (fun _ => true) _ ?_
  unfold CatCrypt.Crypto.Optimizer.Rewrite.AegraphNF.aegraphOptNF
    CatCrypt.Crypto.Optimizer.Rewrite.RangeNFLoop.loopRange
  rw [callsLoopsAll_nfGo (d := jasminDialect), callsLoopsAll_nfGo (d := jasminDialect),
    callsLoopsAll_carriedGo]
  exact h5

/-! ## The events of the tree -/

/-- Two predicates on the calls of a program give their conjunction. -/
theorem callsAll_and {C C' : String → List JasminTy → List JasminTy → Bool}
    {Γ : Ctxt jasminDialect} {ts : List JasminTy} (p : NFProg jasminDialect Γ ts)
    (h : callsAll C p = true) (h' : callsAll C' p = true) :
    callsAll (fun f as rs => C f as rs && C' f as rs) p = true := by
  induction p <;> simp_all [callsAll]

/-- **The events of the tree of a program of `callsAll C`**: an inner head is answered in
    place, and every other call is one event at its signature, which meets `G` when the call
    meets `C`. -/
theorem allEv_mfTree_of_callsAllG (fuel : Nat)
    {C : String → List JasminTy → List JasminTy → Bool}
    {G : (nfCallSig jasminDialect).Event → Prop}
    (hG : ∀ e : NFCall jasminDialect, innerHead e.name = false →
      C e.name e.argTys e.resTys = true → G e)
    {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (p : NFProg jasminDialect Γ ts) (hp : callsAll C p = true) :
    ∀ V : Valuation Γ, AllEv G (mfTree fuel p V) := by
  induction p with
  | ret vs => intro V; trivial
  | var e k ih => exact fun V => allEv_obind trivial fun _ => ih hp _
  | forLoop _ _ _ _ ihb ihk =>
    simp only [callsAll, Bool.and_eq_true] at hp
    exact fun V => allEv_obind (allEv_ofoldl (fun _ _ => ihb hp.1 _) _ _) fun _ => ihk hp.2 _
  | ifThenElse _ _ _ _ iht ihe ihk =>
    simp only [callsAll, Bool.and_eq_true] at hp
    intro V
    refine allEv_obind ?_ fun _ => ihk hp.2 _
    split
    · exact iht hp.1.1 V
    · exact ihe hp.1.2 V
  | whileLoop _ _ _ ihb ihk =>
    simp only [callsAll, Bool.and_eq_true] at hp
    exact fun V => allEv_obind (allEv_owhileIter (fun _ => ihb hp.1 _) _ _) fun _ => ihk hp.2 _
  | call f args k ih =>
    simp only [callsAll, Bool.and_eq_true] at hp
    obtain ⟨h1, h2⟩ := hp
    intro V
    refine allEv_obind ?_ fun _ => ih h2 _
    unfold mfEnv
    dsimp only
    split
    · trivial
    · rename_i hi
      exact ⟨hG _ (Bool.eq_false_iff.mpr hi) h1, fun _ => trivial⟩

/-- **An event of a linked kernel at its kinds meets `EvOK`.** At a table `T` of data of the
    linked kernels of a module with distinct linked names, a call outside the inner heads of
    `kindCallB` whose symbol is in `T` has the array positions and the result length of its
    symbol in `T`. -/
theorem evOK_of_kindCallB {m : HaxModule} (hnd : (m.linked.map (·.name)).Nodup)
    (hk : ∀ l ∈ m.linked, LinkedKernel l) {T : CalleeTab}
    (hsub : T.fns.Sublist (m.linked.filterMap LinkedFn.calleeData))
    {e : NFCall jasminDialect} (hi : innerHead e.name = false)
    (hC : kindCallB m e.name e.argTys e.resTys = true) (hcov : T.names.contains e.name = true) :
    EvOK T e := by
  obtain ⟨c, hc⟩ := CalleeTab.lookup_of_mem (List.contains_iff_mem.mp hcov)
  obtain ⟨hcm, hcn⟩ := CalleeTab.lookup_spec hc
  obtain ⟨l, hl, hlc⟩ := List.mem_filterMap.mp (hsub.subset hcm)
  have hln : l.name = e.name := (LinkedFn.calleeData_eq hlc).2.1.symm.trans hcn
  have hf := find?_name_of_nodup hnd hl
  rw [hln] at hf
  simp only [kindCallB, hi, hf, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hC
  obtain ⟨⟨hka, hr⟩, hrs⟩ := hC
  obtain ⟨hca, hcr⟩ := R3UKinds.LinkedKernel.calleeData_kinds (hk l hl) hlc
  refine ⟨?_, ?_⟩
  · rw [← insArrArgs_eq_arrArgsOf, hka, ← hca]
    simp [calleeAAT, hc]
  · rw [hrs, resLen_mapTy_of_linkResOk hr, ← hcr]
    cases hcr' : c.res <;> simp [calleeAOT, hc, hcr']

/-! ## The hypothesis `hev` -/

/-- **The events of the tree of the narrowed chain program at linked kernels.** When the linked
    functions of `m` have distinct names and are linked kernels, and every call of the narrowed
    program outside the inner heads names a symbol of a sub-table `T` of their data (`hcov`),
    every event of the tree of the narrowed chain program meets `EvOK T`. -/
theorem allEv_evOK_of_kernels {m : HaxModule} {σ : AbiLayout}
    (hnd : (m.linked.map (·.name)).Nodup) (hk : ∀ l ∈ m.linked, LinkedKernel l)
    (T : CalleeTab) (hsub : T.fns.Sublist (m.linked.filterMap LinkedFn.calleeData)) :
    ∀ (q : Σ t : NfTy, NFProg nfDialect (entryCtx (abiEntry σ)) [t])
      (p : NFProg jasminDialect (nfCtx σ) [mapTy (catTy q.1)])
      (q' : NFProg jasminDialect ((nfCtx σ).map NarrowWords.wideTy)
        ([mapTy (catTy q.1)].map NarrowWords.wideTy)), haxToNF σ m = some q →
      (extChain (linkedDecls m CatCrypt.Crypto.Hax.hax64WExit) _ q.1).run q.2
        = some p → NarrowWords.narrowPrep p = some q' →
      callsAll (fun f _ _ => innerHead f || T.names.contains f) q' = true →
      ∀ (tf : Nat) (V : Ctxt.Valuation (entryCtx (abiEntry σ))),
        AllEv (EvOK T) (mfTree tf q' (NarrowWords.mapVal (ctMapValD (mapVal V)))) := by
  intro q p q' _ hp hq' hcov tf V
  have hcalls := narrowPrep_callsAll_kindCallB hq' (extChain_callsAll_kindCallB hnd hp)
  refine allEv_mfTree_of_callsAllG tf ?_ q' (callsAll_and q' hcalls hcov) _
  intro e hi he
  simp only [hi, Bool.false_or, Bool.and_eq_true] at he
  exact evOK_of_kindCallB hnd hk hsub hi he.1 he.2

end CatCrypt.Crypto.SecureCompilation.Haxc.NFCallTreeR3EvKinds
