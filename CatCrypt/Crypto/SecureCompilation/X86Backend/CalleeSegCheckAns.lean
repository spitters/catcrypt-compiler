/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeSegCheck
public import CatCrypt.Crypto.SecureCompilation.VIR.LprogCallCutAns

/-!
# The checks of the segments of a calling body, at the answers of the callees

`CalleeSegCheck.segSimI_of_checks` builds, from the checks `calleeSegB` of the segments of a
calling body `ref` against its image `img`, a simulation `CutSimI` whose steps at the calls are
the steps of the summaries. This module builds from the same checks the simulation
`LprogCallCutAns.CutSimIA` at the steps `GlueR` after a call at a call result: a step at a
result `x` admitted by a predicate `K` at a site of `ref` is matched by the step at the same
result at the corresponding site of `img`. At a word-array result admitted by `K` at a site
whose destination is live after the call, the destination is among the operands. The
relations at the entries and exits are those of `segSimI_of_checks`; no condition on the
summaries enters, since the result is not computed from the operands.

## Main results

* `glue_congrR`: the step at a call result at a site of `B` is matched at a site of `B'` with
  the same shadow instruction, from every state.
* `glueLaws_glueR_and`: the step at a call result restricted to the results admitted by `K`
  meets the laws of a step relation with answers.
* `segSimR_of_checksI`, `segSimR_of_checks`: the simulation of the cut programs at the steps
  at admitted call results, on an instruction set whose runs are the bounds-checked runs of
  `x86Isa` and on `CheckedIsaCall.x86IsaK`.
* `segSimK_of_checks`: the simulation at the call results of the declared length of the
  summary of each site (`ResKind`).
* `segSimA_of_checksI`, `segSimA_of_checks`: the simulation at the steps at a word answer.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeSegCheckAns

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemFlagGuard
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (Isa ProcTable ProcSummary CallRes procCall?
  retWord retRes shadowCall?)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogCallCut
open CatCrypt.Crypto.SecureCompilation.VIR.LprogCallCutAns (GlueA GlueR GlueLaws CutSimIA
  glueLaws_glueR)
open CatCrypt.Crypto.SecureCompilation.Ascent.IsaCfg (goto)
open CatCrypt.Crypto.SecureCompilation.X86Backend.X86Isa (x86Isa)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTV (Obs Rel symLaws_x86
  symSubst_x86)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTVChecked (ownedCheckMCIn_sound_rel)
open CatCrypt.Crypto.SecureCompilation.X86Backend.CheckedIsaCall (x86IsaK fnStable_x86IsaK)
open CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeSegCheck

/-- **The step at a call result at a site of `B` is matched at a site of `B'`** whose shadow
    instruction equals that of `B`: the symbol of the site has a summary in `T`, the state
    after the step at the result `x` is `u` with `x` at the destination, and from every state
    `u'` the step at `x` at the site of `B'` leads to `u'` with `x` at the destination. -/
theorem glue_congrR {T : ProcTable} {fn : String} {B B' : List LinstrRM} {p q : Nat}
    {dst f : String} {srcs : List LOperand}
    (hp : shadowAt B p = some (dst, f, srcs)) (hpq : shadowAt B' q = shadowAt B p)
    {u u' v : LstateMF} {x : CallRes} (hg : GlueR T (singletonProgM fn B) p u x v) :
    (∃ pr, T f = some pr) ∧ v = retRes dst x u
      ∧ GlueR T (singletonProgM fn B') q u' x (retRes dst x u') := by
  obtain ⟨i, pr, dst1, srcs1, hi, hpc, rfl⟩ := hg
  have hsi : shadowCall? i.fst = some (dst, f, srcs) := by
    grind [shadowAt, singletonProgM]
  have hT : T f = some pr ∧ dst = dst1 ∧ srcs = srcs1 := by
    simpa [procCall?, hsi] using hpc
  obtain ⟨hT, rfl, rfl⟩ := hT
  have hj : ∃ j, B'[q]? = some j ∧ shadowCall? j.fst = some (dst, f, srcs) := by
    rw [hp] at hpq
    grind [shadowAt]
  obtain ⟨j, hj, hsj⟩ := hj
  exact ⟨⟨pr, hT⟩, rfl, j, pr, dst, srcs, hj, by simp [procCall?, hsj, hT], rfl⟩

/-- **The step at a call result restricted to the results admitted by `K` meets the laws.** -/
theorem glueLaws_glueR_and (T : ProcTable) (fn : String) (B : List LinstrRM)
    (K : Nat → CallRes → Prop) :
    GlueLaws T B (fun p u x v => GlueR T (singletonProgM fn B) p u x v ∧ K p x) where
  site p u x v hg := (glueLaws_glueR T fn B).site p u x v hg.1
  lfn p u x v hg := (glueLaws_glueR T fn B).lfn p u x v hg.1
  goto _ _ _ _ hg k := ⟨hg.1.goto k, hg.2⟩

/-- **The simulation of the cut programs at the steps at admitted call results, from the
    checks of the segments**, on an instruction set `I` whose runs are the bounds-checked runs
    of `x86Isa` and whose steps stay in the function. A step of `ref` at a result `x` admitted
    by `K` is matched by the step at `x` at the corresponding site of `img`. At a site of `ref`
    with a summary in `T`, a word-array result admitted by `K` has its destination among the
    operands whenever the destination is live after the call (`hres`). The relations at the
    entries and the exits are those of `segSimI_of_checks`. -/
def segSimR_of_checksI {I : Isa} (hK : I.lsemFuelMemF = x86Isa.lsemFuelMemFk true)
    (hS : FnStable I) {T : ProcTable}
    {arr : String → Nat → Bool} {fn : String} {fin : LLabel} {ins : Option Nat → List String}
    {outs : List String}
    {ref img : List LinstrRM} (K : Nat → CallRes → Prop)
    (hres : ∀ (p : Nat) (d f : String) (srcs : List LOperand) (pr : ProcSummary) {n : Nat}
      (a : Fin n → BitVec 64), shadowAt ref p = some (d, f, srcs) → T f = some pr →
      K p (.arr a) → d ∈ ins (some p) → d ∈ regsOf srcs)
    (h : calleeSegB T arr fn fin ins outs ref img = true) :
    CutSimIA I T outs fn ref img (cutAt fn fin ref) (cutAt fn fin img)
      (fun p u x v => GlueR T (singletonProgM fn ref) p u x v ∧ K p x)
      (GlueR T (singletonProgM fn img)) where
  site := siteMap T ref img
  R e s s' := Rel (ins e, false) s s'
  Q x u u' := Obs (segOutsAt arr ref ins outs x) u u' ∧ u'.prog.lfn = u.prog.lfn
  site_none := rfl
  init _ := ⟨rfl, rfl, rfl, fun _ _ => rfl, fun h => by cases h⟩
  seg := by
    intro e x s s' u he hx hfn' hR hrun
    simp only [calleeSegB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    have hchk := h.2 e (mem_of_isSite he) x (mem_of_isSite hx)
    obtain ⟨k, q, hk⟩ := hrun
    have hfn : s.prog.lfn = fn := hR.1.symm.trans hfn'
    have h0 := hk 0
    rw [hK] at h0
    obtain ⟨f', t', hr', hobs⟩ := ownedCheckMCIn_sound_rel symLaws_x86 symSubst_x86 hchk fn
      (goto s 0) (goto s' 0) (goto u q) hfn rfl rfl hR (k + 0) h0
    rw [← hK] at hr'
    refine ⟨t', cutRun_of_run hr', obs_goto.mp hobs, ?_⟩
    have e1 := hS.lsemFuelMemF_lfn _ _ _ _ hr'
    have e2 := hS.lsemFuelMemF_lfn _ _ _ _ (hk 0)
    exact e1.trans (hfn'.trans (hfn.symm.trans e2.symm))
  fin _ _ hQ := hQ.1
  glue := by
    intro p u u' x v hQ hgK
    obtain ⟨hg, hKx⟩ := hgK
    simp only [calleeSegB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨hmap, -⟩, -⟩ := h
    have hp : IsSite T ref (some p) := by
      obtain ⟨i, pr', dst, srcs, hi, hpq, -⟩ := hg
      exact ⟨i, hi, by simp only [isProcB, hpq, Option.isSome_some]⟩
    have hl : (sites T ref).length = (sites T img).length := by
      simpa using congrArg List.length hmap
    obtain ⟨q, hq, -⟩ := siteMap_some hl hp
    have hpq : shadowAt img q = shadowAt ref p := by
      obtain ⟨k, hk, hk'⟩ := siteMapL_index hq
      have e := congrArg (·[k]?) hmap
      simpa [hk, hk'] using e.symm
    have hsh : ∃ d f srcs, shadowAt ref p = some (d, f, srcs) := by
      obtain ⟨i, pr', dst, srcs, hi, hpc, -⟩ := hg
      change ref[p]? = some i at hi
      unfold procCall? at hpc
      cases hs : shadowCall? i.fst with
      | none => simp [hs] at hpc
      | some r => exact ⟨r.1, r.2.1, r.2.2, by simp [shadowAt, hi, hs]⟩
    obtain ⟨res, f, srcs, hsh⟩ := hsh
    have hseg : segOutsAt arr ref ins outs (some p)
        = wordRegs (arr f) 0 (regsOf srcs)
          ++ (ins (some p)).filter (fun r => r != res || (regsOf srcs).contains r) := by
      simp only [segOutsAt, hsh]
    obtain ⟨hobs, hfn⟩ := hQ
    rw [hseg] at hobs
    obtain ⟨⟨pr, hT⟩, rfl, hg'⟩ := glue_congrR (u' := u') hsh hpq hg
    have hoff : ∀ r ∈ ins (some p), r ≠ res →
        u'.prog.base.reg.lvm r = u.prog.base.reg.lvm r := fun r hr hrr =>
      hobs.1 r (List.mem_append_right _ (List.mem_filter.mpr ⟨hr, by simp [hrr]⟩))
    cases x with
    | word w =>
      refine ⟨q, retWord res w u', hq, hg', hfn, hobs.2.1, hobs.2.2, fun r hr => ?_,
        fun h => by cases h⟩
      by_cases hrr : r = res
      · subst hrr
        simp [retWord]
      · have e : ∀ z : LstateMF, (retWord res w z).prog.base.reg.lvm r = z.prog.base.reg.lvm r :=
          fun z => by simp [retWord, hrr]
        rw [LprogIsa.retRes_word, e, e]
        exact hoff r hr hrr
    | arr a =>
      refine ⟨q, LprogIsa.retArr res a u', hq, hg', hfn, ?_, hobs.2.2, fun r hr => ?_,
        fun h => by cases h⟩
      · change (u'.prog.base.setArr res a).larr = (u.prog.base.setArr res a).larr
        unfold LstateM.setArr
        rw [hobs.2.1]
      · change u'.prog.base.reg.lvm r = u.prog.base.reg.lvm r
        by_cases hrr : r = res
        · subst hrr
          exact hobs.1 r (List.mem_append_right _ (List.mem_filter.mpr
            ⟨hr, by simp [hres p r f srcs pr a hsh hT hKx hr]⟩))
        · exact hoff r hr hrr

/-- **The simulation of the cut programs of a calling body by those of its image at the
    steps at admitted call results**, on the bounds-checked x86 instruction set, from the
    checks of the segments. -/
def segSimR_of_checks {T : ProcTable} {arr : String → Nat → Bool} {fn : String} {fin : LLabel}
    {ins : Option Nat → List String} {outs : List String} {ref img : List LinstrRM}
    (K : Nat → CallRes → Prop)
    (hres : ∀ (p : Nat) (d f : String) (srcs : List LOperand) (pr : ProcSummary) {n : Nat}
      (a : Fin n → BitVec 64), shadowAt ref p = some (d, f, srcs) → T f = some pr →
      K p (.arr a) → d ∈ ins (some p) → d ∈ regsOf srcs)
    (h : calleeSegB T arr fn fin ins outs ref img = true) :
    CutSimIA x86IsaK T outs fn ref img (cutAt fn fin ref) (cutAt fn fin img)
      (fun p u x v => GlueR T (singletonProgM fn ref) p u x v ∧ K p x)
      (GlueR T (singletonProgM fn img)) :=
  segSimR_of_checksI x86IsaK_lsemFuelMemF fnStable_x86IsaK K hres h

/-- **The results of the declared length at a site of `B`**: at a shadow instruction of a call
    of a symbol with the summary `pr`, the length of the result is `pr.out`. -/
def ResKind (T : ProcTable) (B : List LinstrRM) (p : Nat) (x : CallRes) : Prop :=
  ∀ d f srcs pr, shadowAt B p = some (d, f, srcs) → T f = some pr → x.len = pr.out

/-- **The simulation of the cut programs at the steps at the call results of the declared
    length**, on the bounds-checked x86 instruction set, from the checks of the segments,
    where at every site of `ref` the summary of the symbol has no word-array result or the
    destination is among the operands. -/
def segSimK_of_checks {T : ProcTable} {arr : String → Nat → Bool} {fn : String} {fin : LLabel}
    {ins : Option Nat → List String} {outs : List String} {ref img : List LinstrRM}
    (hres : ∀ (p : Nat) (d f : String) (xs : List String) (pr : ProcSummary),
      shadowAt ref p = some (d, f, xs.map LOperand.reg) → T f = some pr → pr.RetWord ∨ d ∈ xs)
    (h : calleeSegB T arr fn fin ins outs ref img = true) :
    CutSimIA x86IsaK T outs fn ref img (cutAt fn fin ref) (cutAt fn fin img)
      (fun p u x v => GlueR T (singletonProgM fn ref) p u x v ∧ ResKind T ref p x)
      (GlueR T (singletonProgM fn img)) :=
  segSimR_of_checks (ResKind T ref) (fun p d f srcs pr n a hsh hT hKx _ => by
    have hregs := h
    simp only [calleeSegB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hregs
    have hp : IsSite T ref (some p) := by
      obtain ⟨i, hi, hs⟩ : ∃ i, ref[p]? = some i ∧ shadowCall? i.fst = some (d, f, srcs) := by
        grind [shadowAt]
      exact ⟨i, hi, by simp [isProcB, procCall?, hs, hT]⟩
    have hmem : p ∈ sites T ref := by simpa using mem_of_isSite hp
    have hsrcs : srcs = (regsOf srcs).map LOperand.reg := by
      simpa [hsh] using hregs.1.2 p hmem
    have hsh' : shadowAt ref p = some (d, f, (regsOf srcs).map LOperand.reg) := by
      rw [hsh, ← hsrcs]
    rcases hres p d f (regsOf srcs) pr hsh' hT with hw | hm
    · have hlen := hKx d f srcs pr hsh hT
      grind [CallRes.len, ProcSummary.RetWord]
    · exact hm) h

/-- **The simulation of the cut programs at the steps at a word answer, from the checks of
    the segments**: `segSimR_of_checksI` at the word results. -/
def segSimA_of_checksI {I : Isa} (hK : I.lsemFuelMemF = x86Isa.lsemFuelMemFk true)
    (hS : FnStable I) {T : ProcTable}
    {arr : String → Nat → Bool} {fn : String} {fin : LLabel} {ins : Option Nat → List String}
    {outs : List String}
    {ref img : List LinstrRM}
    (h : calleeSegB T arr fn fin ins outs ref img = true) :
    CutSimIA I T outs fn ref img (cutAt fn fin ref) (cutAt fn fin img)
      (GlueA T (singletonProgM fn ref)) (GlueA T (singletonProgM fn img)) :=
  let S := segSimR_of_checksI hK hS (fun _ x => ∃ w, x = .word w)
    (fun _ _ _ _ _ _ _ _ _ hw _ => by obtain ⟨_, hw⟩ := hw; cases hw) h
  { site := S.site, R := S.R, Q := S.Q, site_none := S.site_none, init := S.init,
    seg := S.seg, fin := S.fin
    glue := fun p u u' w v hQ hg => S.glue p u u' (.word w) v hQ ⟨hg, w, rfl⟩ }

/-- **The simulation of the cut programs of a calling body by those of its image at the
    steps at a word answer**, on the bounds-checked x86 instruction set, from the checks of
    the segments. -/
def segSimA_of_checks {T : ProcTable} {arr : String → Nat → Bool} {fn : String} {fin : LLabel}
    {ins : Option Nat → List String} {outs : List String} {ref img : List LinstrRM}
    (h : calleeSegB T arr fn fin ins outs ref img = true) :
    CutSimIA x86IsaK T outs fn ref img (cutAt fn fin ref) (cutAt fn fin img)
      (GlueA T (singletonProgM fn ref)) (GlueA T (singletonProgM fn img)) :=
  segSimA_of_checksI x86IsaK_lsemFuelMemF fnStable_x86IsaK h

end CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeSegCheckAns
