/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlaceProps
import all CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlaceProps
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-!
# The certificate and the call-exposed names of the carry chains

## Main results

* `Cert.placeChain`: `placeChain` keeps a certificate of definite assignment.
* `expLe_placeChain`, `expLe_carrySplit`: a name of `exposedNames` or `callExposedNames` of
  the code is such a name of the output of `placeChain` (at a name of `keptB`) and of
  `carrySplit`.
* `localOkK_placeChain_of_keptB`: the local renaming keeps every name of `keptB`.
-/

public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (IsLopn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.FlagChain
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInit (Cert)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInitSort
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapFinal

variable {keep : List String} {code : List LinstrRM}

/-! ## 1. The certificate of definite assignment -/

/-- **`placeChain` keeps a certificate of definite assignment**: a name a segment reads is read
    by its instruction or written directly before, and the last instruction of a segment writes
    the names its instruction writes, unless the name occurs nowhere in the output. -/
theorem Cert.placeChain {E : String → Prop} {D : Nat → String → Prop} (hC : Cert E code D)
    (keep : List String) : ∃ D', Cert E (FlagChainPlace.placeChain keep code) D' := by
  have hS := segSpec_placeChain keep code
  have hV := segView_flatten (forall₂_placeSegsN keep code)
  refine ⟨_, Cert.of_segSpec hC hS (fun r => NoName r (FlagChainPlace.placeChain keep code)) ?_ ?_⟩
  · intro x y i hx hi r hr
    obtain ⟨i', s, t, hi', hR, hst, htx, hpre, -⟩ := hV x y hx
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    have hn : ¬ NoName r (FlagChainPlace.placeChain keep code) := by
      grind [NoName, mem_instrNames_of_use_or_def]
    obtain h | ⟨t0, y', ht, hy', hl, hd⟩ := hR.1.use hst hr
    · grind
    · have hp : (FlagChainPlace.placeChain keep code)[x - 1]? = some y' := by
        have h0 := hpre t0 (by grind)
        rw [show x - t + t0 = x - 1 by omega] at h0
        exact h0.trans hy'
      grind [writtenBlk_prev]
  · intro x y i hx hi hy hl r hr
    obtain ⟨i', s, t, hi', hR, hst, htx, hpre, hlast⟩ := hV x y hx
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    have ht : t + 1 = s.length := hlast hl
    obtain h | ⟨ss, hi2, hk⟩ := hR.1.def_last hst ht hr
    · grind
    · have h3 := hR.2 r ss hi2
      grind

/-! ## 2. The exposed names -/

/-- The states `st` and `st'` of the walk of `exposedNames` or `callExposedNames` on two codes:
    when `y` is exposed in `st` it is in `st'`, and when it is written in `st'` it is in `st`. -/
def ExpLe (y : String) (st st' : Std.HashSet String × Std.HashSet String) : Prop :=
  (y ∈ st.1 → y ∈ st'.1) ∧ (y ∈ st'.2 → y ∈ st.2)

/-- The instruction is an operation that is no shadow instruction of a call. -/
def NoCall (i : LinstrRM) : Prop :=
  ∃ ds o ss, i.1 = .Lopn ds o ss ∧ "CALL:".isPrefixOf o = false

/-- A mnemonic has no prefix `CALL:` when its characters have none. -/
theorem callPrefix_eq_false {o : String} (h : "CALL:".toList.isPrefixOf o.toList = false) :
    "CALL:".isPrefixOf o = false := by
  unfold String.isPrefixOf
  rw [String.startsWith_string_eq_false_iff]
  rw [← List.isPrefixOf_iff_prefix, h]
  simp

/-- The names exposed after an operation. -/
theorem mem_expStep_fst_iff {ds ss : List LOperand} {o y : String} {t : MemTag}
    {st : Std.HashSet String × Std.HashSet String} :
    y ∈ (expStep st (.Lopn ds o ss, t)).1 ↔
      y ∈ st.1 ∨ (y ∈ ss.flatMap opRegNames ++ ds.flatMap dstReads ∧ y ∉ st.2) :=
  mem_foldl_insRd _ _ _ _

/-- The names written after an operation. -/
theorem mem_expStep_snd_iff {ds ss : List LOperand} {o y : String} {t : MemTag}
    {st : Std.HashSet String × Std.HashSet String} :
    y ∈ (expStep st (.Lopn ds o ss, t)).2 ↔
      y ∈ st.2 ∨ y ∈ Haxc.regWrites (.Lopn ds o ss) := by
  have h : LOperand.reg y ∈ ds ↔ y ∈ Haxc.regWrites (.Lopn ds o ss) := by
    grind [Haxc.regWrites]
  rw [← h]
  exact mem_foldl_insReg _ _ _

/-- One instruction keeps `ExpLe` under `expStep`. -/
theorem ExpLe.expStep {y : String} {st st' : Std.HashSet String × Std.HashSet String}
    (h : ExpLe y st st') (i : LinstrRM) :
    ExpLe y (RegionRemat.expStep st i) (RegionRemat.expStep st' i) := by
  obtain ⟨w, t⟩ := i
  cases w
  case Lopn => grind [ExpLe, mem_expStep_fst_iff, mem_expStep_snd_iff]
  all_goals simpa [ExpLe, RegionRemat.expStep] using h.1

/-- One instruction keeps `ExpLe` under `callExpStep`. -/
theorem ExpLe.callExpStep {y : String} {st st' : Std.HashSet String × Std.HashSet String}
    (h : ExpLe y st st') (i : LinstrRM) :
    ExpLe y (RegionRemat.callExpStep st i) (RegionRemat.callExpStep st' i) := by
  have hf : ∀ (l : List String) (X : Std.HashSet String),
      y ∈ l.foldl (fun x n => x.insert n) X ↔ y ∈ X ∨ y ∈ l := by
    intro l
    induction l <;> grind
  unfold RegionRemat.callExpStep
  split
  · split
    · grind [ExpLe]
    · exact h.expStep i
  · exact h.expStep i

/-- Outside the shadow instructions of a call, `callExpStep` is `expStep`. -/
theorem callExpStep_of_noCall {i : LinstrRM} (h : NoCall i)
    (st : Std.HashSet String × Std.HashSet String) : callExpStep st i = expStep st i := by
  grind [NoCall, callExpStep]

/-- The segment `s` of the instruction `i` is `i`, or `i` and `s` consist of operations that
    are no shadow instruction of a call, and the walk along `s` keeps `ExpLe` against `i`. -/
def SegExp (y : String) (i : LinstrRM) (s : List LinstrRM) : Prop :=
  s = [i] ∨ NoCall i ∧ (∀ j ∈ s, NoCall j) ∧
    ∀ st st', ExpLe y st st' → ExpLe y (expStep st i) (s.foldl expStep st')

/-- **`ExpLe` along a segmented rewrite**, for `expStep` and for `callExpStep`. -/
theorem expLe_flatten {R : LinstrRM → List LinstrRM → Prop} {y : String} {L : List LinstrRM}
    {segs : List (List LinstrRM)} (h : List.Forall₂ R L segs)
    (hR : ∀ i s, R i s → SegExp y i s) :
    ∀ st st', ExpLe y st st' →
      ExpLe y (L.foldl expStep st) (segs.flatten.foldl expStep st') ∧
      ExpLe y (L.foldl callExpStep st) (segs.flatten.foldl callExpStep st') := by
  have hs : ∀ i s, SegExp y i s → ∀ st st', ExpLe y st st' →
      ExpLe y (expStep st i) (s.foldl expStep st') ∧
      ExpLe y (callExpStep st i) (s.foldl callExpStep st') := by
    intro i s hE st st' hst
    have hc : (∀ j ∈ s, NoCall j) → ∀ st, s.foldl callExpStep st = s.foldl expStep st := by
      intro hj st
      exact List.foldl_ext _ _ st fun a j hjs => callExpStep_of_noCall (hj j hjs) a
    rcases hE with rfl | ⟨h1, h2, h3⟩
    · exact ⟨hst.expStep i, hst.callExpStep i⟩
    · grind [callExpStep_of_noCall]
  induction h with
  | nil => simp
  | cons hr h ih =>
    intro st st' hst
    have h1 := hs _ _ (hR _ _ hr) st st' hst
    simp only [List.foldl_cons, List.flatten_cons, List.foldl_append]
    exact ⟨(ih _ _ h1.1).1, (ih _ _ h1.2).2⟩

/-- **A segment of `placeChain` keeps the exposure of a kept name.** -/
theorem PlaceSeg.segExp {kept : String → Bool} {i : LinstrRM} {s : List LinstrRM} {y : String}
    (h : PlaceSeg kept i s) (hy : kept y = true) : SegExp y i s := by
  obtain ⟨w, t⟩ := i
  rcases h with rfl | ⟨x, ss, hi, rfl⟩ | ⟨o, d, a, b, c, ho, hi, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨⟨_, _, _, hi, callPrefix_eq_false (by decide +kernel)⟩, ?_, ?_⟩
    · intro j hj
      obtain rfl := List.mem_singleton.mp hj
      exact ⟨_, _, _, rfl, callPrefix_eq_false (by decide +kernel)⟩
    intro st st' hst
    have h1 : y ∈ (ss.filter (keptOp kept)).flatMap opRegNames ↔ y ∈ ss.flatMap opRegNames :=
      mem_flatMap_keptOp (by intro p hp; cases p <;> simp_all [keptOp, opRegNames]) _
    cases (show w = _ from hi)
    by_cases hx : kept x <;> simp only [List.foldl_cons, List.foldl_nil, chainPin, ExpLe,
      mem_expStep_fst_iff, mem_expStep_snd_iff, List.mem_append, h1] <;>
      grind [ExpLe, keptOp, dstReads, Haxc.regWrites]
  · refine Or.inr ⟨⟨_, _, _, hi, callPrefix_eq_false (by decide +kernel)⟩, ?_, ?_⟩
    · intro j hj
      have h1 : ∃ ds o' ss, j.1 = .Lopn ds o' ss ∧
          (o' = "MOV:64" ∨ o' = "LIVEPIN" ∨ o' = "ADD:64" ∨ o' = "ADCX:64") := by
        grind [twoAddr, chainPin]
      obtain ⟨ds, o', ss, h, h'⟩ := h1
      refine ⟨ds, o', ss, h, ?_⟩
      rcases h' with rfl | rfl | rfl | rfl <;> exact callPrefix_eq_false (by decide +kernel)
    intro st st' hst
    cases (show w = _ from hi)
    unfold twoAddr
    split_ifs <;> simp [ExpLe, chainPin, mem_expStep_fst_iff, mem_expStep_snd_iff, opRegNames,
      dstReads, Haxc.regWrites] <;> grind [ExpLe]

/-- A segment of `carrySplit` keeps the exposure of a name other than its fresh name. -/
theorem segExp_carrySegB {b : Nat} {i : LinstrRM} {s : List LinstrRM} {y : String}
    (h : CarrySegB b i s) (hy : ∀ m, b ≤ m → y ≠ bodyName m) : SegExp y i s := by
  obtain ⟨w, t⟩ := i
  rcases h with rfl | ⟨x, ss, m, hm, he, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨⟨_, _, _, he, callPrefix_eq_false (by decide +kernel)⟩, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> exact ⟨_, _, _, rfl, callPrefix_eq_false (by decide +kernel)⟩
    intro st st' hst
    have hy' := hy m hm
    cases (show w = _ from he)
    simp only [ExpLe, carryMov, List.foldl_cons, List.foldl_nil, mem_expStep_fst_iff,
      mem_expStep_snd_iff, Haxc.regWrites]
    grind [ExpLe, opRegNames, dstReads]

/-- A name an operation of the code reads or writes is below the fresh names of the code. -/
theorem ne_bodyName_of_mem_names {C : List LinstrRM} {y : String}
    (h : ∃ i ∈ C, ∃ ds o ss, i.1 = .Lopn ds o ss ∧ y ∈ (ds ++ ss).flatMap opRegNames) :
    ∀ m, freshBase C ≤ m → y ≠ bodyName m := by
  rintro m hm rfl
  obtain ⟨i, hi, ds, o, ss, hw, hn⟩ := h
  have := lt_freshBase hi hw hn (regIdx?_bodyName m)
  omega

/-- An exposed name of the walk is exposed at the start or is a name of an operation. -/
theorem names_of_mem_foldl {y : String} (L : List LinstrRM) :
    ∀ st : Std.HashSet String × Std.HashSet String,
      y ∈ (L.foldl expStep st).1 ∨ y ∈ (L.foldl callExpStep st).1 → y ∈ st.1 ∨
        ∃ i ∈ L, ∃ ds o ss, i.1 = .Lopn ds o ss ∧ y ∈ (ds ++ ss).flatMap opRegNames := by
  have h1 : ∀ st i, y ∈ (expStep st i).1 ∨ y ∈ (callExpStep st i).1 → y ∈ st.1 ∨
      ∃ ds o ss, i.1 = .Lopn ds o ss ∧ y ∈ (ds ++ ss).flatMap opRegNames := by
    have hd : ∀ w, y ∈ dstReads w → y ∈ opRegNames w := by
      intro w
      cases w <;> simp [dstReads, opRegNames]
    have hf : ∀ (l : List String) (X : Std.HashSet String),
        y ∈ l.foldl (fun x n => x.insert n) X ↔ y ∈ X ∨ y ∈ l := by
      intro l
      induction l <;> grind
    have he : ∀ st ds o ss t, y ∈ (expStep st (.Lopn ds o ss, t)).1 →
        y ∈ st.1 ∨ y ∈ (ds ++ ss).flatMap opRegNames := by
      intro st ds o ss t h
      rw [mem_expStep_fst_iff] at h
      grind
    intro st i
    obtain ⟨w, t⟩ := i
    cases w
    case Lopn ds o ss =>
      have h3 := he st ds o ss t
      have h2 : y ∈ (callExpStep st (.Lopn ds o ss, t)).1 →
          y ∈ st.1 ∨ y ∈ (ds ++ ss).flatMap opRegNames := by
        unfold callExpStep
        dsimp only
        split
        · grind
        · exact h3
      grind
    all_goals grind [callExpStep, expStep]
  induction L with
  | nil => simp
  | cons i L ih =>
    intro st h
    simp only [List.foldl_cons] at h
    rcases h with h | h
    · have h2 := ih _ (Or.inl h)
      have h3 := h1 st i
      clear ih h
      grind
    · have h2 := ih _ (Or.inr h)
      have h3 := h1 st i
      clear ih h
      grind

/-- **The exposed and the call-exposed names of the code are such names of `placeChain`.** -/
theorem expLe_placeChain {y : String} (hy : keptB keep code y = true) :
    (y ∈ exposedNames code → y ∈ exposedNames (placeChain keep code)) ∧
      (y ∈ callExposedNames code → y ∈ callExposedNames (placeChain keep code)) := by
  have h := expLe_flatten (forall₂_placeSegs keep code) (fun i s hR => hR.segExp hy)
    ({}, {}) ({}, {}) ⟨id, id⟩
  exact ⟨h.1.1, h.2.1⟩

/-- **The exposed and the call-exposed names of a code are such names of `carrySplit`.** -/
theorem expLe_carrySplit {C : List LinstrRM} {y : String} :
    (y ∈ exposedNames C → y ∈ exposedNames (carrySplit C)) ∧
      (y ∈ callExposedNames C → y ∈ callExposedNames (carrySplit C)) := by
  by_cases h0 : y ∈ exposedNames C ∨ y ∈ callExposedNames C
  case pos =>
    have h1 := (names_of_mem_foldl C ({}, {}) h0).resolve_left (by simp)
    have h2 := expLe_flatten (forall₂_carrySplitGoB (freshBase C) 0 0 C)
      (fun i s hR => segExp_carrySegB hR (ne_bodyName_of_mem_names h1)) ({}, {}) ({}, {}) ⟨id, id⟩
    exact ⟨h2.1.1, h2.2.1⟩
  grind

/-- **The local renaming keeps every name of `keptB`**, the names read after a call before they
    are written again included. -/
theorem localOkK_placeChain_of_keptB {n : String} (h : keptB keep code n = true) :
    localOkK keep (carrySplit (placeChain keep code)) n = false := by
  have h1 := expLe_placeChain h
  have h2 := expLe_carrySplit (C := placeChain keep code) (y := n)
  simp only [keptB, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h <;> simp_all [localOkK, localOk]

end CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace
