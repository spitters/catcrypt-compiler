/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapTouch
import all Init.Data.String.TakeDrop
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-!
# The names the local renaming keeps in the carry chains

## Main results

* `expoP_placeChain`, `localOkK_placeChain`: the exposed names of the code are exposed in the
  output, and the local renaming keeps them.
* `touches_allocPrep_placeChain`: a kept name an instruction of the code touches is touched by
  an instruction that comes from it.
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
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (opNames)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInitSort
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapPins (TouchW)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapFinal

variable {keep : List String} {code : List LinstrRM}

/-! ## 1. The names the renaming keeps -/

/-- A list of instructions reads `y` before it writes it when its first instruction reads `y`,
    or does not write it and the rest reads it before it writes it. -/
theorem exists_read_cons {y : String} {i : LinstrRM} {s : List LinstrRM} :
    (∃ (t : Nat) (j : LinstrRM), (i :: s)[t]? = some j ∧ y ∈ Haxc.regReads j.1 ∧
      ∀ (t' : Nat) (j' : LinstrRM), t' < t → (i :: s)[t']? = some j' →
        y ∉ Haxc.regWrites j'.1) ↔
    y ∈ Haxc.regReads i.1 ∨ (y ∉ Haxc.regWrites i.1 ∧
      ∃ (t : Nat) (j : LinstrRM), s[t]? = some j ∧ y ∈ Haxc.regReads j.1 ∧
        ∀ (t' : Nat) (j' : LinstrRM), t' < t → s[t']? = some j' →
          y ∉ Haxc.regWrites j'.1) := by
  constructor
  · rintro ⟨t, j, hj, hr, hw⟩
    cases t with
    | zero => grind
    | succ t =>
      have h0 : y ∉ Haxc.regWrites i.1 := hw 0 i (by omega) rfl
      have h1 : ∀ t' j', t' < t → s[t']? = some j' → y ∉ Haxc.regWrites j'.1 := by grind
      grind
  · intro h
    rcases h with h | ⟨h, t, j, hj, hr, hw⟩
    · refine ⟨0, i, ?_, ?_, ?_⟩ <;> grind
    · refine ⟨t + 1, j, ?_, ?_, ?_⟩ <;> grind

/-- The names of the kept operands of a list, under a map `f` to names that gives `y` at kept
    operands only, are those of the list. -/
theorem mem_flatMap_keptOp {kept : String → Bool} {f : LOperand → List String} {y : String}
    (hf : ∀ p, y ∈ f p → keptOp kept p = true) (l : List LOperand) :
    y ∈ (l.filter (keptOp kept)).flatMap f ↔ y ∈ l.flatMap f := by
  grind

/-- **A segment satisfies `SegOK` at a kept name**: it reads the name before it writes it when
    its instruction reads the name, and writes it only when its instruction does. -/
theorem PlaceSeg.segOK {kept : String → Bool} {i : LinstrRM} {s : List LinstrRM} {y : String}
    (h : PlaceSeg kept i s) (hy : kept y = true) : SegOK y i s := by
  rcases h with rfl | ⟨x, ss, hi, rfl⟩ | ⟨o, d, a, b, c, ho, hi, rfl⟩
  · exact segOK_of_pre (pre := []) (by simp)
  · unfold SegOK
    rw [exists_read_cons, hi]
    have h1 : y ∈ Haxc.regReads (chainPin ([.reg x].filter (keptOp kept))
        (ss.filter (keptOp kept))).1 ↔ y ∈ Haxc.regReads (.Lopn [.reg x] "ADCXHI:64" ss) := by
      simp only [chainPin, Haxc.regReads, List.mem_append]
      rw [mem_flatMap_keptOp, mem_flatMap_keptOp] <;> intro p hp <;> cases p <;>
        simp_all [keptOp]
    have h2 : y ∈ Haxc.regWrites (chainPin ([.reg x].filter (keptOp kept))
        (ss.filter (keptOp kept))).1 → y ∈ Haxc.regWrites (.Lopn [.reg x] "ADCXHI:64" ss) := by
      simp only [chainPin, Haxc.regWrites]
      grind
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro hn
      exact absurd ⟨_, _, _, hi⟩ hn
    · grind
    · grind
  · unfold SegOK twoAddr
    split_ifs <;> simp only [List.nil_append, List.cons_append, exists_read_cons] <;>
      simp [chainPin, Haxc.regReads, Haxc.regWrites, IsLopn, hi] <;> grind

/-- A name read before it is written in a block of the code is a name of `keptB`. -/
theorem keptB_of_expoP {y : String} (h : ExpoP code y) : keptB keep code y = true := by
  have := mem_exposedNames_of_expoP h
  simp [keptB, this]

/-- **`ExpoP` passes to the output.** -/
theorem expoP_placeChain {y : String} (h : ExpoP code y) : ExpoP (placeChain keep code) y :=
  expoP_flatten (forall₂_placeSegs keep code)
    (fun _ _ _ hR => hR.segOK (keptB_of_expoP h)) h

/-- **The local renaming keeps a name of the output** that is no body register, is read after
    the code, or is read before it is written in a block of the code. -/
theorem localOkK_placeChain {n : String}
    (h : regIdx? n = none ∨ n ∈ keep ∨ ExpoP code n) :
    localOkK keep (carrySplit (placeChain keep code)) n = false := by
  rcases h with h | h | h
  · simp [localOkK, localOk, h]
  · simp [localOkK, h]
  · have := mem_exposedNames_of_expoP (expoP_carrySplit (expoP_placeChain (keep := keep) h))
    simp [localOkK, localOk, this]

/-- **A kept name an instruction touches is touched in its segment.** -/
theorem PlaceSeg.touchW {kept : String → Bool} {i : LinstrRM} {s : List LinstrRM} {n : String}
    (h : PlaceSeg kept i s) (hn : kept n = true) (ht : TouchW n i.1) :
    ∃ (t : Nat) (c : LinstrRM), s[t]? = some c ∧ TouchW n c.1 := by
  have hs : ∃ c ∈ s, TouchW n c.1 := by
    obtain ⟨ds, o', ss', hw, hns⟩ := ht
    rcases h with rfl | ⟨x, ss, hi, rfl⟩ | ⟨o, d, a, b, c, ho, hi, rfl⟩
    · grind [TouchW]
    · obtain ⟨rfl, rfl, rfl⟩ : ds = [.reg x] ∧ o' = "ADCXHI:64" ∧ ss' = ss := by grind
      refine ⟨_, List.mem_singleton_self _, _, _, _, rfl, ?_⟩
      rcases hns with hns | hns
      · obtain rfl : n = x := by simpa [LOperand.regName?] using hns
        simp [keptOp, hn, LOperand.regName?]
      · have hp : ∀ p, n ∈ LOperand.srcRegNames p → keptOp kept p = true := by
          intro p hp
          cases p <;> simp_all [keptOp, LOperand.srcRegNames]
        grind [mem_flatMap_keptOp]
    · obtain ⟨rfl, rfl, rfl⟩ : ds = [.reg d] ∧ o' = "ADCX:64" ∧
        ss' = [.reg a, .reg b, .reg c] := by grind
      have h4 : n = d ∨ n = a ∨ n = b ∨ n = c := by
        simpa [LOperand.regName?, LOperand.srcRegNames, or_assoc] using hns
      unfold twoAddr
      split_ifs <;> simp [TouchW, chainPin, LOperand.regName?, LOperand.srcRegNames] <;> grind
  obtain ⟨c, hc, hcn⟩ := hs
  obtain ⟨t, ht⟩ := List.mem_iff_getElem?.mp hc
  grind

/-- **The touches of a kept name through the output and the allocation input passes**, segment
    by segment: `lo j` is the first position of the instructions that come from the instruction
    `j` of the code. -/
theorem touches_allocPrep_placeChain (keep : List String) (code : List LinstrRM) :
    ∃ lo : Nat → Nat, (∀ j j', j < j' → j' ≤ code.length → lo j < lo j')
      ∧ lo code.length = (allocPrep keep (placeChain keep code)).length
      ∧ ∀ j i n, code[j]? = some i → TouchW n i.1 → keptB keep code n = true →
        localOkK keep (carrySplit (placeChain keep code)) n = false →
        ∃ q i', lo j ≤ q ∧ q < lo (j + 1)
          ∧ (allocPrep keep (placeChain keep code))[q]? = some i' ∧ TouchW n i'.1 := by
  obtain ⟨lo, h1, h2, h3⟩ := touches_allocPrep keep (placeChain keep code)
  have hf := forall₂_placeSegs keep code
  have hl : (placeSegs keep code).length = code.length := hf.length_eq.symm
  have hne : ∀ s ∈ placeSegs keep code, s ≠ [] := by
    intro s hs
    obtain ⟨i, hi, hr⟩ := exists_mem_of_forall₂ hf hs
    have := placeSeg_segR _ i s hr
    grind
  have he : segStart (placeSegs keep code) code.length = (placeChain keep code).length := by
    simp [placeChain, ← hl, segStart_length]
  have hb : ∀ j, j ≤ code.length →
      segStart (placeSegs keep code) j ≤ (placeChain keep code).length := by
    intro j hj
    have := segStart_mono (placeSegs keep code) hj
    omega
  have hle : ∀ a b, a ≤ b → b ≤ (placeChain keep code).length → lo a ≤ lo b := by
    intro a b hab hb'
    rcases Nat.lt_or_eq_of_le hab with h | h
    · exact (h1 a b h hb').le
    · simp [h]
  refine ⟨fun j => lo (segStart (placeSegs keep code) j), ?_, ?_, ?_⟩
  · intro j j' hj hj'
    have := segStart_lt hne hj (by omega)
    grind
  · grind
  · intro j i n hi ht hk hn
    have hj : j < code.length := by grind
    obtain ⟨s, hs, hr⟩ := forall₂_getElem?_left hf hi
    obtain ⟨t, c, hc, hcn⟩ := hr.touchW hk ht
    have hts : t < s.length := by grind
    have hg := (getElem?_flatten_segStart hs hts).trans hc
    have hsu := segStart_succ hs
    have hbj := hb (j + 1) (by omega)
    obtain ⟨q, i', hq1, hq2, hq3, hq4⟩ := h3 _ c n hg hcn hn
    have h5 := hle (segStart (placeSegs keep code) j) _ (Nat.le_add_right _ t) (by omega)
    have h6 : lo (segStart (placeSegs keep code) j + t + 1) ≤
        lo (segStart (placeSegs keep code) (j + 1)) := hle _ _ (by omega) hbj
    have h7 : lo (segStart (placeSegs keep code) j) ≤ q := by omega
    have h8 : q < lo (segStart (placeSegs keep code) (j + 1)) := by omega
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
