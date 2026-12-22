/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapPins
public import CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTVBlocks

/-!
# Touches and exposed names through the allocation-input passes

This module relates the names that the instructions of a code touch, and the names that a block
reads before it writes them, to those of the output of the passes before the allocation.

## Main definitions

* `segStart`: the position at which a segment starts in the flattened segments.
* `ExpoP`: a block of the code reads the name before it writes it.
* `SegOK`: a segment that keeps the exposure of a name at its instruction.

## Main results

* `touch_or_live`: a live name is touched before or live at the start.
* `touches_allocPrep`: the passes `allocPrep` keep the touches of a name they do not rename.
* `expoP_flatten`, `expoP_carrySplit`, `mem_exposedNames_of_expoP`: exposure through segments and
  `carrySplit`, and in the table `exposedNames`.
* `keptB_of_mem_crossNames`: a name of `crossNames` fixed by the pairs is read after the
  code or not renamed.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapFinal

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (findLabelMem)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames regDefs
  arrUse? jumpLabel? storeHit?)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.X86Backend.TwoAddrLegalize (x86Data)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ToLprogFaithfulRAInterference (LiveAt)
open RegionAllocMapComplete RegionAllocMapPins RegionAllocMapAlign RegionAllocMapClose

/-! ## 1. Touches -/

/-- A name a renamed instruction touches is the image of a name the instruction touches. -/
theorem touchW_renRM {τ : String → String} {i : LinstrRM} {y : String}
    (h : TouchW y (JasminLsemExportTransfer.renRM τ i).1) :
    ∃ y0, τ y0 = y ∧ TouchW y0 i.1 := by
  have hreg : ∀ o : LOperand, (JasminLsemExportTransfer.renOperand τ o).regName?
      = o.regName?.map τ := by
    intro o; cases o <;> rfl
  have hsrc : ∀ o : LOperand, (JasminLsemExportTransfer.renOperand τ o).srcRegNames
      = o.srcRegNames.map τ := by
    intro o; cases o <;> rfl
  obtain ⟨w, tag⟩ := i
  obtain ⟨ds, o, ss, hw, hy⟩ := h
  cases w with
  | Lopn ds0 o0 ss0 =>
    simp only [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
      LinstrR.Lopn.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    have e1 : (ds0.map (JasminLsemExportTransfer.renOperand τ)).head?.bind LOperand.regName?
        = (ds0.head?.bind LOperand.regName?).map τ := by
      cases ds0 <;> simp [hreg]
    have e2 : (ss0.map (JasminLsemExportTransfer.renOperand τ)).flatMap LOperand.srcRegNames
        = (ss0.flatMap LOperand.srcRegNames).map τ := by
      simp [List.flatMap_map, hsrc, List.map_flatMap]
    rw [e1, e2] at hy
    rcases hy with hy | hy
    · cases hd : ds0.head?.bind LOperand.regName? with
      | none => rw [hd] at hy; cases hy
      | some d =>
        rw [hd] at hy
        refine ⟨d, ?_, ds0, o0, ss0, rfl, Or.inl ?_⟩
        · simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hy
          exact hy.symm
        · simp [hd]
    · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
      exact ⟨y0, rfl, ds0, o0, ss0, rfl, Or.inr hy0⟩
  | _ => simp [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR] at hw

/-- An instruction of the shape `CoShape` touches every register name it writes. -/
theorem touchW_of_regDefs {i : LinstrRM} (hc : CoShape i) {x : String} (hx : x ∈ regDefs i) :
    TouchW x i.1 := by
  have hsub : x ∈ defNames i.1 := by
    unfold regDefs JasminLsemExportRegAlloc.memRegDefs at hx
    split_ifs at hx <;> simp_all
  obtain ⟨w, tag⟩ := i
  cases w with
  | Lopn ds o ss =>
    obtain ⟨x', rfl⟩ := hc.2.2 ds o ss rfl
    simp only [defNames, List.flatMap_cons, JasminLsemExportRewrites.opNames, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hsub
    subst hsub
    exact ⟨_, o, ss, rfl, Or.inl (by simp [LOperand.regName?])⟩
  | _ => simp [defNames] at hsub

/-- A name an instruction touches is touched at the same position of the code with its
    self-moves pinned. -/
theorem touchW_pinSelfMoves {C : List LinstrRM} {q : Nat} {j iP : LinstrRM} {y : String}
    (hj : C[q]? = some j) (hP : (pinSelfMoves C)[q]? = some iP) (ht : TouchW y j.1) :
    TouchW y iP.1 := by
  obtain ⟨j', hj', hc⟩ := getElem?_pinSelfMoves C q iP hP
  rw [hj] at hj'
  obtain rfl := Option.some.inj hj'
  rcases hc with rfl | ⟨t, a, z, sc, w, n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ht
  · obtain ⟨ds, o, ss, hw, hy⟩ := ht
    cases hw
    refine ⟨_, _, _, rfl, ?_⟩
    simp [LOperand.regName?, LOperand.srcRegNames] at hy ⊢
    grind
  · obtain ⟨ds, o, ss, hw, hy⟩ := ht
    cases hw
    refine ⟨_, _, _, rfl, ?_⟩
    simp [LOperand.regName?, LOperand.srcRegNames] at hy ⊢
    grind

/-- **A live name is touched before or live at the start**: in a code whose instructions at
    the positions `n + q`, `q < m`, have the shape `CoShape`, a name live at `n + m` is touched
    by one of these instructions or is live at `n`. -/
theorem touch_or_live {L : List LinstrRM} {outs : List String} {y : String} {n : Nat} :
    ∀ m, (∀ q, q < m → ∃ i, L[n + q]? = some i ∧ CoShape i) →
      PLiveR L outs (n + m) y →
      (∃ q i, q < m ∧ L[n + q]? = some i ∧ TouchW y i.1) ∨ PLiveR L outs n y := by
  intro m
  induction m with
  | zero => intro _ h; exact Or.inr (by simpa using h)
  | succ m ih =>
    intro hL h
    obtain ⟨i, hi, hc⟩ := hL m (by omega)
    by_cases ht : TouchW y i.1
    · exact Or.inl ⟨m, i, by omega, hi, ht⟩
    · have h' : PLiveR L outs (n + m) y :=
        .next hi hc.1 (fun ds o ss _ hd => ht (touchW_of_regDefs hc hd)) h
      rcases ih (fun q hq => hL q (by omega)) h' with ⟨q, i', hq, hi', ht'⟩ | h0
      · exact Or.inl ⟨q, i', by omega, hi', ht'⟩
      · exact Or.inr h0

/-! ## 2. Segments and exposed names -/

section CoverKeep

open CatCrypt.Crypto.SecureCompilation
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (findLabelMem IsLopn)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames regDefs
  jumpLabel?)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.X86Backend.ToLprogFaithfulRAInterference (LiveAt)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapComplete
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapPins
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapAlign
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapClose
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (srcOf argPairs argBind)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat (allocPrep localOkK localOk localNames
  localGo carrySplit carrySplitSegs carrySplitGo carrySite? carryMov CarrySeg rematReach
  rematReachSegs ReachSegW InstrFix OpFix TiedRen exposedNames fixedNames expStep freshBase
  regIdx? bodyName idxPin CarrySegB
  forall₂_carrySplitGoB withIdxReg idxReg? renameDst opRegNames dstReads)
open CatCrypt.Crypto.SecureCompilation.X86Backend.AllocCheck.LcmdCFG (cfgOf isLeader CFG isTermR
  isLabelR)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTV (build_blk blockAt_some
  leaderStarts_get isLeader_toArray)

/-! ### Segments -/

section Segs

variable {β γ : Type}

/-- The start of the segment `j` in the flattened segments. -/
def segStart (segs : List (List β)) (j : Nat) : Nat := (segs.take j).flatten.length

/-- The start of the next segment is the start of a segment plus its length. -/
theorem segStart_succ {segs : List (List β)} {j : Nat} {s : List β} (hs : segs[j]? = some s) :
    segStart segs (j + 1) = segStart segs j + s.length := by
  simp [segStart, List.take_add_one, hs]

/-- The element `t` of the segment `j` is the element at `segStart segs j + t` of the
    flattened segments. -/
theorem getElem?_flatten_segStart {segs : List (List β)} {j t : Nat} {s : List β}
    (hs : segs[j]? = some s) (ht : t < s.length) :
    segs.flatten[segStart segs j + t]? = s[t]? := by
  have hsplit : segs = segs.take j ++ s :: segs.drop (j + 1) := by
    conv_lhs => rw [← List.take_append_drop j segs]
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hs).1,
      (List.getElem?_eq_some_iff.mp hs).2]
  have hf : segs.flatten = (segs.take j).flatten ++ (s ++ (segs.drop (j + 1)).flatten) := by
    conv_lhs => rw [hsplit]
    rw [List.flatten_append, List.flatten_cons]
  rw [hf, segStart,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left ht]

/-- `segStart` is monotone. -/
theorem segStart_mono (segs : List (List β)) {j j' : Nat} (h : j ≤ j') :
    segStart segs j ≤ segStart segs j' := by
  unfold segStart
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [List.take_add]

/-- With non-empty segments, `segStart` is strictly monotone up to the number of segments. -/
theorem segStart_lt {segs : List (List β)} (hne : ∀ s ∈ segs, s ≠ []) {j j' : Nat}
    (h : j < j') (h' : j' ≤ segs.length) : segStart segs j < segStart segs j' := by
  obtain ⟨s, hs⟩ : ∃ s, segs[j]? = some s := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have h1 := segStart_succ hs
  have h2 := segStart_mono segs (show j + 1 ≤ j' by omega)
  have h3 : s ≠ [] := hne s (List.mem_of_getElem? hs)
  have h4 : 0 < s.length := List.length_pos_iff.mpr h3
  omega

/-- The start of the end is the length of the flattened segments. -/
theorem segStart_length (segs : List (List β)) :
    segStart segs segs.length = segs.flatten.length := by
  simp [segStart]

/-- The element at a position of the left list of `List.Forall₂ R` is related to the element at
    the same position of the right list. -/
theorem forall₂_getElem?_left {R : β → γ → Prop} {l : List β} {l' : List γ}
    (h : List.Forall₂ R l l') {j : Nat} {a : β} (ha : l[j]? = some a) :
    ∃ b, l'[j]? = some b ∧ R a b := by
  induction h generalizing j with
  | nil => simp at ha
  | cons hr _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ⊢
      subst ha
      exact ⟨_, rfl, hr⟩
    | succ j => simpa using ih (by simpa using ha)

end Segs

/-! ### Touches through the passes -/

/-- A touch of an instruction is a touch of an element of its segment of `carrySplit`. -/
theorem touchW_carrySeg {i : LinstrRM} {s : List LinstrRM} (h : CarrySeg i s) {n : String}
    (ht : TouchW n i.1) : ∃ (t : Nat) (c : LinstrRM), s[t]? = some c ∧ TouchW n c.1 := by
  rcases h with rfl | ⟨x, ss, m, hi, rfl⟩
  · exact ⟨0, i, rfl, ht⟩
  · obtain ⟨ds, o, ss', hw, hn⟩ := ht
    rw [hi] at hw
    simp only [LinstrR.Lopn.injEq] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    rcases hn with hn | hn
    · refine ⟨1, carryMov x (bodyName m), rfl, ⟨_, _, _, rfl, Or.inl ?_⟩⟩
      simpa [LOperand.regName?] using hn
    · exact ⟨0, _, rfl, ⟨_, _, _, rfl, Or.inr hn⟩⟩

/-- A touch of a name the renaming keeps is a touch of the renamed instruction. -/
theorem touchW_instrFix {F : String → Prop} {i j : LinstrRM} (h : InstrFix F i j) {n : String}
    (hF : F n) (ht : TouchW n i.1) : TouchW n j.1 := by
  obtain ⟨ds, o, ss, hw, hn⟩ := ht
  simp only [InstrFix, hw] at h
  obtain ⟨ds', ss', rfl, hd, hs⟩ := h
  refine ⟨ds', o, ss', rfl, ?_⟩
  rcases hn with hn | hn
  · left
    cases hd with
    | nil => simp at hn
    | cons hop _ => cases hop <;> simp_all [LOperand.regName?]
  · right
    obtain ⟨op, hop, hn⟩ := List.mem_flatMap.mp hn
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hop
    obtain ⟨op', hq', hr⟩ := forall₂_getElem?_left hs hq
    refine List.mem_flatMap.mpr ⟨op', List.mem_of_getElem? hq', ?_⟩
    cases hr <;> grind [LOperand.srcRegNames]

/-- A touch of an instruction is a touch of an element of its segment of `rematReach`. -/
theorem touchW_reachSegW {L : List LinstrRM} {i : LinstrRM} {s : List LinstrRM}
    (h : ReachSegW L i s) {n : String} (ht : TouchW n i.1) :
    ∃ (t : Nat) (c : LinstrRM), s[t]? = some c ∧ TouchW n c.1 := by
  rcases h with rfl | ⟨x, d, m, hx, -, -, -, rfl⟩
  · exact ⟨0, i, rfl, ht⟩
  · obtain ⟨ds, o, ss, hw, hn⟩ := ht
    by_cases hnx : n = x
    · subst hnx
      exact ⟨2, idxPin n, rfl, ⟨_, _, _, rfl, Or.inr (by simp [LOperand.srcRegNames])⟩⟩
    · rw [hw] at hx
      obtain ⟨b, s, rest, rfl⟩ : ∃ b s rest, ss = .arrIdx b x s :: rest := by
        unfold idxReg? at hx
        split at hx <;> (try split_ifs at hx) <;> simp_all
      refine ⟨1, (withIdxReg (bodyName m) i.1, i.2), rfl, ?_⟩
      rw [hw]
      refine ⟨ds, o, _, rfl, ?_⟩
      simp_all [LOperand.srcRegNames]
      grind

/-- **Leaf T.** The touches of a name the passes do not rename, segment by segment: `lo j` is
    the first position of the segment of the instruction `j`. -/
theorem touches_allocPrep (keep : List String) (A : List LinstrRM) :
    ∃ lo : Nat → Nat, (∀ j j', j < j' → j' ≤ A.length → lo j < lo j')
      ∧ lo A.length = (allocPrep keep A).length
      ∧ ∀ j i n, A[j]? = some i → TouchW n i.1 → localOkK keep (carrySplit A) n = false →
        ∃ q i', lo j ≤ q ∧ q < lo (j + 1) ∧ (allocPrep keep A)[q]? = some i'
          ∧ TouchW n i'.1 := by
  set S1 := carrySplitSegs A 0 with hS1
  have h1 : List.Forall₂ CarrySeg A S1 := RegionRemat.forall₂_carrySplitSegs A 0
  set C1 := carrySplit A with hC1def
  have hC1 : C1 = S1.flatten := rfl
  set L := localNames keep C1 with hLdef
  have h2 : List.Forall₂
      (fun i j => InstrFix (fun n => localOkK keep C1 n = false) i j ∧ TiedRen i j) C1 L := by
    rw [hLdef, localNames]
    exact RegionRemat.forall₂_localGo_fix (fun n h hF => by simp_all) _ _ _ _
      (RegionRemat.frozen_empty _)
  set S2 := rematReachSegs L with hS2
  have h3 : List.Forall₂ (ReachSegW L) L S2 := RegionRemat.forall₂_rematReachSegsW L
  have hP : allocPrep keep A = S2.flatten := rfl
  have hne1 : ∀ s ∈ S1, s ≠ [] := by
    intro s hs
    obtain ⟨i, -, hc⟩ := RegionRemat.exists_mem_of_forall₂ h1 hs
    rcases hc with rfl | ⟨_, _, _, _, rfl⟩ <;> simp
  have hne2 : ∀ s ∈ S2, s ≠ [] := by
    intro s hs
    obtain ⟨i, -, hc⟩ := RegionRemat.exists_mem_of_forall₂ h3 hs
    rcases hc with rfl | ⟨_, _, _, _, _, _, _, rfl⟩ <;> simp
  have hl1 : S1.length = A.length := h1.length_eq.symm
  have hl2 : L.length = C1.length := h2.length_eq.symm
  have hl3 : S2.length = L.length := h3.length_eq.symm
  have hfl1 : S1.flatten.length = S2.length := by rw [← hC1, hl3, hl2]
  refine ⟨fun j => segStart S2 (segStart S1 j), ?_, ?_, ?_⟩
  · intro j j' h h'
    have ha := segStart_lt hne1 h (by omega)
    have hb := segStart_mono S1 (show j' ≤ S1.length by omega)
    rw [segStart_length] at hb
    exact segStart_lt hne2 ha (by omega)
  · change segStart S2 (segStart S1 A.length) = (allocPrep keep A).length
    rw [← hl1, segStart_length, hfl1, segStart_length, hP]
  · intro j i n hj ht hk
    obtain ⟨s1, hs1, hc⟩ := forall₂_getElem?_left h1 hj
    obtain ⟨t, c, hct, htc⟩ := touchW_carrySeg hc ht
    have htl : t < s1.length := (List.getElem?_eq_some_iff.mp hct).1
    have hC1c : C1[segStart S1 j + t]? = some c := by
      rw [hC1, getElem?_flatten_segStart hs1 htl, hct]
    obtain ⟨c', hc', hfx, -⟩ := forall₂_getElem?_left h2 hC1c
    have htc' := touchW_instrFix hfx hk htc
    obtain ⟨s2, hs2, hr⟩ := forall₂_getElem?_left h3 hc'
    obtain ⟨t2, c2, hct2, htc2⟩ := touchW_reachSegW hr htc'
    have ht2l : t2 < s2.length := (List.getElem?_eq_some_iff.mp hct2).1
    have e1 := segStart_succ hs1
    have e2 := segStart_succ hs2
    have m1 := segStart_mono S2 (show segStart S1 j ≤ segStart S1 j + t by omega)
    have m2 := segStart_mono S2 (show segStart S1 j + t + 1 ≤ segStart S1 (j + 1) by omega)
    refine ⟨segStart S2 (segStart S1 j + t) + t2, c2, ?_, ?_, ?_, htc2⟩
    · beta_reduce
      omega
    · beta_reduce
      omega
    rw [hP, getElem?_flatten_segStart hs2 ht2l, hct2]

/-! ### Touches behind a position and before a write -/

/-- The position in `backEdgePins P` of the position `k` of `P`. -/
abbrev bp (P : List LinstrRM) (k : Nat) : Nat := insPos (bePre (liveRegTab P []) P) P 0 k

/-- **Leaf F.** A name live after the position `k` of `P` is read after the code or touched in
    `backEdgePins P` behind the image of `k` (the forward part of `liveAt_hull`). -/
theorem fwd_touch_backEdgePins {P : List LinstrRM} {O : List String} {k : Nat}
    {y : String} (hy : PLiveR P O (k + 1) y) :
    y ∈ O ∨ ∃ jA iA, bp P k < jA ∧ (backEdgePins P)[jA]? = some iA ∧ TouchW y iA.1 := by
  have hac : backEdgePins P = insBefore (bePre (liveRegTab P []) P) P 0 :=
    backEdgePins_eq_insBefore P
  rcases pLiveR_or_outs hy with h | h
  · right
    rcases liveRegTab_fwd (liveRegTab_stable P []) (mem_liveRegTab_iff.mpr h) with
      ⟨j, i', hj, hi', hu⟩ | ⟨j, i', l, p, hj, hi', hl, -, -, ns, hpin, hns⟩
    · have hjl : j < P.length := (List.getElem?_eq_some_iff.mp hi').1
      refine ⟨bp P j, i', insPos_lt (ins := bePre (liveRegTab P []) P) P 0
        (show k < j by omega) hjl.le, ?_, touchW_of_useNames hu⟩
      rw [hac, getElem?_insPos P 0 j hjl, hi']
    · have hbe : bePre (liveRegTab P []) P j i'
          = [(.Lopn [.reg "%livepin"] "LIVEPIN" (ns.map LOperand.reg), .reg none)] := by
        rw [← hpin]
        obtain ⟨w, tg⟩ := i'
        cases w <;> simp_all [bePre, jumpLabel?]
      obtain ⟨b, hb1, hb2, hb3⟩ :=
        insBefore_pre (ins := bePre (liveRegTab P []) P) P 0 j i' hi'
      rw [Nat.zero_add, hbe] at hb1 hb2
      have hb0 := hb2 0 (by simp)
      have hkb := hb3 k (by omega)
      refine ⟨b, (.Lopn [.reg "%livepin"] "LIVEPIN" (ns.map LOperand.reg), .reg none), hkb, ?_,
        ⟨_, _, _, rfl, Or.inr ?_⟩⟩
      · rw [Nat.add_zero] at hb0
        rw [hac, hb0]
        rfl
      · simpa [List.flatMap_map, LOperand.srcRegNames] using hns
  · exact Or.inl h

/-- An instruction of the shape `CoShape` writes at most one register name. -/
theorem regDefs_eq_of_coShape {i : LinstrRM} (hc : CoShape i) {x y : String}
    (hx : x ∈ regDefs i) (hy : y ∈ regDefs i) : x = y := by
  have hsx : x ∈ defNames i.1 := by
    unfold regDefs JasminLsemExportRegAlloc.memRegDefs at hx
    split_ifs at hx <;> simp_all
  have hsy : y ∈ defNames i.1 := by
    unfold regDefs JasminLsemExportRegAlloc.memRegDefs at hy
    split_ifs at hy <;> simp_all
  obtain ⟨w, tag⟩ := i
  cases w with
  | Lopn ds o ss =>
    obtain ⟨x', rfl⟩ := hc.2.2 ds o ss rfl
    simp only [defNames, JasminLsemExportRewrites.opNames, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.mem_singleton] at hsx hsy
    rw [hsx, hsy]
  | _ => simp [defNames] at hsx

/-- **Leaf B.** A name live after a write of another name is touched strictly before the
    write, or live at the start. -/
theorem touch_lt_or_live {L : List LinstrRM} {outs : List String} {y x : String} {n m : Nat}
    {i : LinstrRM} (hL : ∀ q, q < m + 1 → ∃ i, L[n + q]? = some i ∧ CoShape i)
    (hi : L[n + m]? = some i) (hx : x ∈ regDefs i) (hyx : y ≠ x)
    (hy : PLiveR L outs (n + m + 1) y) :
    (∃ q i', q < m ∧ L[n + q]? = some i' ∧ TouchW y i'.1) ∨ PLiveR L outs n y := by
  obtain ⟨i0, hi0, hc⟩ := hL m (by omega)
  rw [hi] at hi0
  obtain rfl := Option.some.inj hi0
  have hm : PLiveR L outs (n + m) y := by
    by_cases hu : y ∈ useNames i.1
    · exact .read hi hu
    · exact .next hi hc.1 (fun _ _ _ _ hd => hyx (regDefs_eq_of_coShape hc hd hx)) hy
  exact touch_or_live m (fun q hq => hL q (by omega)) hm

/-! ### The names the merge keeps are not renamed -/

/-- The name `y` is read at the position `p` of `L` and written at no position from `s` to `p`,
    and `s` is the start of `L` or follows an instruction that is no `Lopn`. -/
def ExpoP (L : List LinstrRM) (y : String) : Prop :=
  ∃ s p i, s ≤ p ∧ L[p]? = some i ∧ y ∈ Haxc.regReads i.1
    ∧ (∀ q j, s ≤ q → q < p → L[q]? = some j → y ∉ Haxc.regWrites j.1)
    ∧ (s = 0 ∨ ∃ j, L[s - 1]? = some j ∧ ¬ IsLopn j)

/-- The written set of `expStep` after an instruction that is no `Lopn` is empty. -/
theorem expStep_snd_of_not_lopn {st : Std.HashSet String × Std.HashSet String} {i : LinstrRM}
    (h : ¬ IsLopn i) : (expStep st i).2 = {} := by
  obtain ⟨w, t⟩ := i
  cases w with
  | Lopn ds o ss => exact absurd ⟨ds, o, ss, rfl⟩ h
  | _ => rfl

/-- A name no instruction of `M` writes stays out of the written set of `expStep`. -/
theorem not_mem_foldl_expStep_snd {y : String} : ∀ (M : List LinstrRM)
    (st : Std.HashSet String × Std.HashSet String),
    (∀ j ∈ M, y ∉ Haxc.regWrites j.1) → y ∉ st.2 → y ∉ (M.foldl expStep st).2
  | [], _, _, h => h
  | j :: M, st, hM, h => by
    refine not_mem_foldl_expStep_snd M _ (fun j' hj' => hM j' (List.mem_cons_of_mem _ hj')) ?_
    have hj := hM j List.mem_cons_self
    obtain ⟨w, t⟩ := j
    unfold expStep
    cases w with
    | Lopn ds o ss =>
      simp only
      rw [RegionRemat.mem_foldl_insReg]
      rintro (h' | h')
      · exact h h'
      · exact hj (by simp only [Haxc.regWrites, List.mem_flatMap]; exact ⟨_, h', by simp⟩)
    | _ => simp

/-- A name an instruction reads, outside the written set, enters the exposed set of
    `expStep`. -/
theorem mem_expStep_fst {st : Std.HashSet String × Std.HashSet String} {i : LinstrRM}
    {y : String} (hr : y ∈ Haxc.regReads i.1) (hw : y ∉ st.2) : y ∈ (expStep st i).1 := by
  obtain ⟨w, t⟩ := i
  cases w with
  | Lopn ds o ss =>
    unfold expStep
    simp only
    rw [RegionRemat.mem_foldl_insRd]
    refine Or.inr ⟨?_, hw⟩
    simp only [Haxc.regReads, List.mem_append, List.mem_flatMap] at hr ⊢
    rcases hr with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
    · exact Or.inl ⟨a, ha, by cases a <;> simp_all [opRegNames]⟩
    · exact Or.inr ⟨a, ha, by cases a <;> simp_all [dstReads]⟩
  | _ => simp [Haxc.regReads] at hr

/-- **Leaf K, the fold.** A name read before it is written in a block of the code is a name
    of `exposedNames`. -/
theorem mem_exposedNames_of_expoP {L : List LinstrRM} {y : String} (h : ExpoP L y) :
    y ∈ exposedNames L := by
  obtain ⟨s, p, i, hsp, hp, hr, hw, hs⟩ := h
  have hpl : p < L.length := (List.getElem?_eq_some_iff.mp hp).1
  have hL : L = (L.take s ++ (L.drop s).take (p - s)) ++ i :: L.drop (p + 1) := by
    have hi : L[p] = i := (List.getElem?_eq_some_iff.mp hp).2
    rw [← List.take_add, Nat.add_sub_cancel' hsp, ← hi, ← List.drop_eq_getElem_cons hpl,
      List.take_append_drop]
  have h0 : y ∉ ((L.take s).foldl expStep ({}, {})).2 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp
    rcases hs with hs | ⟨j, hj, hnl⟩
    · omega
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    have hs1 : L.take (t + 1) = L.take t ++ [j] := by
      simp only [Nat.add_sub_cancel] at hj
      simp [List.take_add_one, hj]
    rw [hs1, List.foldl_append, List.foldl_cons, List.foldl_nil, expStep_snd_of_not_lopn hnl]
    simp
  have h1 : y ∉ (((L.drop s).take (p - s)).foldl expStep
      ((L.take s).foldl expStep ({}, {}))).2 := by
    refine not_mem_foldl_expStep_snd _ _ ?_ h0
    intro j hj
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hj
    have hq' : q < p - s ∧ L[s + q]? = some j := by
      simp only [List.getElem?_take, List.getElem?_drop] at hq
      split_ifs at hq with hlt
      exact ⟨hlt, hq⟩
    exact hw (s + q) j (by omega) (by omega) hq'.2
  unfold exposedNames
  rw [hL, List.foldl_append, List.foldl_append, List.foldl_cons]
  exact RegionRemat.mem_foldl_expStep _ _ (mem_expStep_fst hr h1)

/-- The start of the segment `k + 1` of a segment list with a head segment. -/
theorem segStart_cons_succ {β : Type} (a : List β) (segs : List (List β)) (k : Nat) :
    segStart (a :: segs) (k + 1) = a.length + segStart segs k := by
  simp [segStart]

/-- A position of the flattened segments lies in some segment. -/
theorem exists_seg_of_lt {β : Type} : ∀ (segs : List (List β)) (q : Nat),
    q < segs.flatten.length →
    ∃ k sk t, segs[k]? = some sk ∧ t < sk.length ∧ q = segStart segs k + t
  | [], q, h => by simp at h
  | a :: segs, q, h => by
    by_cases hq : q < a.length
    · exact ⟨0, a, q, rfl, hq, by simp [segStart]⟩
    · obtain ⟨k, sk, t, hk, ht, he⟩ := exists_seg_of_lt segs (q - a.length)
        (by simp at h; grind)
      exact ⟨k + 1, sk, t, by simpa using hk, ht, by rw [segStart_cons_succ]; omega⟩

/-- The conditions on one segment under which `ExpoP` passes to the flattened segments: the
    segment is not empty, ends with an instruction that is no `Lopn` as its instruction does,
    writes `y` only where its instruction does, and reads `y` before writing it where its
    instruction reads `y`. -/
def SegOK (y : String) (i : LinstrRM) (s : List LinstrRM) : Prop :=
  s ≠ [] ∧ (¬ IsLopn i → s.getLast? = some i)
    ∧ (∀ j ∈ s, y ∈ Haxc.regWrites j.1 → y ∈ Haxc.regWrites i.1)
    ∧ (y ∈ Haxc.regReads i.1 → ∃ (t : Nat) (j : LinstrRM), s[t]? = some j
      ∧ y ∈ Haxc.regReads j.1
      ∧ ∀ (t' : Nat) (j' : LinstrRM), t' < t → s[t']? = some j' → y ∉ Haxc.regWrites j'.1)

/-- **Leaf K, the transport.** `ExpoP` passes to a segmented rewrite whose segments satisfy
    `SegOK`. -/
theorem expoP_flatten {R : LinstrRM → List LinstrRM → Prop} {L : List LinstrRM}
    {segs : List (List LinstrRM)} (h : List.Forall₂ R L segs) {y : String}
    (hR : ∀ i s, i ∈ L → R i s → SegOK y i s) (hE : ExpoP L y) : ExpoP segs.flatten y := by
  obtain ⟨s, p, i, hsp, hp, hr, hw, hs⟩ := hE
  have hlen : segs.length = L.length := h.length_eq.symm
  have hseg : ∀ (k : Nat) (ik : LinstrRM), L[k]? = some ik →
      ∃ sk, segs[k]? = some sk ∧ SegOK y ik sk := by
    intro k ik hk
    obtain ⟨sk, hsk, hR'⟩ := forall₂_getElem?_left h hk
    exact ⟨sk, hsk, hR ik sk (List.mem_of_getElem? hk) hR'⟩
  have hseg' : ∀ (k : Nat) (sk : List LinstrRM), segs[k]? = some sk →
      ∃ ik, L[k]? = some ik ∧ SegOK y ik sk := by
    intro k sk hk
    have hkl : k < L.length := hlen ▸ (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨sk', hsk', hok⟩ := hseg k _ (List.getElem?_eq_getElem hkl)
    rw [hk] at hsk'
    cases hsk'
    exact ⟨_, List.getElem?_eq_getElem hkl, hok⟩
  obtain ⟨sp, hsp', hokp⟩ := hseg p i hp
  obtain ⟨t, j, hjt, hjr, hjw⟩ := hokp.2.2.2 hr
  have htl : t < sp.length := (List.getElem?_eq_some_iff.mp hjt).1
  refine ⟨segStart segs s, segStart segs p + t, j, ?_, ?_, hjr, ?_, ?_⟩
  · have := segStart_mono segs hsp
    omega
  · rw [getElem?_flatten_segStart hsp' htl, hjt]
  · intro q' j' hq1 hq2 hq'
    obtain ⟨k, sk, t', hk, ht', rfl⟩ :=
      exists_seg_of_lt segs q' (List.getElem?_eq_some_iff.mp hq').1
    rw [getElem?_flatten_segStart hk ht'] at hq'
    obtain ⟨ik, hik, hok⟩ := hseg' k sk hk
    have hks : s ≤ k := by
      by_contra hc
      have h1 := segStart_succ hk
      have h2 := segStart_mono segs (show k + 1 ≤ s by omega)
      omega
    have hkp : k ≤ p := by
      by_contra hc
      have h1 := segStart_succ hsp'
      have h2 := segStart_mono segs (show p + 1 ≤ k by omega)
      omega
    rcases Nat.lt_or_eq_of_le hkp with hkp | hkp
    · intro hy
      exact hw k ik hks hkp hik (hok.2.2.1 j' (List.mem_of_getElem? hq') hy)
    · subst hkp
      obtain rfl : sk = sp := Option.some.inj (hk.symm.trans hsp')
      exact hjw t' j' (by omega) hq'
  · by_cases hs0 : s = 0
    · left
      simp [hs0, segStart]
    right
    rcases hs with hs | ⟨j0, hj0, hnl⟩
    · exact absurd hs hs0
    obtain ⟨sk, hsk, hok⟩ := hseg (s - 1) j0 hj0
    have hlast := hok.2.1 hnl
    have hskl : 0 < sk.length := List.length_pos_iff.mpr hok.1
    have h1 := segStart_succ hsk
    rw [show s - 1 + 1 = s by omega] at h1
    refine ⟨j0, ?_, hnl⟩
    rw [show segStart segs s - 1 = segStart segs (s - 1) + (sk.length - 1) by omega,
      getElem?_flatten_segStart hsk (by omega), ← List.getLast?_eq_getElem?, hlast]

/-- `ExpoP` passes to a code of the same length whose instruction at each position writes `y`
    only where the instruction of the code does, reads `y` where it does, and is no `Lopn`
    only where it is not. -/
theorem expoP_of_pointwise {L L' : List LinstrRM} {y : String} (hlen : L'.length = L.length)
    (hpt : ∀ (k : Nat) (i' : LinstrRM), L'[k]? = some i' → ∃ i, L[k]? = some i ∧
      (y ∈ Haxc.regWrites i'.1 → y ∈ Haxc.regWrites i.1) ∧
      (y ∈ Haxc.regReads i.1 → y ∈ Haxc.regReads i'.1) ∧ (¬ IsLopn i → ¬ IsLopn i'))
    (h : ExpoP L y) : ExpoP L' y := by
  obtain ⟨s, p, i, hsp, hp, hr, hw, hs⟩ := h
  have hpl : p < L'.length := hlen ▸ (List.getElem?_eq_some_iff.mp hp).1
  obtain ⟨i0, hi0, -, hrd, -⟩ := hpt p _ (List.getElem?_eq_getElem hpl)
  rw [hp] at hi0
  cases hi0
  refine ⟨s, p, _, hsp, List.getElem?_eq_getElem hpl, hrd hr, ?_, ?_⟩
  · intro q j' hq1 hq2 hq hy
    obtain ⟨j, hj, hwr, -, -⟩ := hpt q j' hq
    exact hw q j hq1 hq2 hj (hwr hy)
  · rcases hs with hs | ⟨j, hj, hnl⟩
    · exact Or.inl hs
    have hsl : s - 1 < L'.length := hlen ▸ (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨j0, hj0, -, -, hl⟩ := hpt (s - 1) _ (List.getElem?_eq_getElem hsl)
    rw [hj] at hj0
    cases hj0
    exact Or.inr ⟨_, List.getElem?_eq_getElem hsl, hl hnl⟩

/-- A segment of instructions none of which writes `y`, followed by the instruction `i`,
    satisfies `SegOK`. -/
theorem segOK_of_pre {y : String} {i : LinstrRM} {pre : List LinstrRM}
    (hpre : ∀ j ∈ pre, y ∉ Haxc.regWrites j.1) : SegOK y i (pre ++ [i]) := by
  refine ⟨by simp, fun _ => by simp, ?_, fun hr => ⟨pre.length, i, by simp, hr, ?_⟩⟩
  · intro j hj hy
    rcases List.mem_append.mp hj with hj | hj
    · exact absurd hy (hpre j hj)
    · rw [List.mem_singleton.mp hj] at hy
      exact hy
  · intro t' j' ht' hj'
    rw [List.getElem?_append_left ht'] at hj'
    exact hpre j' (List.mem_of_getElem? hj')

/-- The code with instructions inserted before its instructions is the flattening of segments,
    each the inserted instructions followed by the instruction. -/
theorem exists_segs_insBefore (ins : Nat → LinstrRM → List LinstrRM) :
    ∀ (C : List LinstrRM) (n : Nat), ∃ segs : List (List LinstrRM),
      insBefore ins C n = segs.flatten ∧
        List.Forall₂ (fun i s => ∃ k, s = ins k i ++ [i]) C segs := by
  intro C
  induction C with
  | nil => exact fun _ => ⟨[], rfl, .nil⟩
  | cons i C ih =>
    intro n
    obtain ⟨segs, he, hf⟩ := ih (n + 1)
    exact ⟨(ins n i ++ [i]) :: segs, by simp [insBefore, he], .cons ⟨n, rfl⟩ hf⟩

/-- The index of the body register name `r<m>` is `m`. -/
theorem regIdx?_bodyName (m : Nat) : regIdx? (bodyName m) = some m := by
  have := charsToNat?_toString_toList m
  simp_all [regIdx?, bodyName, strDropToNat?]

/-- `ExpoP` passes to the code with its self-moves pinned. -/
theorem expoP_pinSelfMoves {C : List LinstrRM} {y : String} (hy : y ≠ "%livepin")
    (h : ExpoP C y) : ExpoP (pinSelfMoves C) y := by
  refine expoP_of_pointwise (length_pinSelfMoves C) (fun k i' hk => ?_) h
  obtain ⟨i, hi, hc⟩ := getElem?_pinSelfMoves C k i' hk
  refine ⟨i, hi, ?_⟩
  rcases hc with rfl | ⟨t, a, z, sc, w, n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨id, id, id⟩
  · refine ⟨?_, ?_, fun h => absurd ⟨_, _, _, rfl⟩ h⟩
    · simp [selfPinLoad, Haxc.regWrites]
    · simp only [selfPinLoad, Haxc.regReads]
      grind
  · refine ⟨?_, ?_, fun h => absurd ⟨_, _, _, rfl⟩ h⟩
    · simp only [selfPinStore, Haxc.regWrites]
      grind
    · simp only [selfPinStore, Haxc.regReads]
      grind

/-- `ExpoP` passes to the code with its back-edge pins. -/
theorem expoP_backEdgePins {C : List LinstrRM} {y : String} (hy : y ≠ "%livepin")
    (h : ExpoP C y) : ExpoP (backEdgePins C) y := by
  have hins : ∀ k i, ∀ j ∈ bePre (liveRegTab C []) C k i, y ∉ Haxc.regWrites j.1 := by
    intro k i j hj
    simp only [bePre, backEdgePin] at hj
    split at hj <;> (try split at hj) <;> (try split at hj) <;>
      simp_all [Haxc.regWrites]
  obtain ⟨segs, he, hf⟩ := exists_segs_insBefore (bePre (liveRegTab C []) C) C 0
  rw [backEdgePins_eq_insBefore, he]
  refine expoP_flatten hf (fun i s _ hR => ?_) h
  obtain ⟨k, rfl⟩ := hR
  exact segOK_of_pre (hins k i)

/-- `ExpoP` passes to `carrySplit`. -/
theorem expoP_carrySplit {C : List LinstrRM} {y : String} (h : ExpoP C y) :
    ExpoP (carrySplit C) y := by
  have hfresh : ∀ m, freshBase C ≤ m → y ≠ bodyName m := by
    obtain ⟨s, p, i, -, hp, hr, -, -⟩ := h
    rintro m hm rfl
    obtain ⟨w, t⟩ := i
    cases w with
    | Lopn ds o ss =>
      have hn : bodyName m ∈ (ds ++ ss).flatMap opRegNames := by
        simp only [Haxc.regReads, List.mem_append, List.mem_flatMap] at hr
        simp only [List.flatMap_append, List.mem_append, List.mem_flatMap]
        rcases hr with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
        · exact Or.inr ⟨a, ha, by cases a <;> simp_all [opRegNames]⟩
        · exact Or.inl ⟨a, ha, by cases a <;> simp_all [opRegNames]⟩
      have := RegionRemat.lt_freshBase (List.mem_of_getElem? hp) rfl hn (regIdx?_bodyName m)
      omega
    | _ => simp [Haxc.regReads] at hr
  unfold carrySplit carrySplitSegs
  refine expoP_flatten (forall₂_carrySplitGoB _ 0 0 C) (fun i s _ hR => ?_) h
  rcases hR with rfl | ⟨x, ss, m, hm, he, rfl⟩
  · exact segOK_of_pre (pre := []) (by simp)
  refine ⟨by simp, fun hnl => absurd ⟨_, _, _, he⟩ hnl, ?_, fun hr => ?_⟩
  · intro j hj hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · simp only [Haxc.regWrites, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_singleton] at hy
      exact absurd hy (hfresh m hm)
    · simp only [carryMov, Haxc.regWrites, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.mem_singleton] at hy
      rw [he, hy]
      simp [Haxc.regWrites]
  · refine ⟨0, _, rfl, ?_, fun t' _ ht' => by omega⟩
    rw [he] at hr
    simpa [Haxc.regReads] using hr

/-- A name of the first component of the fold of `regExposed` from `acc` is a name of `acc.1`,
    or is read at a position, is outside `acc.2`, and is written at no position before. -/
theorem exposed_of_mem_foldlK : ∀ (is : List LinstrR) (acc : List String × List String)
    {x : String},
    x ∈ (is.foldl (fun (acc : List String × List String) i =>
      (acc.1 ++ ((Haxc.regReads i).filter fun x => !acc.2.contains x && !acc.1.contains x
        ).eraseDups, acc.2 ++ Haxc.regWrites i)) acc).1 →
    x ∈ acc.1 ∨ ∃ (j : Nat) (i : LinstrR), is[j]? = some i ∧ x ∈ Haxc.regReads i ∧ x ∉ acc.2 ∧
      ∀ (m : Nat) (i' : LinstrR), m < j → is[m]? = some i' → x ∉ Haxc.regWrites i'
  | [], acc, x, h => .inl h
  | i :: is, acc, x, h => by
      rw [List.foldl_cons] at h
      rcases exposed_of_mem_foldlK is _ h with h1 | ⟨j, i', hj, hr, hw, hm⟩
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact .inl h1
        · right
          obtain ⟨hr, hf⟩ := List.mem_filter.mp (List.mem_eraseDups.mp h1)
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hf
          refine ⟨0, i, rfl, hr, ?_, fun m _ hm => absurd hm (Nat.not_lt_zero _)⟩
          intro hx
          have hc := List.contains_iff_mem.mpr hx
          rw [hf.1] at hc
          cases hc
      · right
        simp only [List.mem_append, not_or] at hw
        refine ⟨j + 1, i', by simpa using hj, hr, hw.1, fun m i'' hmj hi'' => ?_⟩
        cases m with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi''
            subst hi''
            exact hw.2
        | succ m => exact hm m i'' (by omega) (by simpa using hi'')

/-- A name of `regExposed` of the instructions of `L` is read at a position of `L` and written
    at no position before it. -/
theorem exposed_of_mem_regExposedK {L : List LinstrRM} {x : String}
    (h : x ∈ regExposed (L.map Prod.fst)) :
    ∃ (t : Nat) (i : LinstrRM), L[t]? = some i ∧ x ∈ Haxc.regReads i.1 ∧
      ∀ (m : Nat) (j : LinstrRM), m < t → L[m]? = some j → x ∉ Haxc.regWrites j.1 := by
  unfold regExposed at h
  rcases exposed_of_mem_foldlK _ ([], []) h with h1 | ⟨t, i, ht, hr, -, hm⟩
  · simp at h1
  · grind

/-- The start of a block of the graph of a body is a leader of the body. -/
theorem isLeader_blk_start {wl : List LinstrR} {G : CFG} (hG : cfgOf wl = some G) {k : Nat}
    (hk : k < G.blocks.size) : isLeader wl.toArray (G.blk k).start = true := by
  have hb : X86Backend.AllocCheck.LcmdCFG.build wl.toArray = some G := by
    unfold cfgOf at hG
    grind
  obtain ⟨hsz, hblk⟩ := build_blk hb
  obtain ⟨e1, -⟩ := blockAt_some (hblk k hk)
  rw [e1]
  exact (leaderStarts_get _ (by omega)).2

/-- A name read at `st + t` and written at no position from the leader `st` of the code to
    before `st + t` satisfies `ExpoP`. -/
theorem expoP_of_leader {S : List LinstrRM} {y : String} {st t : Nat} {i : LinstrRM}
    (hL : isLeader (S.map Prod.fst).toArray st = true) (hi : S[st + t]? = some i)
    (hr : y ∈ Haxc.regReads i.1)
    (hw : ∀ m j, m < t → S[st + m]? = some j → y ∉ Haxc.regWrites j.1) : ExpoP S y := by
  by_cases hlab : ((S.map Prod.fst)[st]?.any isLabelR) = true
  · obtain ⟨l0, hl0, hlb⟩ : ∃ l0, S[st]? = some l0 ∧ isLabelR l0.1 = true := by
      grind
    have ht : t ≠ 0 := by
      rintro rfl
      simp only [Nat.add_zero, hl0, Option.some.injEq] at hi
      subst hi
      obtain ⟨w, m⟩ := l0
      cases w <;> simp_all [isLabelR, Haxc.regReads]
    have hnl : ¬ IsLopn l0 := by
      grind [IsLopn, isLabelR]
    have hw' : ∀ q j, st + 1 ≤ q → q < st + t → S[q]? = some j → y ∉ Haxc.regWrites j.1 := by
      intro q j h1 h2 hj
      exact hw (q - st) j (by omega) (by rwa [Nat.add_sub_cancel' (by omega)])
    exact ⟨st + 1, st + t, i, by omega, hi, hr, hw', Or.inr ⟨l0, by simpa using hl0, hnl⟩⟩
  · have hw' : ∀ q j, st ≤ q → q < st + t → S[q]? = some j → y ∉ Haxc.regWrites j.1 := by
      intro q j h1 h2 hj
      exact hw (q - st) j (by omega) (by rwa [Nat.add_sub_cancel' h1])
    have hs : st = 0 ∨ ∃ j, S[st - 1]? = some j ∧ ¬ IsLopn j := by
      rw [isLeader_toArray] at hL
      rcases st with _ | p <;> grind [IsLopn, isTermR]
    exact ⟨st, st + t, i, by omega, hi, hr, hw', hs⟩

/-- **Leaf K, the reference.** A name of `crossNames` of a code without call shadows is read
    before it is written in a block. -/
theorem expoP_of_mem_crossNames {S : List LinstrRM} {y : String} (hy : y ∈ crossNames S)
    (hcall : ∀ i ∈ S, LprogIsa.shadowCall? i.1 = none) : ExpoP S y := by
  unfold crossNames at hy
  split at hy
  next G hG =>
    simp only [List.mem_eraseDups, List.mem_flatMap, List.mem_range] at hy
    obtain ⟨k, hk, P, hP, hyP⟩ := hy
    have hpieces : callPieces ((S.drop (G.blk k).start).take
        ((G.blk k).stop - (G.blk k).start)) =
        [(S.drop (G.blk k).start).take ((G.blk k).stop - (G.blk k).start)] :=
      callPieces_of_noCall fun i hi => hcall i (List.mem_of_mem_drop (List.mem_of_mem_take hi))
    rw [hpieces, List.mem_singleton] at hP
    subst hP
    obtain ⟨t, i, hti, hr, hw⟩ := exposed_of_mem_regExposedK hyP
    have hSi : S[(G.blk k).start + t]? = some i := by
      grind
    have hSw : ∀ m j, m < t → S[(G.blk k).start + m]? = some j →
        y ∉ Haxc.regWrites j.1 := by
      intro m j hm hj
      exact hw m j hm (by grind)
    exact expoP_of_leader (isLeader_blk_start hG hk) hSi hr hSw
  next => simp at hy

/-- A name the renamed instruction reads is the image of a name the instruction reads. -/
theorem mem_regReads_renRM {τ : String → String} {i : LinstrRM} {y : String}
    (h : y ∈ Haxc.regReads (JasminLsemExportTransfer.renRM τ i).1) :
    ∃ y0 ∈ Haxc.regReads i.1, τ y0 = y := by
  obtain ⟨w, t⟩ := i
  cases w with
  | Lopn ds o ss =>
    simp only [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
      Haxc.regReads, List.flatMap_map, List.mem_append, List.mem_flatMap] at h ⊢
    grind only [RegionExportDefInitSort.renOperand_fix, JasminLsemExportRewrites.renOperand_eq_reg,
      = List.mem_cons, ← List.not_mem_nil, JasminLsemExportRewrites.renOperand_reg,
      JasminLsemExportRewrites.renOperand_eq_arrIdx, JasminLsemExportRewrites.renOperand_arrIdx]
  | _ => simp [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
      Haxc.regReads] at h

/-- The image of a name the instruction writes is written by the renamed instruction. -/
theorem mem_regWrites_renRM {τ : String → String} {i : LinstrRM} {y : String}
    (h : y ∈ Haxc.regWrites i.1) :
    τ y ∈ Haxc.regWrites (JasminLsemExportTransfer.renRM τ i).1 := by
  obtain ⟨w, t⟩ := i
  cases w with
  | Lopn ds o ss =>
    simp only [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
      Haxc.regWrites, List.flatMap_map, List.mem_flatMap] at h ⊢
    grind +lax only [JasminLsemExportRewrites.renOperand_reg, = List.mem_cons,
      ← List.not_mem_nil]
  | _ => simp [Haxc.regWrites] at h

/-- The renaming of an `Lopn` is an `Lopn`. -/
theorem isLopn_renRM {τ : String → String} {i : LinstrRM} (h : IsLopn i) :
    IsLopn (JasminLsemExportTransfer.renRM τ i) := by
  obtain ⟨d, o, s, he⟩ := h
  refine ⟨d.map (JasminLsemExportTransfer.renOperand τ), o,
    s.map (JasminLsemExportTransfer.renOperand τ), ?_⟩
  simp only [JasminLsemExportTransfer.renRM, he, JasminLsemExportTransfer.renLinstrR]

/-- A name read before it is written in a block of the renamed code, read by no instruction
    of `pre`, is read after the code or read before it is written in a block of `C`. -/
theorem expoP_of_append {pre C mv : List LinstrRM} {keep : List String}
    {τ : String → String} {y : String}
    (h : ExpoP (pre ++ (C ++ mv).map (JasminLsemExportTransfer.renRM τ)) y)
    (hfix : ∀ y0, τ y0 = y → y0 = y)
    (hpre : ∀ i ∈ pre, y ∉ Haxc.regReads i.1)
    (hmv : ∀ i ∈ mv, ∀ n ∈ Haxc.regReads i.1, n ∈ keep) :
    y ∈ keep ∨ ExpoP C y := by
  obtain ⟨s, p, i, hsp, hp, hr, hw, hs⟩ := h
  have hpp : pre.length ≤ p := by
    by_contra hc
    rw [List.getElem?_append_left (by omega)] at hp
    exact hpre i (List.mem_of_getElem? hp) hr
  rw [List.getElem?_append_right hpp, List.getElem?_map] at hp
  obtain ⟨i0, hi0, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨y0, hy0, hτ⟩ := mem_regReads_renRM hr
  obtain rfl := hfix y0 hτ
  by_cases hq : p - pre.length < C.length
  · right
    rw [List.getElem?_append_left hq] at hi0
    refine ⟨s - pre.length, p - pre.length, i0, by omega, hi0, hy0, ?_, ?_⟩
    · intro q j hq1 hq2 hj hyj
      have hL : (pre ++ (C ++ mv).map (JasminLsemExportTransfer.renRM τ))[q + pre.length]?
          = some (JasminLsemExportTransfer.renRM τ j) := by
        rw [List.getElem?_append_right (by omega), List.getElem?_map, Nat.add_sub_cancel,
          List.getElem?_append_left (by omega), hj]
        rfl
      exact hw (q + pre.length) _ (by omega) (by omega) hL (hτ ▸ mem_regWrites_renRM hyj)
    · by_cases hs0 : s ≤ pre.length
      · left
        omega
      right
      rcases hs with hs | ⟨j, hj, hnl⟩
      · omega
      rw [List.getElem?_append_right (by omega), List.getElem?_map] at hj
      obtain ⟨j0, hj0, rfl⟩ := Option.map_eq_some_iff.mp hj
      rw [List.getElem?_append_left (by omega)] at hj0
      exact ⟨j0, by rwa [show s - pre.length - 1 = s - 1 - pre.length by omega],
        fun hl => hnl (isLopn_renRM hl)⟩
  · left
    rw [List.getElem?_append_right (by omega)] at hi0
    exact hmv i0 (List.mem_of_getElem? hi0) y0 hy0

/-- **A name of `crossNames` of the reference that the pairs fix is a kept name**: it is no body
    register, is a name of `K`, or is exposed in the code. The names `keep` read after the code
    are names of `K`. -/
theorem keptB_of_mem_crossNames {pre C mv : List LinstrRM} {keep : List String}
    {τ : String → String} {y : String}
    (hy : y ∈ crossNames (pre ++ (C ++ mv).map (JasminLsemExportTransfer.renRM τ)))
    (hfix : ∀ y0, τ y0 = y → y0 = y)
    (hpre : ∀ i ∈ pre, ∀ n ∈ Haxc.regReads i.1, regIdx? n = none)
    (hmv : ∀ i ∈ mv, ∀ n ∈ Haxc.regReads i.1, n ∈ keep)
    (hcall : ∀ i ∈ pre ++ (C ++ mv).map (JasminLsemExportTransfer.renRM τ),
      LprogIsa.shadowCall? i.1 = none)
    {K : List String} (hK : ∀ n ∈ keep, n ∈ K) :
    FlagChainPins.keptB K (backEdgePins (pinSelfMoves C)) y = true := by
  by_cases hidx : regIdx? y = none
  · simp [FlagChainPins.keptB, hidx]
  have hlp : y ≠ "%livepin" := by
    rintro rfl
    simp [regIdx?] at hidx
  rcases expoP_of_append (expoP_of_mem_crossNames hy hcall) hfix
    (fun i hi hy => hidx (hpre i hi y hy)) hmv with hk | hE
  · simp [FlagChainPins.keptB, hK y hk]
  · have h3 := mem_exposedNames_of_expoP
      (expoP_backEdgePins hlp (expoP_pinSelfMoves hlp hE))
    simp [FlagChainPins.keptB, h3]

/-- An argument name is no body register name. -/
theorem regIdx?_argName (j : Nat) : regIdx? (argName j) = none := by
  simp [regIdx?, argName]

/-- A frame-array name is no body register name. -/
theorem regIdx?_of_faB {q : String} (h : faB q = true) : regIdx? q = none := by
  simp only [faB, faParts?] at h
  split_ifs at h with hp
  · simp only [hasPrefix, List.isPrefixOf_iff_prefix] at hp
    obtain ⟨rest, hr⟩ := hp
    have hq : q = String.ofList ('f' :: 'a' :: '.' :: rest) := by
      rw [← String.ofList_toList (s := q), ← hr]
      rfl
    subst hq
    simp [regIdx?]
  · simp at h

/-- Renaming the operands of an instruction keeps it from being a call shadow. -/
theorem shadowCall?_renRM_none (τ : String → String) {i : LinstrRM}
    (h : LprogIsa.shadowCall? i.1 = none) :
    LprogIsa.shadowCall? (JasminLsemExportTransfer.renRM τ i).1 = none := by
  obtain ⟨i1, m⟩ := i
  cases i1 with
  | Lopn ds o ss =>
    simp only [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR] at h ⊢
    rcases ds with _ | ⟨d, _ | ⟨d', ds'⟩⟩
    · simp [LprogIsa.shadowCall?]
    · cases d <;> simp_all [LprogIsa.shadowCall?, JasminLsemExportTransfer.renOperand]
    · simp [LprogIsa.shadowCall?, List.map]
  | _ => simp_all [JasminLsemExportTransfer.renRM, JasminLsemExportTransfer.renLinstrR,
      LprogIsa.shadowCall?]

end CoverKeep

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapFinal
