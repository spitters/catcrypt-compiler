/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInit

/-!
# Segmented rewrites of a code

A segmented rewrite (`SegSpec`) puts a list of instructions in place of each instruction of a
code, by a map from the positions of the output to the positions of the code. It keeps the loop
structure and, under conditions on the names a segment reads and writes, a certificate of
definite assignment. The passes `allocPrep` of the allocation input are such rewrites.

## Main definitions

* `SegSpec`: a segmented rewrite with its position map.
* `SegR`: a segment relation whose segments are their instruction or consist of operations.
* `WrittenBlk`: a name written in the block of a position before that position.

## Main results

* `SegSpec.comp`, `SegSpec.noGoto`, `SegSpec.nest`: composition and the loop structure.
* `Cert.of_segSpec`: the certificate of the output from the certificate of the code.
* `segSpec_flatten`, `segView_flatten`: the flattening of related segments.
* `allocPrep_chain`, `segSpec_allocPrep`: `allocPrep` keeps definite assignment and the loop
  structure, and is a segmented rewrite with the position map `prepMap`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInitSort

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (findLabelMem IsLopn)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames
  jumpLabel?)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ArrWebs (webSuccs)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.X86Backend.TwoAddrLegalize (x86Data)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogIsa (IsaData shadowCall?
  eq_callShadow_of_shadowCall?)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (opNames)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN (operandName)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportTransfer (renRM renLinstrR
  renOperand)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCoalesceCfg (renArr renLoad renStore
  renZero renStoreImm renCallW renOpA renCallW_of_none)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertFragment (opMemB)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionCoComplete (NoShadow noShadow_movI
  noShadow_labelI noShadow_x86Guards noShadow_seedMoves noShadow_parMoves
  noShadow_advanceOps noShadow_flagWord x86Data_guardsNoShadow noShadow_bindOps
  noShadow_renArr)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInit
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (movesOf)

/-! ### The passes `allocPrep` keep definite assignment and the loop structure -/

section AllocPrepChain

open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat

/-! ## Pass lemmas -/

section PassLemmas

/-- **A segmented rewrite of a code.** The map `e` sends each position of `A'` to the
    position of the instruction of `A` it comes from, and the end to the end. A position holds
    either the instruction of `A` itself, followed by a position of the next image, or an
    operation in place of an operation, followed by a position of the same or the next image.
    The labels of `A'` are at positions whose images are the labels of `A`. -/
structure SegSpec (A A' : List LinstrRM) (e : Nat → Nat) : Prop where
  /-- The instruction at each position. -/
  get : ∀ x y, A'[x]? = some y → ∃ i, A[e x]? = some i ∧
    ((y = i ∧ e (x + 1) = e x + 1) ∨
      (IsLopn y ∧ IsLopn i ∧ (e (x + 1) = e x ∨ e (x + 1) = e x + 1)))
  /-- The first position. -/
  first : e 0 = 0
  /-- The end. -/
  last : e A'.length = A.length
  /-- The labels. -/
  label : ∀ l, findLabelMem l A = (findLabelMem l A').map e

variable {A A' A'' : List LinstrRM} {e e' : Nat → Nat}

/-- The position map of a segmented rewrite is monotone up to the end. -/
theorem SegSpec.mono (hS : SegSpec A A' e) :
    ∀ a b, a ≤ b → b ≤ A'.length → e a ≤ e b := by
  intro a b hab hb
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
      rcases Nat.lt_or_eq_of_le hab with h | rfl
      · have h1 := ih (by omega) (by omega)
        obtain ⟨y, hy⟩ : ∃ y, A'[b]? = some y := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        obtain ⟨i, -, h'⟩ := hS.get b y hy
        rcases h' with ⟨-, h2⟩ | ⟨-, -, h2 | h2⟩ <;> omega
      · exact le_rfl

/-- Segmented rewrites compose. -/
theorem SegSpec.comp (h1 : SegSpec A A' e) (h2 : SegSpec A' A'' e') :
    SegSpec A A'' (fun x => e (e' x)) where
  get x y hx := by
    obtain ⟨j, hj, hg2⟩ := h2.get x y hx
    obtain ⟨i, hi, hg1⟩ := h1.get _ j hj
    refine ⟨i, hi, ?_⟩
    rcases hg2 with ⟨rfl, h2s⟩ | ⟨hy, hjl, h2s⟩ <;>
      rcases hg1 with ⟨rfl, h1s⟩ | ⟨hjl', hil, h1s⟩
    · exact Or.inl ⟨rfl, by rw [h2s, h1s]⟩
    · exact Or.inr ⟨hjl', hil, by rw [h2s]; exact h1s⟩
    · refine Or.inr ⟨hy, hjl, ?_⟩
      rcases h2s with h | h <;> rw [h] <;> simp [h1s]
    · refine Or.inr ⟨hy, hil, ?_⟩
      rcases h2s with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact h1s
  first := by simp only [h2.first, h1.first]
  last := by simp only [h2.last, h1.last]
  label l := by rw [h1.label, h2.label, Option.map_map]; rfl

/-- **A segmented rewrite keeps the absence of unconditional jumps.** -/
theorem SegSpec.noGoto (hS : SegSpec A A' e) (hG : NoGoto A) : NoGoto A' := by
  intro y hy
  obtain ⟨x, hx⟩ := List.mem_iff_getElem?.mp hy
  obtain ⟨i, hi, h'⟩ := hS.get x y hx
  rcases h' with ⟨rfl, -⟩ | ⟨h1, -⟩
  · exact hG y (List.mem_of_getElem? hi)
  · exact isGoto_of_isLopn h1

/-- **A segmented rewrite keeps the nesting of the jumps.** -/
theorem SegSpec.nest (hS : SegSpec A A' e) (hN : Nest A) : Nest A' := by
  have horig : ∀ x y, A'[x]? = some y → IsCtl y →
      A[e x]? = some y ∧ e (x + 1) = e x + 1 := by
    intro x y hx hc
    obtain ⟨i, hi, h'⟩ := hS.get x y hx
    rcases h' with ⟨rfl, h2⟩ | ⟨hy, -⟩
    · exact ⟨hi, h2⟩
    · exact absurd hc (by simp [IsCtl, labelOf?_of_isLopn hy, jumpLabel?_of_isLopn hy])
  refine hN.of_embed e (fun a b hab hb => hS.mono a b hab.le hb.le)
    (fun x ix hx hc => ⟨ix, (horig x ix hx hc).1, rfl, rfl⟩)
    (fun a b ia ib ha hb hca hcb hab => ?_)
  have hla := (List.getElem?_eq_some_iff.mp ha).1
  have hlb := (List.getElem?_eq_some_iff.mp hb).1
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h1 := (horig a ia ha hca).2
    have := hS.mono (a + 1) b (by omega) (by omega); omega
  · have h1 := (horig b ib hb hcb).2
    have := hS.mono (b + 1) a (by omega) (by omega); omega

/-- The name `r` is written at a position before `x` of `A'` from which every position up to
    `x` holds an operation: it is written earlier in the block of `x`. -/
def WrittenBlk (A' : List LinstrRM) (x : Nat) (r : String) : Prop :=
  ∃ x' < x, (∃ y, A'[x']? = some y ∧ r ∈ defNames y.1) ∧
    ∀ z, x' ≤ z → z < x → ∃ y, A'[z]? = some y ∧ IsLopn y

/-- **The certificate of a segmented rewrite.** Let every name an instruction of `A'` reads be
    a name the instruction of `A` at its image reads and that is not in `Ren`, or a name
    written earlier in its block; and let the last instruction of each segment leave written
    every name the instruction of `A` writes, unless that instruction reads it or the name is
    in `Ren`. A certificate `D` of `A` gives the certificate of `A'` that holds at each
    position the names of `D` at its image outside `E` and `Ren`, and the names written
    earlier in its block. -/
theorem Cert.of_segSpec {E : String → Prop} {D : Nat → String → Prop} (hC : Cert E A D)
    (hS : SegSpec A A' e) (Ren : String → Prop)
    (hu : ∀ x y i, A'[x]? = some y → A[e x]? = some i → ∀ r ∈ useNames y.1,
      (r ∈ useNames i.1 ∧ ¬ Ren r) ∨ WrittenBlk A' x r)
    (hd : ∀ x y i, A'[x]? = some y → A[e x]? = some i → IsLopn y → e (x + 1) = e x + 1 →
      ∀ r ∈ defNames i.1, r ∈ defNames y.1 ∨ WrittenBlk A' x r ∨ r ∈ useNames i.1 ∨ Ren r) :
    Cert E A' (fun x r => (D (e x) r ∧ ¬ E r ∧ ¬ Ren r) ∨ WrittenBlk A' x r) := by
  refine ⟨fun r hr => ?_, fun x y hx r hr => ?_, fun x y hx s hs r hr => ?_⟩
  · rcases hr with ⟨h, -⟩ | ⟨x', hx', -⟩
    · rw [hS.first] at h; exact hC.entry r h
    · omega
  · obtain ⟨i, hi, -⟩ := hS.get x y hx
    rcases hu x y i hx hi r hr with ⟨h1, h2⟩ | h
    · rcases hC.use _ i hi r h1 with h | h
      · by_cases hE : E r
        · exact Or.inr hE
        · exact Or.inl (Or.inl ⟨h, hE, h2⟩)
      · exact Or.inr h
    · exact Or.inl (Or.inr h)
  · obtain ⟨i, hi, hg⟩ := hS.get x y hx
    by_cases hy : IsLopn y
    · rw [webSuccs_of_isLopn hy, List.mem_singleton] at hs
      subst hs
      have hi' : IsLopn i := by rcases hg with ⟨rfl, -⟩ | ⟨-, h, -⟩ <;> assumption
      have hstep : e (x + 1) = e x ∨ e (x + 1) = e x + 1 := by
        rcases hg with ⟨-, h⟩ | ⟨-, -, h⟩
        · exact Or.inr h
        · exact h
      rcases hr with ⟨hD, hE, hR⟩ | ⟨x', hx', ⟨y', hy', hr'⟩, hz⟩
      · rcases hstep with h | h
        · rw [h] at hD; exact Or.inl (Or.inl ⟨hD, hE, hR⟩)
        · rw [h] at hD
          rcases hC.step _ i hi _ (by rw [webSuccs_of_isLopn hi']; simp) r hD with h1 | h1
          · exact Or.inl (Or.inl ⟨h1, hE, hR⟩)
          · rcases hd x y i hx hi hy h r h1 with h2 | h2 | h2 | h2
            · exact Or.inr h2
            · exact Or.inl (Or.inr h2)
            · rcases hC.use _ i hi r h2 with h3 | h3
              · exact Or.inl (Or.inl ⟨h3, hE, hR⟩)
              · exact absurd h3 hE
            · exact absurd h2 hR
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hx' with h | rfl
        · exact Or.inl (Or.inr ⟨x', h, ⟨y', hy', hr'⟩, fun z h1 h2 => hz z h1 (by omega)⟩)
        · rw [hx] at hy'; cases hy'; exact Or.inr hr'
    · obtain ⟨rfl, hnext⟩ : y = i ∧ e (x + 1) = e x + 1 := by
        rcases hg with h | ⟨h, -⟩
        · exact h
        · exact absurd h hy
      have hjump : ∀ (l : LLabel) (pc : Nat), findLabelMem l A' = some pc →
          findLabelMem l A = some (e pc) ∧ e (pc + 1) = e pc + 1 ∧
            ¬ ∃ y', A'[pc]? = some y' ∧ IsLopn y' := by
        intro l pc hpc
        obtain ⟨iq, hq, hl⟩ := findLabelMem_label hpc
        refine ⟨by rw [hS.label l, hpc]; rfl, ?_, ?_⟩
        · obtain ⟨i', -, h''⟩ := hS.get pc iq hq
          rcases h'' with ⟨-, h3⟩ | ⟨h1, -⟩
          · exact h3
          · rw [labelOf?_of_isLopn h1] at hl; cases hl
        · rintro ⟨y', hy', h1⟩
          rw [hq] at hy'; cases hy'
          rw [labelOf?_of_isLopn h1] at hl; cases hl
      have hnl : ¬ ∃ y', A'[x]? = some y' ∧ IsLopn y' := by
        rintro ⟨y', hy', h1⟩; rw [hx] at hy'; cases hy'; exact hy h1
      have hs' : ∃ t, s = t + 1 ∧ e (t + 1) = e t + 1 ∧ e t + 1 ∈ webSuccs A (e x) y ∧
          ¬ ∃ y', A'[t]? = some y' ∧ IsLopn y' := by
        rcases y with ⟨w, tg⟩
        cases w with
        | Lgoto t' =>
            obtain ⟨f, l⟩ := t'
            simp only [webSuccs, List.mem_map, Option.mem_toList] at hs ⊢
            obtain ⟨pc, hpc, rfl⟩ := hs
            obtain ⟨h1, h2, h3⟩ := hjump l pc hpc
            exact ⟨pc, rfl, h2, ⟨e pc, h1, rfl⟩, h3⟩
        | Lcond cd l =>
            simp only [webSuccs, List.mem_cons, List.mem_map, Option.mem_toList] at hs ⊢
            rcases hs with rfl | ⟨pc, hpc, rfl⟩
            · exact ⟨x, rfl, hnext, Or.inl rfl, hnl⟩
            · obtain ⟨h1, h2, h3⟩ := hjump l pc hpc
              exact ⟨pc, rfl, h2, Or.inr ⟨e pc, h1, rfl⟩, h3⟩
        | _ =>
            simp only [webSuccs, List.mem_singleton] at hs ⊢
            exact ⟨x, hs, hnext, rfl, hnl⟩
      obtain ⟨t, rfl, ht, hs'', hnl'⟩ := hs'
      rcases hr with ⟨hD, hE, hR⟩ | ⟨x', hx', -, hz⟩
      · rw [ht] at hD
        rcases hC.step _ _ hi _ hs'' r hD with h | h
        · exact Or.inl (Or.inl ⟨h, hE, hR⟩)
        · rw [defNames_nonLopn (fun ds o ss he => hy ⟨ds, o, ss, he⟩)] at h
          cases h
      · exact absurd (hz t (by omega) (by omega)) hnl'

/-- A name written by the operation at the position before `x` is written earlier in the
    block of `x`. -/
theorem writtenBlk_prev {x : Nat} {y : LinstrRM} {r : String} (hx : 0 < x)
    (hy : A'[x - 1]? = some y) (hl : IsLopn y) (hr : r ∈ defNames y.1) :
    WrittenBlk A' x r :=
  ⟨x - 1, by omega, ⟨y, hy, hr⟩, fun z h1 h2 => ⟨y, by rwa [show z = x - 1 by omega], hl⟩⟩

/-- The segment relation of a segmented pass: a segment is its instruction, or a non-empty
    list of operations in place of an operation. -/
def SegR (R : LinstrRM → List LinstrRM → Prop) : Prop :=
  ∀ i s, R i s → s = [i] ∨ (s ≠ [] ∧ IsLopn i ∧ ∀ y ∈ s, IsLopn y)

/-- **A pass with one segment per instruction is a segmented rewrite** at the position map
    `segPos`, with the end at the length of the code. -/
theorem segSpec_flatten {R : LinstrRM → List LinstrRM → Prop} (hR : SegR R) :
    ∀ {A : List LinstrRM} {segs : List (List LinstrRM)}, List.Forall₂ R A segs →
      SegSpec A segs.flatten (fun x => (segPos segs).getD x A.length) := by
  intro A segs h
  induction h with
  | nil =>
    refine ⟨fun x y hx => by simp at hx, by simp [segPos, segTagFrom], by simp,
      fun l => by simp [findLabelMem, JasminLsemLabeled.findLabel]⟩
  | @cons i s A0 segs0 hr h ih =>
    have hs0 : 0 < s.length := by
      rcases hR i s hr with rfl | ⟨hne, -⟩
      · simp
      · exact List.length_pos_iff.mpr hne
    have E1 : ∀ x, x < s.length → (segPos (s :: segs0)).getD x (A0.length + 1) = 0 :=
      fun x hx => segPos_cons_getD_lt hx
    have E2 := segPos_cons_getD_add s segs0 A0.length
    simp only [List.length_cons, List.flatten_cons]
    refine ⟨fun x y hx => ?_, E1 0 hs0, ?_, fun l => ?_⟩
    · by_cases hxs : x < s.length
      · rw [List.getElem?_append_left hxs] at hx
        rw [E1 x hxs]
        refine ⟨i, rfl, ?_⟩
        rcases hR i s hr with rfl | ⟨-, hil, hall⟩
        · simp only [List.length_singleton, Nat.lt_one_iff] at hxs
          subst hxs
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
          subst hx
          refine Or.inl ⟨rfl, ?_⟩
          have := E2 0
          simp only [List.length_singleton] at this
          rw [Nat.zero_add, this, ih.first]
        · refine Or.inr ⟨hall y (List.mem_of_getElem? hx), hil, ?_⟩
          by_cases hx1 : x + 1 < s.length
          · exact Or.inl (E1 _ hx1)
          · have := E2 0
            rw [show x + 1 = s.length + 0 by omega, this, ih.first]
            exact Or.inr rfl
      · obtain ⟨x0, rfl⟩ : ∃ x0, x = s.length + x0 := ⟨x - s.length, by omega⟩
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hx
        obtain ⟨i', hi', hg⟩ := ih.get x0 y hx
        rw [E2 x0, show s.length + x0 + 1 = s.length + (x0 + 1) by omega, E2 (x0 + 1)]
        refine ⟨i', by simpa using hi', ?_⟩
        rcases hg with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, h2, by omega⟩
    · rw [List.length_append, E2, ih.last]; rfl
    · rcases hR i s hr with rfl | ⟨-, hil, hall⟩
      · rw [List.singleton_append, findLabelMem_cons, findLabelMem_cons, ih.label]
        split
        · exact (congrArg some (E1 0 (by simp))).symm
        · simp only [Option.map_map]
          congr 1
          funext q
          have := E2 q
          simp only [List.length_singleton] at this
          simp only [Function.comp_apply]
          rw [Nat.add_comm q 1, this]
      · rw [JasminLsemMemFlagPrefix.findLabelMem_prefix l _ _ hall, findLabelMem_cons,
          labelOf?_of_isLopn hil, ih.label]
        simp only [reduceCtorEq, ite_false, Option.map_map]
        congr 1
        funext q
        simp only [Function.comp_apply]
        rw [Nat.add_comm q s.length, E2 q]

/-- **The segment of a position of a segmented pass**: the instruction `i` at the image, its
    segment `s`, the offset `t` in the segment, the earlier instructions of the segment at the
    positions before, and the last offset where the image moves on. -/
theorem segView_flatten {R : LinstrRM → List LinstrRM → Prop} :
    ∀ {A : List LinstrRM} {segs : List (List LinstrRM)}, List.Forall₂ R A segs →
      ∀ x y, segs.flatten[x]? = some y → ∃ i s t,
        A[(segPos segs).getD x A.length]? = some i ∧ R i s ∧ s[t]? = some y ∧ t ≤ x ∧
        (∀ t', t' < s.length → segs.flatten[x - t + t']? = s[t']?) ∧
        ((segPos segs).getD (x + 1) A.length = (segPos segs).getD x A.length + 1 →
          t + 1 = s.length) := by
  intro A segs h
  induction h with
  | nil => intro x y hx; simp at hx
  | @cons i s A0 segs0 hr h ih =>
    intro x y hx
    have E2 := segPos_cons_getD_add s segs0 A0.length
    simp only [List.length_cons, List.flatten_cons] at hx ⊢
    by_cases hxs : x < s.length
    · rw [List.getElem?_append_left hxs] at hx
      refine ⟨i, s, x, by rw [segPos_cons_getD_lt hxs]; rfl, hr, hx, le_rfl,
        fun t' ht' => ?_, fun he => ?_⟩
      · rw [Nat.sub_self, Nat.zero_add, List.getElem?_append_left ht']
      · rw [segPos_cons_getD_lt hxs] at he
        by_contra hne
        rw [segPos_cons_getD_lt (by omega)] at he
        omega
    · obtain ⟨x0, rfl⟩ : ∃ x0, x = s.length + x0 := ⟨x - s.length, by omega⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hx
      obtain ⟨i', s', t, hi', hr', hst, htx, hpre, hlast⟩ := ih x0 y hx
      refine ⟨i', s', t, by rw [E2]; simpa using hi', hr', hst, by omega, fun t' ht' => ?_,
        fun he => hlast ?_⟩
      · rw [show s.length + x0 - t + t' = s.length + (x0 - t + t') by omega,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact hpre t' ht'
      · rw [show s.length + x0 + 1 = s.length + (x0 + 1) by omega, E2, E2] at he
        omega

/-- A renaming of an instruction is the instruction, or an operation of an operation. -/
theorem instrRen_cases {i j : LinstrRM} (h : InstrRen i j) :
    j = i ∨ (IsLopn i ∧ IsLopn j) := by
  obtain ⟨w, t⟩ := i
  cases w with
  | Lopn ds o ss =>
    obtain ⟨ds', ss', rfl, -⟩ := h
    exact Or.inr ⟨⟨_, _, _, rfl⟩, ⟨_, _, _, rfl⟩⟩
  | _ => exact Or.inl h

/-- **A position-wise renaming is a segmented rewrite** at the identity. -/
theorem segSpec_of_forall₂_instrRen {A A' : List LinstrRM} (h : List.Forall₂ InstrRen A A') :
    SegSpec A A' (fun x => x) := by
  have hlab : ∀ l : LLabel, ∀ {A A' : List LinstrRM}, List.Forall₂ InstrRen A A' →
      findLabelMem l A' = findLabelMem l A := by
    intro l A A' h
    induction h with
    | nil => rfl
    | @cons i j _ _ hr _ ih =>
      have : labelOf? j.1 = labelOf? i.1 := by
        rcases instrRen_cases hr with rfl | ⟨h1, h2⟩
        · rfl
        · rw [labelOf?_of_isLopn h1, labelOf?_of_isLopn h2]
      rw [findLabelMem_cons, findLabelMem_cons, this, ih]
  refine ⟨fun x y hx => ?_, rfl, h.length_eq.symm, fun l => by rw [hlab l h]; simp⟩
  obtain ⟨i, hi, hr⟩ := getElem?_of_forall₂ h hx
  refine ⟨i, hi, ?_⟩
  rcases instrRen_cases hr with rfl | ⟨h1, h2⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨h2, h1, Or.inr rfl⟩

/-- The segments of `carrySplit` are segments of a segmented rewrite. -/
theorem carrySeg_segR : SegR CarrySeg := by
  rintro i s (rfl | ⟨x, ss, m, hi, rfl⟩)
  · exact Or.inl rfl
  · refine Or.inr ⟨by simp, ⟨_, _, _, hi⟩, ?_⟩
    simp [IsLopn, carryMov]

/-- The segments of `rematReach` are segments of a segmented rewrite. -/
theorem reachSeg_segR (L : List LinstrRM) : SegR (ReachSeg L) := by
  rintro i s (rfl | ⟨x, d, m, hx, -, hd, rfl⟩)
  · exact Or.inl rfl
  · obtain ⟨dd, opn, b, sc, rest, he⟩ := idxReg?_eq_some hx
    obtain ⟨y, opn', c, hd'⟩ := immMovDst_form hd
    refine Or.inr ⟨by simp, ⟨_, _, _, he⟩, ?_⟩
    obtain ⟨d1, d2⟩ := d
    simp only at hd'
    subst hd'
    simp [IsLopn, renameDst, withIdxReg, he, idxPin]

/-- **`carrySplit` keeps a certificate of definite assignment**: the fresh name is written by
    the binding directly before the move that reads it. -/
theorem Cert.carrySplit {E : String → Prop} {C : List LinstrRM} {D : Nat → String → Prop}
    (hC : Cert E C D) (g : Nat) : ∃ D', Cert E (RegionRemat.carrySplit C g) D' := by
  have hS := segSpec_flatten carrySeg_segR (forall₂_carrySplitSegs C g)
  have hV := segView_flatten (forall₂_carrySplitSegs C g)
  refine ⟨_, Cert.of_segSpec hC hS (fun _ => False) (fun x y i hx hi r hr => ?_)
    (fun x y i hx hi hy hl r hr => ?_)⟩
  · obtain ⟨i', s, t, hi', hR, hst, htx, hpre, -⟩ := hV x y hx
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    rcases hR with rfl | ⟨x0, ss, m, hie, rfl⟩
    · rcases t with _ | t <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.some.injEq, reduceCtorEq] at hst
      subst hst
      exact Or.inl ⟨hr, id⟩
    · rcases t with _ | _ | t <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.some.injEq, reduceCtorEq] at hst <;> subst hst
      · refine Or.inl ⟨?_, id⟩
        rw [hie]
        simpa [useNames] using hr
      · simp only [carryMov, useNames, List.flatMap_cons, List.flatMap_nil, opNames,
          List.append_nil, List.mem_singleton] at hr
        subst hr
        exact Or.inr (writtenBlk_prev (by omega) (by simpa using hpre 0 (by simp))
          ⟨_, _, _, rfl⟩ (by simp [defNames, opNames]))
  · obtain ⟨i', s, t, hi', hR, hst, htx, hpre, hlast⟩ := hV x y hx
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    have ht := hlast hl
    rcases hR with rfl | ⟨x0, ss, m, hie, rfl⟩
    · simp only [List.length_singleton, Nat.add_eq_right] at ht
      subst ht
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hst
      subst hst
      exact Or.inl hr
    · simp only [List.length_cons, List.length_nil] at ht
      obtain rfl : t = 1 := by omega
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hst
      subst hst
      left
      rw [hie] at hr
      simpa [carryMov, defNames, opNames] using hr

/-- **`rematReach` keeps a certificate of definite assignment**: the fresh name is written by
    the copy directly before the access that reads it, and the liveness instruction reads the
    index the access reads. -/
theorem Cert.rematReach {E : String → Prop} {C : List LinstrRM} {D : Nat → String → Prop}
    (hC : Cert E C D) : ∃ D', Cert E (RegionRemat.rematReach C) D' := by
  have hS := segSpec_flatten (reachSeg_segR C) (forall₂_rematReachSegs C)
  have hV := segView_flatten (forall₂_rematReachSegs C)
  refine ⟨_, Cert.of_segSpec hC hS (fun _ => False) (fun x y i hx hi r hr => ?_)
    (fun x y i hx hi hy hl r hr => ?_)⟩
  · obtain ⟨i', s, t, hi', hR, hst, htx, hpre, -⟩ := hV x y hx
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    rcases hR with rfl | ⟨x0, d, m, hx0, -, hd, rfl⟩
    · rcases t with _ | t <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.some.injEq, reduceCtorEq] at hst
      subst hst
      exact Or.inl ⟨hr, id⟩
    · obtain ⟨dd, opn, b, sc, rest, he⟩ := idxReg?_eq_some hx0
      obtain ⟨y0, opn', c, hd'⟩ := immMovDst_form hd
      obtain ⟨d1, d2⟩ := d
      simp only at hd'
      subst hd'
      obtain ⟨i1, i2⟩ := i
      simp only at he
      subst he
      rcases t with _ | _ | _ | t <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.some.injEq, reduceCtorEq] at hst <;> subst hst
      · simp [renameDst, useNames, opNames] at hr
      · simp only [withIdxReg, useNames, List.flatMap_cons, opNames, List.cons_append,
          List.nil_append, List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · exact Or.inl ⟨by simp [useNames, opNames], id⟩
        · exact Or.inr (writtenBlk_prev (by omega) (by simpa using hpre 0 (by simp))
            ⟨_, _, _, rfl⟩ (by simp [renameDst, defNames, opNames]))
        · exact Or.inl ⟨by simp [useNames, opNames, hr], id⟩
      · have hr' : r = x0 := by simpa [idxPin, useNames, opNames] using hr
        subst hr'
        exact Or.inl ⟨by simp [useNames, opNames], id⟩
  · obtain ⟨i', s, t, hi', hR, hst, htx, hpre, hlast⟩ := hV x y hx
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    have ht := hlast hl
    rcases hR with rfl | ⟨x0, d, m, hx0, -, hd, rfl⟩
    · simp only [List.length_singleton, Nat.add_eq_right] at ht
      subst ht
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hst
      subst hst
      exact Or.inl hr
    · obtain ⟨dd, opn, b, sc, rest, he⟩ := idxReg?_eq_some hx0
      simp only [List.length_cons, List.length_nil] at ht
      obtain rfl : t = 2 := by omega
      obtain ⟨i1, i2⟩ := i
      simp only at he
      subst he
      simp only [defNames, List.flatMap_cons, List.flatMap_nil, opNames, List.append_nil,
        List.mem_singleton] at hr
      subst hr
      have hp := hpre 1 (by simp)
      rw [show x - 2 + 1 = x - 1 by omega] at hp
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hp
      exact Or.inr (Or.inl (writtenBlk_prev (by omega) hp ⟨_, _, _, rfl⟩
        (by simp [withIdxReg, defNames, opNames])))

/-- An operand name of `opNames` is an operand name of `opRegNames`. -/
theorem mem_opRegNames_of_mem_opNames {o : LOperand} {n : String} (h : n ∈ opNames o) :
    n ∈ opRegNames o := by
  cases o <;> simp_all [opNames, opRegNames]

/-- A name of a renamed operand is the renaming of a name of the operand. -/
theorem mem_opNames_renOp {cur : Std.HashMap String String} {o : LOperand} {r : String}
    (h : r ∈ opNames (renOp cur o)) : ∃ n ∈ opNames o, r = renName cur n := by
  cases o <;> simp_all [opNames, renOp]

section LocalDsts

variable (ok : String → Bool) (isImm : Bool) (base imms : Nat)
  (cur0 : Std.HashMap String String)

/-- A name of a destination is a name of the renamed destinations, a renamed name, or a name of
    the renaming `cur0`. -/
theorem localDsts_names (ds : List LOperand) (st : LocalSt) (r : String)
    (h : r ∈ ds.flatMap opNames) :
    r ∈ (localDsts ok isImm base imms cur0 st ds).1.flatMap opNames ∨ ok r = true ∨
      cur0.contains r = true := by
  induction ds generalizing st with
  | nil => simp at h
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.mem_append] at h
    cases d with
    | reg x =>
      unfold localDsts
      split
      · rename_i hx
        rcases h with h | h
        · simp only [opNames, List.mem_singleton] at h
          subst h
          exact Or.inr (Or.inl hx)
        · simp only [List.flatMap_cons, List.mem_append]
          grind
      · rcases h with h | h
        · simp only [opNames, List.mem_singleton] at h
          subst h
          exact Or.inl (by simp [opNames])
        · simp only [List.flatMap_cons, List.mem_append]
          grind
    | arr b k =>
      rcases h with h | h
      · simp [opNames] at h
      · rcases ih st h with h1 | h1
        · exact Or.inl (by simp [localDsts, h1])
        · exact Or.inr h1
    | imm c =>
      rcases h with h | h
      · simp [opNames] at h
      · rcases ih st h with h1 | h1
        · exact Or.inl (by simp [localDsts, h1])
        · exact Or.inr h1
    | arrIdx b x s =>
      rcases h with h | h
      · have hr : r = b ∨ r = x := by simpa [opNames] using h
        rcases renName_cases cur0 r with ⟨h1, h2⟩ | h1
        · refine Or.inl ?_
          simp only [localDsts, List.flatMap_cons, List.mem_append]
          left
          simp only [renOp, opNames, List.mem_cons, List.not_mem_nil, or_false]
          rcases hr with rfl | rfl
          · exact Or.inl h2.symm
          · exact Or.inr h2.symm
        · refine Or.inr (Or.inr ?_)
          rw [Std.HashMap.contains_eq_isSome_getElem?, h1]
          rfl
      · rcases ih st h with h1 | h1
        · exact Or.inl (by simp [localDsts, h1])
        · exact Or.inr h1

end LocalDsts

/-- A name written in a block stays written in it after a further operation. -/
theorem WrittenBlk.succ {x : Nat} {r : String} (h : WrittenBlk A' x r) {y : LinstrRM}
    (hy : A'[x]? = some y) (hl : IsLopn y) : WrittenBlk A' (x + 1) r := by
  obtain ⟨x', hx', hw, hb⟩ := h
  refine ⟨x', by omega, hw, fun z hz1 hz2 => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz2) with h | rfl
  · exact hb z hz1 h
  · exact ⟨y, hy, hl⟩

/-- A destination equal to the first source: the form of `tiedDst?`. -/
theorem tiedDst?_isSome {w : LinstrR} (h : (tiedDst? w).isSome) :
    ∃ c o ss, w = .Lopn [.reg c] o (.reg c :: ss) := by
  unfold tiedDst? at h
  split at h
  · rename_i c o c' ss
    split_ifs at h with hc
    · subst hc
      exact ⟨c, o, ss, rfl⟩
    · simp at h
  · simp at h

/-- One step of `localNames` and of `exposedNames` at an operation that is no tied update, at a
    tied update, and at any other instruction. -/
theorem localStep_cases (ok : String → Bool) (base imms : Nat) (st : LocalSt)
    (ex : Std.HashSet String × Std.HashSet String) (i0 : LinstrRM) :
    (∃ ds o ss, i0.1 = .Lopn ds o ss ∧ ¬ (tiedDst? i0.1).isSome ∧
      localStep ok base imms st i0 =
        ((.Lopn (localDsts ok (immMovDst? i0.1).isSome base imms st.1 st ds).1 o
          (ss.map (renOp st.1)), i0.2),
          (localDsts ok (immMovDst? i0.1).isSome base imms st.1 st ds).2) ∧
      expStep ex i0 =
        ((ss.flatMap opRegNames ++ ds.flatMap dstReads).foldl
            (fun x n => if ex.2.contains n then x else x.insert n) ex.1,
          ds.foldl (fun w o => match o with | .reg d => w.insert d | _ => w) ex.2)) ∨
    (∃ c o ss, i0.1 = .Lopn [.reg c] o (.reg c :: ss) ∧
      localStep ok base imms st i0 =
        ((.Lopn ([LOperand.reg c].map (renOp st.1)) o ((LOperand.reg c :: ss).map (renOp st.1)),
          i0.2), st) ∧
      expStep ex i0 =
        (((LOperand.reg c :: ss).flatMap opRegNames ++ [LOperand.reg c].flatMap dstReads).foldl
            (fun x n => if ex.2.contains n then x else x.insert n) ex.1,
          [LOperand.reg c].foldl (fun w o => match o with | .reg d => w.insert d | _ => w)
            ex.2)) ∨
    (¬ IsLopn i0 ∧ localStep ok base imms st i0 = (i0, ({}, st.2)) ∧
      expStep ex i0 = (ex.1, {})) := by
  rcases i0 with ⟨i1, tg⟩
  cases i1 with
  | Lopn ds o ss =>
    by_cases ht : (tiedDst? (.Lopn ds o ss)).isSome
    · obtain ⟨c, o', ss', he⟩ := tiedDst?_isSome ht
      simp only [LinstrR.Lopn.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact Or.inr (Or.inl ⟨c, o, ss', rfl, by simp [localStep, ht], rfl⟩)
    · exact Or.inl ⟨ds, o, ss, rfl, ht, by simp [localStep, ht], rfl⟩
  | _ => simp [localStep, expStep, IsLopn]

/-- **The invariant of `localGo`**: along the code, a read of the output is a read of the input
    of a name `localNames` does not rename, or a name written earlier in the block of the
    output; a destination name of the input is a destination name of the output, a read name
    or a renamed name. -/
theorem localGo_inv (ok : String → Bool) (base imms : Nat) (O : List LinstrRM) :
    ∀ (l : List LinstrRM) (p : Nat) (st : LocalSt) (ex : Std.HashSet String × Std.HashSet String),
    (∀ t, O[p + t]? = (localGo ok base imms st l)[t]?) →
    (∀ n, ok n = true → n ∉ (l.foldl expStep ex).1) →
    (∀ n, st.1.contains n = true → ok n = true) →
    (∀ n v : String, st.1[n]? = some v → WrittenBlk O p v) →
    (∀ n, n ∈ ex.2 → ok n = true → st.1.contains n = true) →
    ∀ t y i, (localGo ok base imms st l)[t]? = some y → l[t]? = some i →
      (∀ r ∈ useNames y.1, (r ∈ useNames i.1 ∧ ¬ ok r = true) ∨ WrittenBlk O (p + t) r) ∧
      (IsLopn y → ∀ r ∈ defNames i.1, r ∈ defNames y.1 ∨ r ∈ useNames i.1 ∨ ok r = true) := by
  intro l
  induction l with
  | nil => intro p st ex _ _ _ _ _ t y i _ hi; simp at hi
  | cons i0 l ih =>
    intro p st ex hO hX hK hV hW t y i hy hi
    have hO0 : O[p]? = some (localStep ok base imms st i0).1 := by
      simpa [localGo] using hO 0
    have hX0 : ∀ n, ok n = true → n ∉ (l.foldl expStep (expStep ex i0)).1 := hX
    have hnext : (∀ n, (localStep ok base imms st i0).2.1.contains n = true → ok n = true) ∧
        (∀ n v : String, (localStep ok base imms st i0).2.1[n]? = some v →
          WrittenBlk O (p + 1) v) ∧
        (∀ n, n ∈ (expStep ex i0).2 → ok n = true →
          (localStep ok base imms st i0).2.1.contains n = true) ∧
        (∀ y, (localStep ok base imms st i0).1 = y →
          (∀ r ∈ useNames y.1, (r ∈ useNames i0.1 ∧ ¬ ok r = true) ∨ WrittenBlk O p r) ∧
          (IsLopn y → ∀ r ∈ defNames i0.1, r ∈ defNames y.1 ∨ r ∈ useNames i0.1 ∨
            ok r = true)) := by
      obtain ⟨ds, o, ss, he, -, hst, hex⟩ | ⟨c, o, ss, he, hst, hex⟩ | ⟨hnl, hst, hex⟩ :=
        localStep_cases ok base imms st ex i0
      · rw [hst] at hO0 ⊢
        rw [hex]
        have hl : IsLopn ((LinstrR.Lopn (localDsts ok (immMovDst? i0.1).isSome base imms st.1 st
            ds).1 o (ss.map (renOp st.1)), i0.2) : LinstrRM) := ⟨_, _, _, rfl⟩
        refine ⟨fun n hn => ?_, fun n v hv => ?_, fun n hn hok => ?_, fun y hy => ?_⟩
        · rw [Std.HashMap.contains_eq_isSome_getElem?] at hn
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn
          rcases localDsts_lookup _ _ _ _ _ ds st n v hv with h | ⟨h, -⟩
          · exact hK n (by rw [Std.HashMap.contains_eq_isSome_getElem?, h]; rfl)
          · exact h
        · rcases localDsts_lookup _ _ _ _ _ ds st n v hv with h | ⟨-, h⟩
          · exact (hV n v h).succ hO0 hl
          · exact writtenBlk_prev (by omega) (by simpa using hO0) hl
              (List.mem_flatMap.mpr ⟨_, h, by simp [opNames]⟩)
        · rcases (mem_foldl_insReg ds ex.2 n).mp hn with h | h
          · exact localDsts_contains _ _ _ _ _ ds st n (Or.inl (hW n h hok))
          · exact localDsts_contains _ _ _ _ _ ds st n (Or.inr ⟨h, hok⟩)
        · subst hy
          refine ⟨fun r hr => ?_, fun _ r hr => ?_⟩
          · simp only [useNames, List.mem_flatMap, List.mem_map] at hr
            obtain ⟨_, ⟨s, hs, rfl⟩, hr⟩ := hr
            obtain ⟨n, hn, rfl⟩ := mem_opNames_renOp hr
            rcases renName_cases st.1 n with ⟨h1, h2⟩ | h1
            · rw [h2]
              refine Or.inl ⟨by rw [he]; exact List.mem_flatMap.mpr ⟨s, hs, hn⟩, fun hok => ?_⟩
              by_cases hw : n ∈ ex.2
              · have := hW n hw hok
                rw [Std.HashMap.contains_eq_isSome_getElem?, h1] at this
                simp at this
              · refine hX0 n hok (mem_foldl_expStep l _ ?_)
                rw [hex]
                refine (mem_foldl_insRd _ _ _ _).mpr (Or.inr ⟨?_, hw⟩)
                exact List.mem_append_left _
                  (List.mem_flatMap.mpr ⟨s, hs, mem_opRegNames_of_mem_opNames hn⟩)
            · exact Or.inr (hV n _ h1)
          · rw [he] at hr
            rcases localDsts_names _ _ _ _ st.1 ds st r hr with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inr (hK r h))
      · rw [hst] at hO0 ⊢
        rw [hex]
        have hl : IsLopn ((LinstrR.Lopn ([LOperand.reg c].map (renOp st.1)) o
            ((LOperand.reg c :: ss).map (renOp st.1)), i0.2) : LinstrRM) := ⟨_, _, _, rfl⟩
        have hcex : ok c = true → c ∈ ex.2 := fun hok => by
          by_contra hw
          refine hX0 c hok (mem_foldl_expStep l _ ?_)
          rw [hex]
          refine (mem_foldl_insRd _ _ _ _).mpr (Or.inr ⟨?_, hw⟩)
          simp [opRegNames]
        refine ⟨fun n hn => hK n hn, fun n v hv => (hV n v hv).succ hO0 hl,
          fun n hn hok => ?_, fun y hy => ?_⟩
        · rcases (mem_foldl_insReg [LOperand.reg c] ex.2 n).mp hn with h | h
          · exact hW n h hok
          · have hnc : n = c := by simpa using h
            subst hnc
            exact hW n (hcex hok) hok
        · subst hy
          refine ⟨fun r hr => ?_, fun _ r hr => ?_⟩
          · simp only [useNames, List.mem_flatMap, List.mem_map] at hr
            obtain ⟨_, ⟨s, hs, rfl⟩, hr⟩ := hr
            obtain ⟨n, hn, rfl⟩ := mem_opNames_renOp hr
            rcases renName_cases st.1 n with ⟨h1, h2⟩ | h1
            · rw [h2]
              refine Or.inl ⟨by rw [he]; exact List.mem_flatMap.mpr ⟨s, hs, hn⟩, fun hok => ?_⟩
              by_cases hw : n ∈ ex.2
              · have := hW n hw hok
                rw [Std.HashMap.contains_eq_isSome_getElem?, h1] at this
                simp at this
              · refine hX0 n hok (mem_foldl_expStep l _ ?_)
                rw [hex]
                refine (mem_foldl_insRd _ _ _ _).mpr (Or.inr ⟨?_, hw⟩)
                exact List.mem_append_left _
                  (List.mem_flatMap.mpr ⟨s, hs, mem_opRegNames_of_mem_opNames hn⟩)
            · exact Or.inr (hV n _ h1)
          · rw [he] at hr
            have hrc : r = c := by simpa [defNames, opNames] using hr
            subst hrc
            exact Or.inr (Or.inl (by rw [he]; simp [useNames, opNames]))
      · rw [hst] at hO0 ⊢
        rw [hex]
        refine ⟨fun n hn => by simp at hn, fun n v hv => by simp at hv,
          fun n hn => by simp at hn, fun y hy => ?_⟩
        subst hy
        refine ⟨fun r hr => ?_, fun h => absurd h hnl⟩
        exfalso
        rcases i0 with ⟨i1, tg⟩
        cases i1 <;> first | exact hnl ⟨_, _, _, rfl⟩ | simp [useNames] at hr
    obtain ⟨hK', hV', hW', h0⟩ := hnext
    rcases t with _ | t
    · have hy' : (localStep ok base imms st i0).1 = y := by simpa [localGo] using hy
      have hi' : i0 = i := by simpa using hi
      subst hi'
      simpa using h0 y hy'
    · have hy' : (localGo ok base imms (localStep ok base imms st i0).2 l)[t]? = some y := by
        simpa [localGo] using hy
      have hi' : l[t]? = some i := by simpa using hi
      have := ih (p + 1) _ (expStep ex i0) (fun t' => by
          have := hO (t' + 1)
          rw [show p + (t' + 1) = p + 1 + t' by omega] at this
          simpa [localGo] using this) hX0 hK' hV' hW' t y i hy' hi'
      rw [show p + (t + 1) = p + 1 + t by omega]
      exact this

/-- **`localNames` keeps a certificate of definite assignment**: a renamed read reads the
    fresh name of a write earlier in its block. -/
theorem Cert.localNames {keep : List String} {E : String → Prop} {C : List LinstrRM}
    {D : Nat → String → Prop}
    (hC : Cert E C D) : ∃ D', Cert E (RegionRemat.localNames keep C) D' := by
  have hI := localGo_inv (localOkK keep C) (freshBase C)
    (C.filter fun i => (immMovDst? i.1).isSome).length (RegionRemat.localNames keep C) C 0
    ({}, 0, 0) ({}, {}) (fun t => by simp [RegionRemat.localNames])
    (fun n hn hm => by
      have hE : exposedNames C = (C.foldl expStep ({}, {})).1 := rfl
      rw [← hE] at hm
      simp [localOk, localOkK, hm] at hn)
    (fun n h => by simp at h) (fun n v h => by simp at h) (fun n h => by simp at h)
  refine ⟨_, Cert.of_segSpec hC (segSpec_of_forall₂_instrRen (forall₂_localNames keep C))
    (fun r => localOkK keep C r = true) (fun x y i hx hi r hr => ?_)
    (fun x y i hx hi hl _ r hr => ?_)⟩
  · simpa using (hI x y i hx hi).1 r hr
  · rcases (hI x y i hx hi).2 hl r hr with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- **The allocation input passes keep definite assignment, forward reachability and the
    loop headers of the back edges.** -/
theorem allocPrep_chain {keep : List String} {E : String → Prop} {A : List LinstrRM}
    {D : Nat → String → Prop}
    (hC : Cert E A D) (hN : Nest A) (hG : NoGoto A) :
    (∃ D', Cert E (allocPrep keep A) D') ∧
      (∀ k, k ≤ (allocPrep keep A).length → FwdPath (allocPrep keep A) k)
      ∧ ∀ k q, BackEdge (allocPrep keep A) k q → LoopHeader (allocPrep keep A) q k := by
  have h1 := segSpec_flatten carrySeg_segR (forall₂_carrySplitSegs A 0)
  have h2 := segSpec_of_forall₂_instrRen (forall₂_localNames keep (RegionRemat.carrySplit A))
  have h3 := segSpec_flatten (reachSeg_segR _)
    (forall₂_rematReachSegs (RegionRemat.localNames keep (RegionRemat.carrySplit A)))
  have hS : SegSpec A (allocPrep keep A) _ := (h1.comp h2).comp h3
  obtain ⟨D1, hC1⟩ := Cert.carrySplit hC 0
  obtain ⟨D2, hC2⟩ := Cert.localNames (keep := keep) hC1
  obtain ⟨D3, hC3⟩ := Cert.rematReach hC2
  exact ⟨⟨D3, hC3⟩, fwdPath_of_noGoto (hS.noGoto hG),
    fun _ _ hb => loopHeader_of_nest (hS.nest hN) hb⟩

/-- A step of the position map of a segmented rewrite advances by at most one. -/
theorem SegSpec.step_le (hS : SegSpec A A' e) {x : Nat} (hx : x < A'.length) :
    e (x + 1) ≤ e x + 1 := by
  obtain ⟨i, -, h⟩ := hS.get x _ (List.getElem?_eq_getElem hx)
  rcases h with ⟨-, h⟩ | ⟨-, -, h | h⟩ <;> omega

/-- The position map of a segmented rewrite sends each position of `A'` to a position of `A`. -/
theorem SegSpec.lt_length (hS : SegSpec A A' e) {x : Nat} (hx : x < A'.length) :
    e x < A.length := by
  obtain ⟨i, hi, -⟩ := hS.get x _ (List.getElem?_eq_getElem hx)
  exact (List.getElem?_eq_some_iff.mp hi).1

/-- **The first preimage of a position of a segmented rewrite is a preimage.** -/
theorem SegSpec.map_segInv (hS : SegSpec A A' e) {k : Nat} (hk : k ≤ A.length) :
    e (segInv e A'.length k) = k := by
  have hle := segInv_le e A'.length k
  have hge : k ≤ e (segInv e A'.length k) := by
    rcases Nat.find_spec (⟨A'.length, Or.inl le_rfl⟩ : ∃ x, A'.length ≤ x ∨ k ≤ e x) with
      h | h
    · have : segInv e A'.length k = A'.length := le_antisymm hle h
      rw [this, hS.last]
      exact hk
    · exact h
  rcases hq : segInv e A'.length k with _ | q
  · have := hS.first
    rw [hq] at hge
    omega
  · have hmin := Nat.find_min (⟨A'.length, Or.inl le_rfl⟩ : ∃ x, A'.length ≤ x ∨ k ≤ e x)
      (m := q) (by unfold segInv at hq; omega)
    simp only [not_or, not_le] at hmin
    have := hS.step_le hmin.1
    rw [hq] at hge
    omega

/-- **The first preimage is strictly monotone** on the positions of `A` and its end. -/
theorem SegSpec.segInv_lt (hS : SegSpec A A' e) {k k' : Nat} (hkk : k < k')
    (hk' : k' ≤ A.length) : segInv e A'.length k < segInv e A'.length k' := by
  by_contra h
  have h1 := hS.map_segInv hk'
  have h2 := hS.map_segInv (k := k) (by omega)
  have := hS.mono _ _ (Nat.le_of_not_lt h) (segInv_le e A'.length k)
  omega

/-- The first preimage of the end of `A` is the end of `A'`. -/
theorem SegSpec.segInv_length (hS : SegSpec A A' e) :
    segInv e A'.length A.length = A'.length := by
  refine le_antisymm (segInv_le e _ _) (Nat.le_of_not_lt fun h => ?_)
  have := hS.lt_length h
  rw [hS.map_segInv le_rfl] at this
  omega

/-- **`allocPrep` is a segmented rewrite** with the position map `prepMap`. -/
theorem segSpec_allocPrep (keep : List String) (A : List LinstrRM) :
    SegSpec A (allocPrep keep A) (prepMap keep A) :=
  ((segSpec_flatten carrySeg_segR (forall₂_carrySplitSegs A 0)).comp
    (segSpec_of_forall₂_instrRen (forall₂_localNames keep (RegionRemat.carrySplit A)))).comp
    (segSpec_flatten (reachSeg_segR _)
      (forall₂_rematReachSegs (RegionRemat.localNames keep (RegionRemat.carrySplit A))))

end PassLemmas

end AllocPrepChain

end CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInitSort
