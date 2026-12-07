/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW

/-!
# The slot map and the entry bases of the region route with frame arrays

The frame arrays of a printed body, the slot map that gives each frame array `fa.<o>.<n>` of
the body its own array of `n` words beside the slots of the word-array parameters, and the
entry bases at the frame map of the body. At a body without a frame-array name each of them
is its counterpart without frame arrays (`slotArrOf`, `ImageAddrRouteW.baseR`).

## Main definitions

* `faSlotsOf`: the frame arrays of a printed body.
* `slotArrFa`, `slotArrR`: the slot map with frame arrays.
* `baseRF`: the entry bases of the region route at the frame map of the body.

## Main results

* `faSlotsOf_eq_nil`, `slotArrR_eq_of_nil`, `baseRF_eq_of_noFa`: at a body without a
  frame-array name the definitions are those without frame arrays.
* `slotArrR_cases`: a slot of `slotArrR` is a parameter slot or a frame-array name of the body.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenNode (abiReg abiBase)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (bodyNamesI)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW (baseR)

/-- The frame arrays of a printed body: each frame-array name `fa.<o>.<n>` of the body with
    its offset and its length. -/
def faSlotsOf (body : Lcmd) : List (String × Nat × Nat) :=
  (bodyNamesI body).eraseDups.filterMap fun q => (faParts? q).map fun p => (q, p.1, p.2)

/-- The slot map with frame arrays: the slot of each frame array of `fas` is its own array;
    every other slot is that of `sl`. -/
def slotArrFa (fas : List (String × Nat × Nat)) (sl : String → Option (String × Nat))
    (q : String) : Option (String × Nat) :=
  match fas.find? (·.1 == q) with
  | some e => some (e.1, e.2.2)
  | none => sl q

/-- At no frame array the slot map is `sl`. -/
@[simp] theorem slotArrFa_nil (sl : String → Option (String × Nat)) :
    slotArrFa [] sl = sl := by
  funext q
  simp [slotArrFa]

/-- **The slot map of the region route**: the slots of the word-array parameters
    (`slotArrOf`) and the frame arrays of the printed body. The code generator expands each
    application in place (`macro_inline`), so that an application to the body alone computes
    `faSlotsOf body` once, as an argument of the partial application of `slotArrFa`. -/
@[macro_inline]
def slotArrR (σ : AbiLayout) (nm : String → String) (body : Lcmd) :
    String → Option (String × Nat) :=
  slotArrFa (faSlotsOf body) (slotArrOf σ nm)

/-- **The entry bases of the region route**: `entryBase` at the frame map of the printed
    body, read through `unren ps`. -/
abbrev baseRF (σ : AbiLayout) (sa : AState) (ps : List (String × String)) (body : Lcmd) :
    String → BitVec 64 :=
  fun A => entryBase σ (frameE body sa) sa (unren ps A)

/-- A body without a frame-array name has no frame array. -/
theorem faSlotsOf_eq_nil {body : Lcmd} (h : ∀ q ∈ bodyNamesI body, faB q = false) :
    faSlotsOf body = [] := by
  rw [faSlotsOf, List.filterMap_eq_nil_iff]
  intro q hq
  have hp : faParts? q = none := by simpa [faB] using h q (List.mem_eraseDups.mp hq)
  simp [hp]

/-- At a body without a frame array the slot map is `slotArrOf σ nm`. -/
theorem slotArrR_eq_of_nil (σ : AbiLayout) (nm : String → String) {body : Lcmd}
    (h : faSlotsOf body = []) : slotArrR σ nm body = slotArrOf σ nm := by
  simp [slotArrR, h]

/-- A name with a frame array at the frame map of a body is a frame-array name of the body. -/
theorem faCell?_frameE {body : Lcmd} {sa : AState} {y : String} {a : BitVec 64} {n : Nat}
    (h : faCell? (frameE body sa) y = some (a, n)) : y ∈ bodyNamesI body ∧ faB y = true := by
  obtain ⟨hfa, hy⟩ := faCell?_spec h
  exact ⟨(X86Backend.ImageAddrFrame.frameIn_some hy).1, hfa⟩

/-- At a body without a frame-array name the entry bases are `baseR`. -/
theorem baseRF_eq_of_noFa (σ : AbiLayout) (sa : AState) (ps : List (String × String))
    {body : Lcmd} (h : ∀ q ∈ bodyNamesI body, faB q = false) :
    baseRF σ sa ps body = baseR σ sa ps := by
  funext A
  simp only [baseRF, baseR, entryBase]
  split
  · rename_i a n hc
    obtain ⟨hq, hfa⟩ := faCell?_frameE hc
    rw [h _ hq] at hfa
    cases hfa
  · rfl

/-- A slot of `slotArrR` is a slot of a word-array parameter, or a frame-array name of the
    body that is its own array at the length its name gives. -/
theorem slotArrR_cases {σ : AbiLayout} {nm : String → String} {body : Lcmd} {q A : String}
    {n : Nat} (h : slotArrR σ nm body q = some (A, n)) :
    (slotArrOf σ nm q = some (A, n) ∧ faB q = false)
      ∨ (A = q ∧ q ∈ bodyNamesI body ∧ ∃ o, faParts? q = some (o, n)) := by
  unfold slotArrR slotArrFa at h
  split at h
  · rename_i e he
    right
    have hq : e.1 = q := by simpa using List.find?_some he
    obtain ⟨q0, hq0, he0⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some he)
    obtain ⟨⟨o, m⟩, hp, rfl⟩ := Option.map_eq_some_iff.mp he0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst hq
    exact ⟨rfl, List.mem_eraseDups.mp hq0, o, hp⟩
  · exact Or.inl ⟨h, slotArrOf_not_fa q A n h⟩

/-- A frame-array name of a body is the name of a frame array of the body. -/
theorem mem_faSlotsOf {body : Lcmd} {q : String} {o n : Nat} (hq : q ∈ bodyNamesI body)
    (hp : faParts? q = some (o, n)) : (q, o, n) ∈ faSlotsOf body :=
  List.mem_filterMap.mpr ⟨q, List.mem_eraseDups.mpr hq, by simp [hp]⟩

/-- A frame-array name of a body has a frame word at the frame map of the body. -/
theorem frameE_fa {body : Lcmd} (sa : AState) {q : String} {o n : Nat}
    (hq : q ∈ bodyNamesI body) (hp : faParts? q = some (o, n)) :
    ∃ a, frameE body sa q = some a := by
  apply frameE_some
  have h1 : q ∈ X86Backend.ImageAddrFrame.frameNames body := by
    simp only [X86Backend.ImageAddrFrame.frameNames, List.mem_filter, List.mem_eraseDups, hp,
      Option.map_some]
    refine ⟨hq, ?_⟩
    cases X86Backend.LprogBytes.spillQsaveOff _ _ q _ <;> rfl
  simp [X86Backend.ImageAddrFrame.frameMark, h1]

/-- The entry base of a frame-array name at its frame word is the frame word. -/
theorem entryBase_of_fa {σ : AbiLayout} {fr : String → Option (BitVec 64)} {sa : AState}
    {q : String} {o n : Nat} {a : BitVec 64} (hp : faParts? q = some (o, n))
    (ha : fr q = some a) : entryBase σ fr sa q = a := by
  simp [entryBase, faCell?, hp, ha]

/-- The entry base of a name depends on the frame map only at that name. -/
theorem entryBase_congr {σ : AbiLayout} {fr fr' : String → Option (BitVec 64)} {sa : AState}
    {y : String} (h : fr y = fr' y) : entryBase σ fr sa y = entryBase σ fr' sa y := by
  simp only [entryBase, faCell?, h]

/-- **The hypotheses of `ImageAddrFrame.imgSep_of_frameOk` at the slot map `slotArrR`** and
    the entry bases at the frame map of a body that passes the entry check: a parameter slot
    holds a region of `rsOf σ` at its length at its parameter base; every slot has a frame
    word; a frame-array slot is its own array with its base at its frame word. -/
theorem slotArrR_sepHyps {σ : AbiLayout} {nm : String → String} {body : Lcmd}
    (hent : entryB σ nm body = true) (sa : AState) :
    (∀ q A n, slotArrR σ nm body q = some (A, n) → faB q = false →
      X86Backend.DecodeGenMem.regLen (rsOf σ) A = n ∧ faB A = false
        ∧ entryBase σ (frameE body sa) sa A = abiBase (abiReg σ) sa A)
    ∧ (∀ q A n, slotArrR σ nm body q = some (A, n) → ∃ a, frameE body sa q = some a)
    ∧ (∀ q A n, slotArrR σ nm body q = some (A, n) → faB q = true →
      A = q ∧ (∃ o, faParts? q = some (o, n))
        ∧ ∀ a, frameE body sa q = some a → entryBase σ (frameE body sa) sa q = a) := by
  have E := entryB_spec hent sa
  refine ⟨fun q A n hq hfa => ?_, fun q A n hq => ?_, fun q A n hq hfa => ?_⟩
  · rcases slotArrR_cases hq with ⟨h0, -⟩ | ⟨-, -, o, hp⟩
    · obtain ⟨j, a, -, -, rfl, -⟩ := slotArrOf_some h0
      exact ⟨E.len q _ n h0, by simp [faB, faParts?_argName], entryBase_argName σ _ sa j⟩
    · simp [faB, hp] at hfa
  · rcases slotArrR_cases hq with ⟨h0, -⟩ | ⟨-, hqb, o, hp⟩
    · exact E.slot q A n h0
    · exact frameE_fa sa hqb hp
  · rcases slotArrR_cases hq with ⟨-, h0⟩ | ⟨hA, -, o, hp⟩
    · rw [hfa] at h0
      cases h0
    · exact ⟨hA, ⟨o, hp⟩, fun a ha => entryBase_of_fa hp ha⟩

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim (ImgRel)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells (cellBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCellFold (Slots)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightCells (cellIdx frameC slotArrC
  emptyArrs imgRel_cellArrs cellBody_save cellIdx_slotOfReg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW (cellNamesRB cellNamesRB_spec)

/-- The entry state of a virtual body with cells and frame arrays: `entryV` at the frame map
    of the printed body with the cells of `R`, at the bases `baseRF`, with the arrays of `R`
    emptied. -/
abbrev emptiedEntryF (σ : AbiLayout) (ps : List (String × String)) (R : Slots) (body : Lcmd)
    (sa : AState) : LstateM :=
  emptyArrs R (entryV σ (frameC (baseRF σ sa ps body) R (frameE body sa)) sa (unren ps))

/-- **The entry relation with frame arrays.** For a printed body that passes the entry check
    and the check of the cell names of `R`, and a renaming `ps` that `unren ps` undoes on the
    argument names and on the frame-array names of the body, the entry state `emptiedEntryF`
    and the address state `entryA σ sa` are related at the frame map with the cells, the slot
    map `slotArrR` with the cell arrays and the bases `baseRF`. -/
theorem imgRel_entryF {σ : AbiLayout} {nm : String → String} {ps : List (String × String)}
    {R : Slots} {body : Lcmd}
    (hent : entryB σ nm body = true) (hN : cellNamesRB R σ body = true)
    (hU : ∀ j, j < σ.args.length → unren ps (renOf ps (argName j)) = argName j)
    (hUfa : ∀ e ∈ faSlotsOf body, unren ps (renOf ps e.1) = e.1)
    (sa : AState) (hreg : σ.Regions sa) (fn : String) :
    ImgRel (frameC (baseRF σ sa ps body) R (frameE body sa))
      (slotArrC R (slotRen (slotArrR σ nm body) (renOf ps))) (baseRF σ sa ps body)
      (cellBody (slotArrC R (slotRen (slotArrR σ nm body) (renOf ps))) body)
      { prog := { base := emptiedEntryF σ ps R body sa, lfn := fn }, zf := false }
      (entryA σ sa) false := by
  have E := entryB_spec hent sa
  have N := cellNamesRB_spec hN
  have hgpN : ∀ r, gpOk r = true → cellIdx R r = none := by
    intro r hr
    cases hc : cellIdx R r with
    | none => rfl
    | some _ =>
        have := N.gp r (by rw [hc]; rfl)
        rw [hr] at this
        cases this
  have hun : ∀ q A n, slotArrR σ nm body q = some (A, n) → unren ps (renOf ps A) = A := by
    intro q A n hq
    rcases slotArrR_cases hq with ⟨h0, -⟩ | ⟨rfl, hqb, o, hp⟩
    · obtain ⟨j, a, hj, -, rfl, -⟩ := slotArrOf_some h0
      exact hU j (List.getElem?_eq_some_iff.mp hj).1
    · exact hUfa _ (mem_faSlotsOf hqb hp)
  have hcA : ∀ q A n, slotArrR σ nm body q = some (A, n) → cellIdx R A = none := by
    intro q A n hq
    rcases slotArrR_cases hq with ⟨h0, -⟩ | ⟨rfl, hqb, -⟩
    · obtain ⟨j, a, hj, -, rfl, -⟩ := slotArrOf_some h0
      exact N.arg j (List.getElem?_eq_some_iff.mp hj).1
    · exact N.body A hqb
  have hrel0 := imgRel_entryV_slots (σ := σ) (nm := nm)
    (fr := frameC (baseRF σ sa ps body) R (frameE body sa)) (sa := sa)
    (body := cellBody (slotArrC R (slotRen (slotArrR σ nm body) (renOf ps))) body)
    (fn := fn) (ren := renOf ps) (un := unren ps) (sl := slotArrR σ nm body)
    (base := baseRF σ sa ps body)
    ((E.argSrc hreg.stackIn).congr (fun x hx => by simp only [frameC, hgpN _ hx])
      (fun x => by simp only [frameC, cellIdx_slotOfReg]))
    (fun _ _ hs => cellBody_save hent hs) hU
    (fun q A n hq => by
      rcases slotArrR_cases hq with ⟨h0, -⟩ | ⟨rfl, hqb, o, hp⟩
      · exact Or.inl h0
      · obtain ⟨a, ha⟩ := frameE_fa sa hqb hp
        refine Or.inr ⟨rfl, hUfa _ (mem_faSlotsOf hqb hp), a, ?_⟩
        simp [faCell?, hp, frameC, N.body A hqb, ha])
    (fun q A n hq => by
      simp only [baseRF]
      rw [hun q A n hq]
      apply entryBase_congr
      simp [frameC, hcA q A n hq])
  exact imgRel_cellArrs (R := R) hrel0

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap
