/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.FlagChain
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInitSort
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapFinal
public import CatCrypt.Crypto.SecureCompilation.Haxc.RegionPhysImgArg

/-!
# The carry chains in the code given to the allocation

`placeChain keep code` is the output of `FlagChain.flagChain keep code` with liveness
instructions `LIVEPIN`, which the allocation removes. A removed carry-out binding becomes a
`LIVEPIN`, so that every instruction of the code has a nonempty segment, and the output is a
segmented rewrite (`SegSpec`) of the code. The liveness instructions name the registers that
the local renaming keeps (`keptB`) and that the segment of the pass does not name, so that
these registers are touched at the positions where the code touches them.

## Main definitions

* `keptB`: the names that are no block-local body register.
* `placeSeg`, `placeSegs`, `placeChain`: the segment of an instruction, the segments and the
  output.
* `PlaceSeg`, `PlaceOp`: the form of a segment and of an instruction of a changed segment.
* `placeMap`: the position map of the output.

## Main results

* `segSpec_placeChain`, `segSpec_allocPrep_placeChain`: the output, and the allocation input
  passes on it, are segmented rewrites of the code.
* `forall_placeChain`: a property of instructions that the rewrite of one instruction keeps
  passes from the code to the output.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMemLoop (IsLopn)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRegAlloc (useNames defNames)
open CatCrypt.Crypto.SecureCompilation.X86Backend.FlagChain
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionRemat
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionExportDefInitSort

/-! ## 1. The pass -/

/-- The name `n` is read after the code, is no body register, or is read before it is written
    in some block of the code. The local renaming keeps such a name. -/
def keptB (keep : List String) (code : List LinstrRM) : String → Bool :=
  let ex := exposedNames code
  let cx := callExposedNames code
  fun n => (regIdx? n).isNone || keep.contains n || ex.contains n || cx.contains n

/-- The operand is no register of a name outside `kept`. -/
def keptOp (kept : String → Bool) : LOperand → Bool
  | .reg r => kept r
  | _ => true

/-- The liveness instruction with the destinations `ds` and the sources `ss`. -/
def chainPin (ds ss : List LOperand) : LinstrRM := (.Lopn ds "LIVEPIN" ss, .reg none)

/-- The segment of the instruction `i` with the segment `s` in the output of `flagChain`. In
    place of a removed instruction it is a liveness instruction on its kept operands. Before the
    two-address form of a carry add it has a liveness instruction that reads the carry-in, when
    the carry-in is kept. -/
def placeSeg (kept : String → Bool) (i : LinstrRM) (s : List LinstrRM) : List LinstrRM :=
  match s with
  | [] =>
      match i.1 with
      | .Lopn ds _ ss => [chainPin (ds.filter (keptOp kept)) (ss.filter (keptOp kept))]
      | _ => [i]
  | [(.Lopn _ _ [_, _, _], _)] => s
  | s =>
      match i.1 with
      | .Lopn _ o [_, _, .reg c] =>
          if o = "ADCX:64" ∧ kept c = true then chainPin [] [.reg c] :: s else s
      | _ => s

/-- The segments of `placeChain`, one per instruction of the code. -/
def placeSegs (keep : List String) (code : List LinstrRM) : List (List LinstrRM) :=
  List.zipWith (placeSeg (keptB keep code)) code (flagChainSegs keep code)

/-- **The carry chains of a code in the carry flag, with one nonempty segment per
    instruction.** -/
def placeChain (keep : List String) (code : List LinstrRM) : List LinstrRM :=
  (placeSegs keep code).flatten

/-- The position map of `placeChain`: the position in the code of each output position, and the
    end of the code at the end. -/
def placeMap (keep : List String) (code : List LinstrRM) (x : Nat) : Nat :=
  (segPos (placeSegs keep code)).getD x code.length

/-! ## 2. The segments -/

/-- The form of the segment `s` of the instruction `i`. -/
def PlaceSeg (kept : String → Bool) (i : LinstrRM) (s : List LinstrRM) : Prop :=
  s = [i] ∨
  (∃ x ss, i.1 = .Lopn [.reg x] "ADCXHI:64" ss ∧
    s = [chainPin ([.reg x].filter (keptOp kept)) (ss.filter (keptOp kept))]) ∨
  ∃ o d a b c, (o = "ADD:64" ∨ o = "ADCX:64") ∧
    i.1 = .Lopn [.reg d] "ADCX:64" [.reg a, .reg b, .reg c] ∧
    s = (if kept c = true then [chainPin [] [.reg c]] else []) ++ twoAddr o i.2 d a b

/-- The segment `placeSeg` of a segment of `flagChain` has the form `PlaceSeg`. -/
theorem placeSeg_of_flagSeg {kept : String → Bool} {i : LinstrRM} {s : List LinstrRM}
    (h : FlagSeg cfOps i s) : PlaceSeg kept i (placeSeg kept i s) := by
  rcases h with rfl | ⟨rfl, x, ss, hi⟩ | ⟨o, d, a, b, c, ho, hi, rfl⟩
  · obtain ⟨w, t⟩ := i
    refine Or.inl ?_
    unfold placeSeg
    split
    · grind
    · rfl
    · rename_i h1
      split
      · simp_all
      · rfl
  · grind [placeSeg, PlaceSeg]
  · refine Or.inr (Or.inr ⟨o, d, a, b, c, by grind [cfOps], hi, ?_⟩)
    simp only [twoAddr, placeSeg, hi]
    split_ifs <;> simp_all

/-- Segments of the form `FlagSeg` give segments of the form `PlaceSeg`. -/
theorem forall₂_zipWith_placeSeg (kept : String → Bool) {l : List LinstrRM}
    {segs : List (List LinstrRM)} (h : List.Forall₂ (FlagSeg cfOps) l segs) :
    List.Forall₂ (PlaceSeg kept) l (List.zipWith (placeSeg kept) l segs) := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (placeSeg_of_flagSeg hr) ih

/-- The segments of `placeChain` have the form `PlaceSeg`. -/
theorem forall₂_placeSegs (keep : List String) (code : List LinstrRM) :
    List.Forall₂ (PlaceSeg (keptB keep code)) code (placeSegs keep code) :=
  forall₂_zipWith_placeSeg _ (forall₂_flagChainSegs keep code)

/-- The two-address form consists of operations. -/
theorem isLopn_of_mem_twoAddr {o d a b : String} {t : MemTag} {j : LinstrRM}
    (h : j ∈ twoAddr o t d a b) : IsLopn j := by
  grind [twoAddr, IsLopn]

/-- A segment is its instruction, or a nonempty list of operations in place of an operation. -/
theorem placeSeg_segR (kept : String → Bool) : SegR (PlaceSeg kept) := by
  intro i s h
  rcases h with rfl | ⟨x, ss, hi, rfl⟩ | ⟨o, d, a, b, c, ho, hi, rfl⟩
  · exact Or.inl rfl
  · grind [chainPin, IsLopn]
  · have h1 := twoAddr_ne_nil o i.2 d a b
    have h2 : ∀ y ∈ twoAddr o i.2 d a b, IsLopn y := fun y hy => isLopn_of_mem_twoAddr hy
    grind [chainPin, IsLopn]

/-- **`placeChain` is a segmented rewrite** of the code at the position map `placeMap`. -/
theorem segSpec_placeChain (keep : List String) (code : List LinstrRM) :
    SegSpec code (placeChain keep code) (placeMap keep code) :=
  segSpec_flatten (placeSeg_segR _) (forall₂_placeSegs keep code)

/-- **The allocation input passes on `placeChain` are a segmented rewrite** of the code. -/
theorem segSpec_allocPrep_placeChain (keep : List String) (code : List LinstrRM) :
    SegSpec code (allocPrep keep (placeChain keep code))
      (fun x => placeMap keep code (prepMap keep (placeChain keep code) x)) :=
  (segSpec_placeChain keep code).comp (segSpec_allocPrep keep _)

/-! ## 3. Instruction-wise properties -/

/-- The instruction `j` of a changed segment of `i`: a move, an add, a carry add or a liveness
    instruction on operands of the carry add or carry-out binding `i`. -/
def PlaceOp (i j : LinstrRM) : Prop :=
  ∃ ds o ss ds' o' ss', i.1 = .Lopn ds o ss ∧ (o = "ADCX:64" ∨ o = "ADCXHI:64") ∧
    j.1 = .Lopn ds' o' ss' ∧
    (o' = "MOV:64" ∨ o' = "ADD:64" ∨ o' = "ADCX:64" ∨ o' = "LIVEPIN") ∧
    ∀ p ∈ ds' ++ ss', p ∈ ds ++ ss

/-- An instruction of a segment is its instruction or is related to it by `PlaceOp`. -/
theorem PlaceSeg.mem {kept : String → Bool} {i j : LinstrRM} {s : List LinstrRM}
    (h : PlaceSeg kept i s) (hj : j ∈ s) : j = i ∨ PlaceOp i j := by
  rcases h with rfl | ⟨x, ss, hi, rfl⟩ | ⟨o, d, a, b, c, ho, hi, rfl⟩
  · grind
  · grind [PlaceOp, chainPin]
  · grind [PlaceOp, chainPin, twoAddr]

/-- **A property of the instructions of the code holds on the output** when `PlaceOp` keeps
    it. -/
theorem forall_placeChain {P : LinstrRM → Prop} {keep : List String} {code : List LinstrRM}
    (h : ∀ i ∈ code, P i) (hP : ∀ i j, PlaceOp i j → P i → P j) :
    ∀ j ∈ placeChain keep code, P j := by
  intro j hj
  obtain ⟨s, hs, hjs⟩ := List.mem_flatten.mp hj
  obtain ⟨i, hi, hr⟩ := exists_mem_of_forall₂ (forall₂_placeSegs keep code) hs
  grind [PlaceSeg.mem]

end CatCrypt.Crypto.SecureCompilation.Haxc.FlagChainPlace
