/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeStackRoom
public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrameSep
public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall

/-!
# The separation of a caller from the layout with frame arrays

`CalleeStackRoom.callerSep_of_regions` derives `ImageAddrCall.CallerSep` for an array map whose
slots are regions. This module derives it for a slot map that also has frame-array slots
`fa.<o>.<n>`, which are their own arrays with the base at their frame word.

## Main results

* `frameNonnegFB`: the frame check of a calling body without the conjunct that refuses
  frame-array names.
* `frameAbove_of_frameNonnegFB`: soundness of that check.
* `callerSep_of_frameOk`: `CallerSep` from the layout at a slot map with frame arrays.
* `callerSep_slotRen`: `CallerSep` at a renamed slot map.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeStackRoomFrame

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport (Lcmd faB faParts?)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (Params)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr (frameP)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (frameRsp)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenMem (Region regLen regK)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenNode
  (rsOK abiBase abiReg frameSep_of_regions)
open CatCrypt.Crypto.SecureCompilation.Haxc (AbiLayout)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCall
  (frameNonnegB CallerSep FrameAbove)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotRen slotRen_some)
open CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeStackRoom

/-- **The frame check of a calling body, with frame arrays**: every frame offset `o` of the
    body, from the stack register after the prologue, is non-negative with `o + 16 + G` at
    most `2 ^ 64`. This is `ImageAddrCall.frameNonnegB` without its second conjunct, which
    refuses every frame-array name. -/
def frameNonnegFB (body : Lcmd) (G : Nat) : Bool :=
  (frameOffs body).all (fun o => decide (0 ≤ o ∧ o.toNat + 16 + G ≤ 2 ^ 64))

/-- **Soundness of the frame check with frame arrays**: the restricted frame of a body
    accepted by `frameNonnegFB` lies above the stack register after the prologue. -/
theorem frameAbove_of_frameNonnegFB {body : Lcmd} {G : Nat}
    (h : frameNonnegFB body G = true) (sa0 : AState) :
    FrameAbove (frameIn body (frameP (Params.ofBody body) (frameRsp body sa0)))
      (frameRsp body sa0) G := by
  intro q a ha
  unfold frameNonnegFB at h
  obtain ⟨hq, o, ho, rfl⟩ := frameIn_some ha
  have hb := List.all_eq_true.mp h o (mem_frameOffs hq ho)
  simp only [decide_eq_true_eq] at hb
  refine ⟨o.toNat, hb.2, ?_⟩
  rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hb.1]
  simp only [frameRsp, BitVec.add_assoc, ← BitVec.ofInt_add]
  congr 2
  simp only [Int.ofNat_eq_natCast]
  omega

/-- **The separation of a caller from the layout, with frame arrays.**
    `CalleeStackRoom.callerSep_of_regions` at a slot map whose frame-array slots `fa.<o>.<n>`
    are their own arrays, with the base at their frame word, under the frame check `frameOkB`
    of the body and a frame range of at most `2 ^ 64 - 8` bytes (the hypotheses of
    `ImageAddrFrame.imgSep_of_frameOk`). -/
theorem callerSep_of_frameOk {σ : AbiLayout} {rs : List Region} (hrs : rsOK σ rs = true)
    {sa0 : AState} (h : σ.Regions sa0) (hspan : σ.frameHi - σ.frameLo ≤ 2 ^ 64 - 8)
    {body : Lcmd} {G : Nat} (hr : stackRoomB σ body G = true)
    (hn : frameNonnegFB body G = true) (hf : frameOkB σ body = true)
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64}
    (hsl : ∀ q A n, slotArr q = some (A, n) → faB q = false →
      regLen rs A = n ∧ base A = abiBase (abiReg σ) sa0 A)
    (hfa : ∀ q A n, slotArr q = some (A, n) → faB q = true →
      A = q ∧ (∃ o, faParts? q = some (o, n))
        ∧ ∃ a, frameIn body (frameP (Params.ofBody body) (frameRsp body sa0)) q = some a
          ∧ base q = a) :
    CallerSep (frameIn body (frameP (Params.ofBody body) (frameRsp body sa0))) slotArr
      base (frameRsp body sa0) G := by
  refine ⟨frameAbove_of_frameNonnegFB hn sa0, fun q A n j hq hj x hx => ?_⟩
  have hfr : faRangesOkB σ body = true := by
    simp only [frameOkB, Bool.and_eq_true] at hf
    exact hf.2
  have S := faRangesOkB_sound hfr
  simp only [stackRoomB, decide_eq_true_eq] at hr
  have hret : frameRsp body sa0 + BitVec.ofInt 64 (-8)
      = sa0.regs "%rsp" + BitVec.ofInt 64 (-(((Params.ofBody body).frame : Int) + 8)) := by
    simp only [frameRsp, BitVec.add_assoc, ← BitVec.ofInt_add]
    congr 2
    simp only [Int.ofNat_eq_natCast]
    omega
  rw [hret]
  cases hfq : faB q with
  | false =>
    obtain ⟨hl, hb⟩ := hsl q A n hq hfq
    have hk : regK rs A j := by
      unfold regK
      rw [hl]
      exact hj
    rw [hb] at hx
    exact byte_notInCell (fun o h1 h2 => frameSep_of_regions hrs h A j hk o h1 h2)
      (by omega) hr.2 hx
  | true =>
    obtain ⟨rfl, ⟨o, hp⟩, a, ha, hb⟩ := hfa q A n hq hfq
    obtain ⟨hqb, o', ho', rfl⟩ := frameIn_some ha
    rw [offOf_of_faParts hp] at ho'
    cases ho'
    obtain ⟨hn0, hlo, hhi, -⟩ := S.1 _ hqb o n hp
    rw [hb, cellAt_add_ofInt] at hx
    refine byte_notInCell (lo := σ.frameLo) (hi := -(((Params.ofBody body).frame : Int) + 8))
      (fun o'' h1 h2 => ?_) (by omega) (le_refl _) hx
    exact disjoint8_in_range _ (hi := σ.frameHi) hspan h1 (by omega) (by omega) (by omega)
      (by omega)

/-- **The caller separation at a renamed slot map**: `CallerSep` at the slot map `slotRen sl
    ren`, with the base map read through the inverse renaming `un`. -/
theorem callerSep_slotRen {frame : String → Option (BitVec 64)}
    {sl : String → Option (String × Nat)} {base : String → BitVec 64} {rsp : BitVec 64}
    {G : Nat} {ren un : String → String} (h : CallerSep frame sl base rsp G)
    (hun : ∀ q A n, sl q = some (A, n) → un (ren A) = A) :
    CallerSep frame (slotRen sl ren) (fun y => base (un y)) rsp G := by
  refine ⟨h.frames, fun q A' n j hq hj x hx => ?_⟩
  obtain ⟨A, hA, rfl⟩ := slotRen_some hq
  simp only [hun q A n hA] at hx
  exact h.cells q A n j hA hj x hx

end CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeStackRoomFrame
