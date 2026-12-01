/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW

/-!
# The separation with the cells at bases that hold frame arrays

`ImageAddrRouteW.imgSep_cellsU` adds the cells of the cell arrays `R` to a separation whose
bases are the entry bases `abiBase` read through a name map. This module states the same for
bases that also hold frame arrays: the bases are `abiBase` under the name map on the cell
arrays and on the arrays of the slots that are no frame-array names, and each cell of a
frame-array slot lies in the frame range of the layout.

## Main results

* `imgSep_cellsUF`: the separation with the cells at bases that hold frame arrays.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.Haxc (AbiLayout)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState Disjoint8)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenMem (Region regLen regK regLay)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenNode (rsOK abiBase abiReg
  cells_disjoint frameSep_of_regions)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim (ImgSep cellAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCellFold (Slots isArrB isArrB_mem)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightCells

/-- **The separation with the cells at bases that hold frame arrays.** `imgSep_cellsU` at a
    base map that is `abiBase` under `un` on the cell arrays and on the arrays of the slots
    that are no frame-array names, when each cell of a frame-array slot lies in the frame
    range of the layout. -/
theorem imgSep_cellsUF {σ : AbiLayout} {rs : List Region} (hrs : rsOK σ rs = true) {sa : AState}
    (hreg : σ.Regions sa) {fr : String → Option (BitVec 64)}
    {sl : String → Option (String × Nat)} {rsp : BitVec 64} {R : Slots} {un ren : String → String}
    {base : String → BitVec 64}
    (hS : ImgSep fr sl base rsp)
    (hword : ∀ q a, fr q = some a →
      ∃ o : Int, σ.frameLo ≤ o ∧ o ≤ σ.frameHi ∧ a = sa.regs "%rsp" + BitVec.ofInt 64 o)
    (hsl : ∀ q A n, sl q = some (A, n) → faB q = false →
      regLen rs (un A) = n ∧ base A = abiBase (abiReg σ) sa (un A))
    (hfaw : ∀ q A n j, sl q = some (A, n) → faB q = true → j < n →
      ∃ o : Int, σ.frameLo ≤ o ∧ o ≤ σ.frameHi
        ∧ cellAt (base A) j = sa.regs "%rsp" + BitVec.ofInt 64 o)
    (hbR : ∀ p ∈ R, base p.1 = abiBase (abiReg σ) sa (un p.1))
    (hRlen : ∀ p ∈ R, regLen rs (un p.1) = p.2)
    (hrenR : ∀ p ∈ R, ren (un p.1) = p.1)
    (hrenS : ∀ q A n, sl q = some (A, n) → ren (un A) = A)
    (hgpC : ∀ q, (cellIdx R q).isSome = true → gpOk q = false)
    (hslC : ∀ q A n, sl q = some (A, n) → cellIdx R q = none) :
    ImgSep (frameC base R fr) (slotArrC R sl) base rsp := by
  have hkR : ∀ q A j, cellIdx R q = some (A, j) → regK rs (un A) j := by
    intro q A j h
    obtain ⟨n, hn, hj, -⟩ := cellIdx_spec h
    unfold regK
    rw [hRlen _ hn]
    exact hj
  have hcR : ∀ q A j, cellIdx R q = some (A, j) →
      cellAt (base A) j = (regLay rs (abiBase (abiReg σ) sa)).addr (un A) j := by
    intro q A j h
    obtain ⟨n, hn, -, -⟩ := cellIdx_spec h
    rw [hbR _ hn]
    rfl
  have hcS : ∀ q A n j, sl q = some (A, n) → faB q = false → j < n →
      regK rs (un A) j
        ∧ cellAt (base A) j = (regLay rs (abiBase (abiReg σ) sa)).addr (un A) j := by
    intro q A n j h hfa hj
    obtain ⟨hl, hb⟩ := hsl q A n h hfa
    refine ⟨?_, ?_⟩
    · unfold regK
      rw [hl]
      exact hj
    · rw [hb]
      rfl
  have hArr : ∀ q A j, cellIdx R q = some (A, j) → isArrB R A = true := by
    intro q A j h
    obtain ⟨n, hn, -, -⟩ := cellIdx_spec h
    exact isArrB_mem hn
  have hrenC : ∀ q A j, cellIdx R q = some (A, j) → ren (un A) = A := by
    intro q A j h
    obtain ⟨n, hn, -, -⟩ := cellIdx_spec h
    exact hrenR _ hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q q' a a' ha ha' hne
    unfold frameC at ha ha'
    cases hc : cellIdx R q with
    | some Aj =>
        obtain ⟨A, j⟩ := Aj
        rw [hc] at ha
        cases ha
        rw [hcR q A j hc]
        cases hc' : cellIdx R q' with
        | some Aj' =>
            obtain ⟨A', j'⟩ := Aj'
            rw [hc'] at ha'
            cases ha'
            rw [hcR q' A' j' hc']
            refine cells_disjoint hrs hreg (hkR q A j hc) (hkR q' A' j' hc') ?_
            rintro ⟨hA, rfl⟩
            have hAA : A = A' := by rw [← hrenC q A j hc, ← hrenC q' A' j hc', hA]
            subst hAA
            obtain ⟨-, -, -, hq⟩ := cellIdx_spec hc
            obtain ⟨-, -, -, hq'⟩ := cellIdx_spec hc'
            exact hne (hq.trans hq'.symm)
        | none =>
            rw [hc'] at ha'
            obtain ⟨o, h1, h2, rfl⟩ := hword q' a' ha'
            exact (frameSep_of_regions hrs hreg (un A) j (hkR q A j hc) o h1 h2).symm
    | none =>
        rw [hc] at ha
        cases hc' : cellIdx R q' with
        | some Aj' =>
            obtain ⟨A', j'⟩ := Aj'
            rw [hc'] at ha'
            cases ha'
            rw [hcR q' A' j' hc']
            obtain ⟨o, h1, h2, rfl⟩ := hword q a ha
            exact frameSep_of_regions hrs hreg (un A') j' (hkR q' A' j' hc') o h1 h2
        | none =>
            rw [hc'] at ha'
            exact hS.frames q q' a a' ha ha' hne
  · intro q A n j hq hj q' a ha hf
    obtain ⟨m, hsq, hcase⟩ := slotArrC_some hq
    rcases hcase with ⟨-, rfl⟩ | ⟨hA, rfl⟩
    · exact absurd hj (Nat.not_lt_zero j)
    · unfold frameC at ha
      cases hc : cellIdx R q' with
      | some Aj' =>
          obtain ⟨A', j'⟩ := Aj'
          rw [hc] at ha
          cases ha
          rw [hcR q' A' j' hc]
          cases hb : faB q
          · obtain ⟨hk, he⟩ := hcS q A n j hsq hb hj
            rw [he]
            refine cells_disjoint hrs hreg hk (hkR q' A' j' hc) ?_
            rintro ⟨hAA, -⟩
            have hAA' : A = A' := by rw [← hrenS q A n hsq, ← hrenC q' A' j' hc, hAA]
            subst hAA'
            rw [hArr q' A j' hc] at hA
            cases hA
          · obtain ⟨o, h1, h2, he⟩ := hfaw q A n j hsq hb hj
            rw [he]
            exact frameSep_of_regions hrs hreg (un A') j' (hkR q' A' j' hc) o h1 h2
      | none =>
          rw [hc] at ha
          exact hS.cellFrame q A n j hsq hj q' a ha hf
  · intro q A n q' A' n' j j' hq hq' hj hj' hne
    obtain ⟨m, hsq, hcase⟩ := slotArrC_some hq
    obtain ⟨m', hsq', hcase'⟩ := slotArrC_some hq'
    rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hj (Nat.not_lt_zero j)
    rcases hcase' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hj' (Nat.not_lt_zero j')
    exact hS.cells q A n q' A' n' j j' hsq hsq' hj hj' hne
  · intro q q' A n n' hq hq'
    obtain ⟨m, hsq, hcase⟩ := slotArrC_some hq
    obtain ⟨m', hsq', hcase'⟩ := slotArrC_some hq'
    have hm := hS.len q q' A m m' hsq hsq'
    rcases hcase with ⟨hA, rfl⟩ | ⟨hA, rfl⟩ <;> rcases hcase' with ⟨hA', rfl⟩ | ⟨hA', rfl⟩
    · rfl
    · rw [hA] at hA'; cases hA'
    · rw [hA] at hA'; cases hA'
    · exact hm
  · intro q A n j hq hj
    obtain ⟨m, hsq, hcase⟩ := slotArrC_some hq
    rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact absurd hj (Nat.not_lt_zero j)
    · exact hS.red q A n j hsq hj
  · intro r hr
    unfold frameC
    cases hc : cellIdx R r with
    | some Aj =>
        have := hgpC r (by rw [hc]; rfl)
        rw [hr] at this
        cases this
    | none => exact hS.gp r hr
  · intro q A n hq
    obtain ⟨m, hsq, -⟩ := slotArrC_some hq
    obtain ⟨a, ha⟩ := hS.slotFrame q A m hsq
    refine ⟨a, ?_⟩
    unfold frameC
    rw [hslC q A m hsq]
    exact ha
  · intro q A n a hq hfa ha
    obtain ⟨m, hsq, -⟩ := slotArrC_some hq
    unfold frameC at ha
    rw [hslC q A m hsq] at ha
    exact hS.faBase q A m a hsq hfa ha

end CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRouteW
