/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame

/-!
# The separation from the layout with frame arrays

`ImageAddrFrame.imgSep_of_regions` separates an array map whose slots are no frame-array
names. This module separates an array map that also has frame-array slots: a frame-array name
`fa.<o>.<n>` of the body that is its own array of `n` words, with its base at its frame
address. The frame-array check `faRangesOkB` places the words of each frame array in the
frame range of the layout, apart from the red-zone word, from the word of every spill or save
name and from the other frame arrays; the frame range of the layout is at most `2 ^ 64 - 8`
bytes wide, so these integer separations are separations of addresses.

## Main results

* `imgSep_of_frameOk`: the separation from the layout with frame-array slots.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytes (spillQsaveOff cmovRedZone)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (Params)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedAddr
  (frameP frameP_gp redW spillQsaveOff_of_fa)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrintedCFG (frameRsp)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodePrinted (gpOk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenMem (Region regLen regK regLay)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenNode
  (rsOK abiBase abiReg cells_disjoint frameSep_of_regions)
open CatCrypt.Crypto.SecureCompilation.Haxc (AbiLayout)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState Disjoint8 disjoint8_add_ofInt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrSim (ImgSep cellAt)

/-- The cell `j` of an array at the address `p + c` is the address `p + (c + 8 j)`. -/
theorem cellAt_add_ofInt (p : BitVec 64) (c : Int) (j : Nat) :
    cellAt (p + BitVec.ofInt 64 c) j = p + BitVec.ofInt 64 (c + 8 * j) := by
  simp only [cellAt, BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  grind

/-- Two words at offsets of a frame range of width at most `2 ^ 64 - 8`, at least eight bytes
    apart, are disjoint. -/
theorem disjoint8_in_range (p : BitVec 64) {lo hi c c' : Int} (hspan : hi - lo ≤ 2 ^ 64 - 8)
    (h1 : lo ≤ c) (h2 : c ≤ hi) (h1' : lo ≤ c') (h2' : c' ≤ hi)
    (hsep : c + 8 ≤ c' ∨ c' + 8 ≤ c) :
    Disjoint8 (p + BitVec.ofInt 64 c) (p + BitVec.ofInt 64 c') :=
  disjoint8_add_ofInt p c c' (by omega) (by omega)

/-- The frame offset of a frame-array name `fa.<o>.<n>` is `o`. -/
theorem offOf_of_faParts {body : Lcmd} {q : String} {o n : Nat}
    (h : faParts? q = some (o, n)) : offOf body q = some (o : Int) := by
  have hfa : hasPrefix q "fa." = true := by grind [faParts?]
  simp [offOf, spillQsaveOff_of_fa hfa, h]

/-- The frame offset of a name that is no frame-array name is its spill or save offset. -/
theorem offOf_of_not_fa {body : Lcmd} {q : String} (h : faB q = false) :
    offOf body q = spillQsaveOff (Params.ofBody body).frame (Params.ofBody body).spillW q
      (Params.ofBody body).qsaveB := by
  have hp : faParts? q = none := by simpa [faB] using h
  simp [offOf, hp]

/-- **The separation from the layout with frame arrays.** At the entry state `sa` of a layout
    `σ` whose regions `rs` pass `rsOK`, whose frame range is at most `2 ^ 64 - 8` bytes wide,
    under the entry precondition `σ.Regions sa` and the frame check, the restricted frame of
    the body, an array map and bases are separated when: each slot has a frame word; a slot
    that is no frame-array name holds a region at its length, under a name that is no
    frame-array name, at its entry base; and a frame-array slot `fa.<o>.<n>` is its own array
    of `n` words with its base at its frame word. -/
theorem imgSep_of_frameOk {σ : AbiLayout} {rs : List Region} (hrs : rsOK σ rs = true)
    {sa : AState} (h : σ.Regions sa) (hspan : σ.frameHi - σ.frameLo ≤ 2 ^ 64 - 8)
    {body : Lcmd} (hf : frameOkB σ body = true)
    {slotArr : String → Option (String × Nat)} {base : String → BitVec 64}
    (hsl : ∀ q A n, slotArr q = some (A, n) → faB q = false →
      regLen rs A = n ∧ faB A = false ∧ base A = abiBase (abiReg σ) sa A)
    (hslf : ∀ q A n, slotArr q = some (A, n) →
      ∃ a, frameIn body (frameP (Params.ofBody body) (frameRsp body sa)) q = some a)
    (hfa : ∀ q A n, slotArr q = some (A, n) → faB q = true →
      A = q ∧ (∃ o, faParts? q = some (o, n))
        ∧ ∀ a, frameIn body (frameP (Params.ofBody body) (frameRsp body sa)) q = some a →
          base q = a) :
    ImgSep (frameIn body (frameP (Params.ofBody body) (frameRsp body sa))) slotArr base
      (frameRsp body sa) := by
  have hred := frameOkB_red hf
  have hfr : faRangesOkB σ body = true := by
    simp only [frameOkB, Bool.and_eq_true] at hf
    exact hf.2
  have S := faRangesOkB_sound hfr
  have hword : ∀ q a, frameIn body (frameP (Params.ofBody body) (frameRsp body sa)) q = some a →
      ∃ o : Int, σ.frameLo ≤ o ∧ o ≤ σ.frameHi ∧ a = sa.regs "%rsp" + BitVec.ofInt 64 o := by
    intro q a ha
    obtain ⟨hq, o, ho, rfl⟩ := frameIn_some ha
    have := frameOkB_range hf hq ho
    exact ⟨_, this.1, this.2, rfl⟩
  have hcellR : ∀ q A n j, slotArr q = some (A, n) → faB q = false → j < n →
      regK rs A j ∧ cellAt (base A) j = (regLay rs (abiBase (abiReg σ) sa)).addr A j := by
    intro q A n j hq hfa hj
    obtain ⟨hl, -, hb⟩ := hsl q A n hq hfa
    refine ⟨?_, ?_⟩
    · unfold regK
      rw [hl]
      exact hj
    · rw [hb]
      rfl
  have hcellF : ∀ q A n j, slotArr q = some (A, n) → faB q = true → j < n →
      ∃ o : Nat, A = q ∧ q ∈ bodyNamesI body ∧ faParts? q = some (o, n)
        ∧ cellAt (base A) j
          = sa.regs "%rsp" + BitVec.ofInt 64 ((o : Int) - (Params.ofBody body).frame + 8 * j)
        ∧ σ.frameLo ≤ (o : Int) - (Params.ofBody body).frame + 8 * j
        ∧ (o : Int) - (Params.ofBody body).frame + 8 * j ≤ σ.frameHi := by
    intro q A n j hq hfaq hj
    obtain ⟨hA, ⟨o, hp⟩, hb⟩ := hfa q A n hq hfaq
    subst A
    obtain ⟨a, ha⟩ := hslf q q n hq
    obtain ⟨hqb, o', ho', rfl⟩ := frameIn_some ha
    rw [offOf_of_faParts hp] at ho'
    cases ho'
    obtain ⟨-, hlo, hhi, -⟩ := S.1 q hqb o n hp
    refine ⟨o, rfl, hqb, hp, ?_, by omega, by omega⟩
    rw [hb _ ha, cellAt_add_ofInt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hslf, ?_⟩
  · intro q q' a a' ha ha' hne
    obtain ⟨hq, o, ho, rfl⟩ := frameIn_some ha
    obtain ⟨hq', o', ho', rfl⟩ := frameIn_some ha'
    have hd := frameOkB_pair hf hq hq' hne ho ho'
    apply disjoint8_add_ofInt <;> omega
  · intro q A n j hq hj q' a ha hq'fa
    cases hb : faB q
    · obtain ⟨hk, he⟩ := hcellR q A n j hq hb hj
      rw [he]
      obtain ⟨o, h1, h2, rfl⟩ := hword q' a ha
      exact (frameSep_of_regions hrs h A j hk o h1 h2).symm
    · obtain ⟨o, hA, hqb, hp, he, hlo, hhi⟩ := hcellF q A n j hq hb hj
      subst A
      rw [he]
      obtain ⟨hq', w, hw, rfl⟩ := frameIn_some ha
      have hwr := frameOkB_range hf hq' hw
      rw [offOf_of_not_fa hq'fa] at hw
      have hsep := (S.1 q hqb o n hp).2.2.2.2.1 q' hq' w hw
      exact disjoint8_in_range _ hspan hlo hhi hwr.1 hwr.2 (by omega)
  · intro q A n q' A' n' j j' hq hq' hj hj' hne
    cases hb : faB q <;> cases hb' : faB q'
    · obtain ⟨hk, he⟩ := hcellR q A n j hq hb hj
      obtain ⟨hk', he'⟩ := hcellR q' A' n' j' hq' hb' hj'
      rw [he, he']
      exact cells_disjoint hrs h hk hk' (by
        rintro ⟨rfl, rfl⟩
        rcases hne with hne | hne <;> exact hne rfl)
    · obtain ⟨hk, he⟩ := hcellR q A n j hq hb hj
      obtain ⟨o', -, -, -, he', hlo', hhi'⟩ := hcellF q' A' n' j' hq' hb' hj'
      rw [he, he']
      exact (frameSep_of_regions hrs h A j hk _ hlo' hhi').symm
    · obtain ⟨o, -, -, -, he, hlo, hhi⟩ := hcellF q A n j hq hb hj
      obtain ⟨hk', he'⟩ := hcellR q' A' n' j' hq' hb' hj'
      rw [he, he']
      exact frameSep_of_regions hrs h A' j' hk' _ hlo hhi
    · obtain ⟨o, hA, hqb, hp, he, hlo, hhi⟩ := hcellF q A n j hq hb hj
      obtain ⟨o', hA', hqb', hp', he', hlo', hhi'⟩ := hcellF q' A' n' j' hq' hb' hj'
      subst A A'
      rw [he, he']
      by_cases hqq : q = q'
      · subst hqq
        rw [hp] at hp'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp')
        have hjj : j ≠ j' := by
          rcases hne with hne | hne
          · exact absurd rfl hne
          · exact hne
        exact disjoint8_in_range _ hspan hlo hhi hlo' hhi' (by omega)
      · have hd := S.2 q hqb q' hqb' hqq o n o' n' hp hp'
        exact disjoint8_in_range _ hspan hlo hhi hlo' hhi' (by omega)
  · intro q q' A n n' hq hq'
    cases hb : faB q <;> cases hb' : faB q'
    · rw [← (hsl q A n hq hb).1, ← (hsl q' A n' hq' hb').1]
    · obtain ⟨rfl, -, -⟩ := hfa q' A n' hq' hb'
      rw [(hsl q _ n hq hb).2.1] at hb'
      cases hb'
    · obtain ⟨rfl, -, -⟩ := hfa q A n hq hb
      rw [(hsl q' _ n' hq' hb').2.1] at hb
      cases hb
    · obtain ⟨rfl, ⟨o, hp⟩, -⟩ := hfa q A n hq hb
      obtain ⟨he, ⟨o', hp'⟩, -⟩ := hfa q' A n' hq' hb'
      subst he
      rw [hp] at hp'
      exact (Prod.mk.inj (Option.some.inj hp')).2
  · intro q A n j hq hj
    have hr : redW (frameRsp body sa)
        = sa.regs "%rsp" + BitVec.ofInt 64 (cmovRedZone - (Params.ofBody body).frame) := by
      simp only [redW, frameRsp, BitVec.add_assoc, ← BitVec.ofInt_add]
      congr 2
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [hr]
    cases hb : faB q
    · obtain ⟨hk, he⟩ := hcellR q A n j hq hb hj
      rw [he]
      exact frameSep_of_regions hrs h A j hk _ hred.1 hred.2
    · obtain ⟨o, hA, hqb, hp, he, hlo, hhi⟩ := hcellF q A n j hq hb hj
      subst A
      rw [he]
      have hsep := (S.1 q hqb o n hp).2.2.2.1
      exact disjoint8_in_range _ hspan hred.1 hred.2 hlo hhi (by omega)
  · intro r hr
    unfold frameIn
    split
    · exact frameP_gp hr
    · rfl
  · intro q A n a hq hfaq ha
    obtain ⟨hA, -, hb⟩ := hfa q A n hq hfaq
    subst A
    exact hb a ha

end CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame
