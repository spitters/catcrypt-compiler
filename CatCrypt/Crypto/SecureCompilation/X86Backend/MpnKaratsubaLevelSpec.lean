/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevel

@[expose] public section

set_option autoImplicit false

/-!
# One Karatsuba level as a framed product run

`MpnKaratsubaLevel.mpn_kara1P_correct` is one level over sub-products that meet
`MpnKaratsubaDrive.ProdSpecF`. This module makes the level itself such a product run: its
scratch (`SA`, `SB`, `Z1`) lies on the stack directly below the sub-products' frames, `Z1` is
zeroed first (`clearW`), and the layout comes from `klayout_of_stack`. The level then meets
`ProdSpecF` on even sizes with the frame `lvlFrame G m`, the step a recursion iterates.

## Main results

* `lvlFrame`, `lvlRun`: the frame and the run of a level on `2m` limbs.
* `lvlRun_spec`: on every `n = 2m` with `m ≥ 2`, `lvlRun Run G` satisfies the conclusion of
  `ProdSpecF` with the frame `lvlFrame G m`, for any `Run` meeting `ProdSpecF` with frames
  between `208` and `G`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelSpec


open CatCrypt.Crypto.SecureCompilation.X86Backend
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulTrip (at' ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesValue (wordsOf calleeSavedL)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulBytesCorrect (toNat_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubBytesCorrect (ArgLayout)
open CatCrypt.Crypto.SecureCompilation.MultiLimbKernel (bignumVal)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDenote (addD subD mulBaseD mulBaseD_val)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaSched (pad kara1 kara1_eq_mulBaseD kara1_sub_ok)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsFrame
  (read64_congr inRange8_toNat wordsOf_ix)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaFrame
  (InWin inWin_toNat kept_gen window_gen am1Fr add1Fr mpn_add_n_u1_window mpn_sub_n_u1_window)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulRowsU1Frame
  (RowsRun1 RowsLayout1 mpn_mul_rows_u1_correct Keeps1)

/-- The `n` words of the buffer `X` in the memory `mm`. -/
local notation "ws " mm:max X:max n:max => List.map (wordsOf mm X) (List.range n)

/-- `omega` with the named layout facts only (the layout's disjunctions are not in the context). -/
local macro "lay " "[" ts:term,* "]" : tactic => do
  let mut acc ← `(tactic| omega)
  for t in ts.getElems.reverse do
    acc ← `(tactic| (have := $t; $acc))
  return acc

-- The fit facts of the layout and the addresses of the windows, by name.
set_option hygiene false in
local macro "kprep" : tactic => `(tactic| (
  have aFit := hL.aFit; have bFit := hL.bFit; have saFit := hL.saFit; have sbFit := hL.sbFit
  have z1Fit := hL.z1Fit; have rFit := hL.rFit; have frFit := hL.frFit; have g208 := hL.g208
  have eAm := toNat_ix A m (by omega); have eBm := toNat_ix B m (by omega)
  have eRm := toNat_ix R m (by omega); have eR2 := toNat_ix R (2 * m) (by omega)
  have eR4 := toNat_ix R (4 * m) (by omega); have eZt := toNat_ix Z1 (2 * m + 2) (by omega)
  have eR22 := toNat_ix (ix R (BitVec.ofNat 64 (2 * m))) (2 * m) (by omega)
  have lw : ∀ (mm : AMem) (X : BitVec 64) (k : Nat), (ws mm X k).length = k := by simp))


open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDrive
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevel (mpn_kara1P_correct)

/-- The frame of a level over sub-products of frame at most `G`, on `2m` limbs: `G` bytes and
    the scratch `SA`, `SB` (`m + 1` words) and `Z1` (`3m + 2` words). -/
def lvlFrame (G m : Nat) : Nat := G + 8 * (5 * m + 4)

/-- **A level as a product run.** On `n = 2m` limbs (`m ≥ 2`), with `E` the entry stack
    pointer: zero the `3m + 2` words of `Z1 = E - lvlFrame G m`, then run `KaraRunP Run` with
    `SA = E - G - 8(m + 1)` and `SB = E - G - 16(m + 1)`. -/
def lvlRun (Run : RunT) (G : Nat) : RunT := fun RP UP VP n s s' =>
  ∃ m, n = 2 * m ∧ 2 ≤ m ∧
    KaraRunP Run m UP VP (s.regs "%rsp" - BitVec.ofNat 64 (G + 8 * (m + 1)))
      (s.regs "%rsp" - BitVec.ofNat 64 (G + 16 * (m + 1)))
      (s.regs "%rsp" - BitVec.ofNat 64 (lvlFrame G m)) RP
      (clearW s (s.regs "%rsp" - BitVec.ofNat 64 (lvlFrame G m)) (3 * m + 2)) s'

/-- **A level meets the framed product specification** on every even size `n = 2m ≥ 4`,
    with frame `lvlFrame G m`, when its sub-products meet `ProdSpecF` with frames between `208`
    and `G`. -/
theorem lvlRun_spec (Run : RunT) (F : Nat → Nat) (G : Nat) (m : Nat) (hm : 2 ≤ m)
    (hPm : ProdSpecAt Run (F m) m) (hPm1 : ProdSpecAt Run (F (m + 1)) (m + 1))
    (hF1 : 208 ≤ F m) (hF2 : 208 ≤ F (m + 1)) (hF3 : F m ≤ G) (hF4 : F (m + 1) ≤ G)
    (s : AState) (RP UP VP : BitVec 64)
    (hL : PLayout (lvlFrame G m) (s.regs "%rsp") RP UP VP (2 * m))
    (hz : ∀ i, i < 2 * (2 * m) + 2 → wordsOf s.mem RP i = 0) :
    ∃ s', lvlRun Run G RP UP VP (2 * m) s s'
      ∧ (ws s'.mem RP (2 * m + 2 * m)) = mulBaseD (ws s.mem UP (2 * m)) (ws s.mem VP (2 * m))
      ∧ s'.regs "%rsp" = s.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s.regs R)
      ∧ (∀ x, ¬ ((s.regs "%rsp").toNat - lvlFrame G m ≤ x.toNat ∧ x.toNat < (s.regs "%rsp").toNat) →
          ¬ InIv RP (2 * m + 2 * m) x → s'.mem x = s.mem x) := by
  have hG : 208 ≤ G := hF1.trans hF3
  generalize hE : s.regs "%rsp" = E at hL ⊢
  simp only [lvlFrame] at hL ⊢
  have hFr := hL.frFit
  have eZ1 := toNat_sub_ofNat E (G + 8 * (5 * m + 4)) (by omega)
  have hEl := E.isLt
  have rFit := hL.rpFit
  have uFit := hL.upFit
  have vFit := hL.vpFit
  set Z1 := E - BitVec.ofNat 64 (G + 8 * (5 * m + 4)) with hZ1
  set s1 := clearW s Z1 (3 * m + 2) with hs1
  have z1Fit : Z1.toNat + 8 * (3 * m + 2) < 2 ^ 64 := by omega
  have r1 : s1.regs = s.regs := clearW_regs s Z1 _
  have sp1 : s1.regs "%rsp" = E := by rw [r1, hE]
  -- words of buffers off the frame are kept by the zeroing
  have keep1 : ∀ (B : BitVec 64) (k i : Nat), i < k → B.toNat + 8 * k < 2 ^ 64 →
      (B.toNat + 8 * k ≤ E.toNat - (G + 8 * (5 * m + 4)) ∨ E.toNat ≤ B.toNat) →
      wordsOf s1.mem B i = wordsOf s.mem B i := by
    intro B k i hi hB hBF
    apply kept_iv (lo := E.toNat - (G + 8 * (5 * m + 4))) (up := E.toNat)
      (fun x _ hx => clearW_keep s Z1 (3 * m + 2) z1Fit x hx) hi hB
      (by omega) hBF
  have hLK : KLayout G (s1.regs "%rsp") UP VP (E - BitVec.ofNat 64 (G + 8 * (m + 1)))
      (E - BitVec.ofNat 64 (G + 16 * (m + 1))) Z1 RP m := by
    rw [sp1]
    exact klayout_of_stack G m hG E UP VP RP hL
  obtain ⟨sf, run, w, sp, cs, bk⟩ := mpn_kara1P_correct Run F G s1 m hm hPm hPm1 hF1 hF2
    hF3 hF4 UP VP _ _ Z1 RP hLK
    (fun i hi => clearW_words s Z1 (3 * m + 2) z1Fit i hi)
    (fun i hi => by
      rw [keep1 RP (2 * (2 * m) + 2) i (by omega) rFit (by have := hL.rpFr; omega)]
      exact hz i (by omega))
  have hU : (ws s1.mem UP (2 * m)) = (ws s.mem UP (2 * m)) :=
    ws_congr fun i hi => keep1 UP (2 * m) i hi uFit (by have := hL.upFr; omega)
  have hV : (ws s1.mem VP (2 * m)) = (ws s.mem VP (2 * m)) :=
    ws_congr fun i hi => keep1 VP (2 * m) i hi vFit (by have := hL.vpFr; omega)
  rw [hU, hV] at w
  refine ⟨sf, ⟨m, rfl, hm, by rw [hE]; exact run⟩, by rw [show 2 * m + 2 * m = 4 * m by omega]; exact w,
    by rw [sp, sp1], fun R hR => by rw [cs R hR, r1], ?_⟩
  intro x hf hx
  have eSA := toNat_sub_ofNat E (G + 8 * (m + 1)) (by omega)
  have eSB := toNat_sub_ofNat E (G + 16 * (m + 1)) (by omega)
  rw [bk x (by rw [sp1]; simp only [InFrG]; omega)
    (by simp only [InBufs, InIv]; simp only [InIv] at hx; omega)]
  apply clearW_keep s Z1 (3 * m + 2) z1Fit x
  simp only [InIv]
  omega

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelSpec
