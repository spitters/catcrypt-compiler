/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelFront

@[expose] public section

set_option autoImplicit false

/-!
# One Karatsuba level: calls 4 and 5

Part of the proof of one Karatsuba level over the linked one-limb kernels
(`MpnKaratsubaDrive.KaraRunP`, theorem `MpnKaratsubaLevel.mpn_kara1P_correct`), split at the state
boundaries of the driver for the heartbeat budget and the memory cap of the build-cost guard.

## Main results

* `kara1_mid`: `z1 - z0` into `Z1` in place and `z2` into `R + 16m`.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelMid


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

/-- **Steps 5 and 6**: `z1 - z0` into `Z1`, `z2` into `R + 16m`. -/
theorem kara1_mid (Run : RunT) (F : Nat → Nat) (G : Nat) (s4 : AState)
    (m : Nat) (hm : 2 ≤ m) (hPm : ProdSpecAt Run (F m) m) (hF1 : 208 ≤ F m) (hF3 : F m ≤ G) (A B SA SB Z1 R E : BitVec 64)
    (hL : KLayout G E A B SA SB Z1 R m) (a0 a1 b0 b1 : List (BitVec 64))
    (la0 : a0.length = m) (lb0 : b0.length = m)
    (sp4 : s4.regs "%rsp" = E)
    (hZ4 : (ws s4.mem Z1 (2 * m + 2)) = mulBaseD (addD a0 a1) (addD b0 b1))
    (w4 : (ws s4.mem R (2 * m)) = mulBaseD a0 b0)
    (hR2_4 : ∀ i, i < 2 * m + 2 → wordsOf s4.mem (ix R (BitVec.ofNat 64 (2 * m))) i = 0)
    (hZt4 : ∀ i, i < m - 2 → wordsOf s4.mem (ix Z1 (BitVec.ofNat 64 (2 * m + 2))) i = 0)
    (hA1 : (ws s4.mem (ix A (BitVec.ofNat 64 m)) m) = a1)
    (hB1 : (ws s4.mem (ix B (BitVec.ofNat 64 m)) m) = b1)
    (hsub : bignumVal (pad (mulBaseD a0 b0) (2 * m + 2))
      ≤ bignumVal (mulBaseD (addD a0 a1) (addD b0 b1))) :
    ∃ s5 s6 : AState,
      Halts aMachine MpnSubU1Shipped.subU1Dec 0 (entry3 s4 Z1 Z1 R (2 * m + 2)) s5
      ∧ Run (ix R (BitVec.ofNat 64 (2 * m))) (ix A (BitVec.ofNat 64 m))
          (ix B (BitVec.ofNat 64 m)) m s5 s6
      ∧ s6.regs "%rsp" = E
      ∧ (∀ R ∈ calleeSavedL, s6.regs R = s4.regs R)
      ∧ (ws s6.mem Z1 (2 * m + 2))
          = subD (mulBaseD (addD a0 a1) (addD b0 b1)) (pad (mulBaseD a0 b0) (2 * m + 2))
      ∧ (ws s6.mem R (2 * m)) = mulBaseD a0 b0
      ∧ (ws s6.mem (ix R (BitVec.ofNat 64 (2 * m))) (2 * m)) = mulBaseD a1 b1
      ∧ (∀ i, i < 2 → wordsOf s6.mem (ix (ix R (BitVec.ofNat 64 (2 * m))) (BitVec.ofNat 64 (2 * m))) i = 0)
      ∧ (∀ i, i < m - 2 → wordsOf s6.mem (ix Z1 (BitVec.ofNat 64 (2 * m + 2))) i = 0)
      ∧ (∀ x, ¬ InFrG G E x → ¬ InBufs SA SB Z1 R m x → s6.mem x = s4.mem x) := by
  kprep
  have hR4 : (ws s4.mem R (2 * m + 2)) = pad (mulBaseD a0 b0) (2 * m + 2) := by
    rw [ws_split _ _ _ _ (by omega), w4, ws_zero (fun i hi => hR2_4 i (by omega)), pad,
      show 2 * m + 2 - (mulBaseD a0 b0).length = 2 by simp [mulBaseD, la0, lb0]; omega]
  -- step 5: Z1 := z1 - z0, in place
  obtain ⟨s5, h5, -, -, hv5, hk5, sp5, cs5⟩ := mpn_sub_n_u1_window
    (entry3 s4 Z1 Z1 R (2 * m + 2)) (2 * m + 2) (2 * m + 2) 0 Z1 (entry3_rcx ..)
    (by simp only [entry3_rsp, entry3_rdi, entry3_rsi, entry3_rdx, sp4]
        constructor <;> lay [hL.z1R, hL.z1Fr, hL.rFr])
    (by rw [entry3_rdi, ix_zero]) (by omega) (by omega)
    (by rw [entry3_rsp, sp4]; lay [hL.z1Fr])
    (by simp only [entry3_rdx, entry3_rsi, entry3_mem]; rw [hR4, hZ4]; exact hsub)
  simp only [entry3_rdi, entry3_rsi, entry3_rdx, entry3_mem, entry3_rsp, sp4] at hv5 hk5 sp5
  rw [hR4, hZ4] at hv5
  have K5 : ∀ (Y : BitVec 64) (k i : Nat), i < k → Y.toNat + 8 * k < 2 ^ 64 →
      (Y.toNat + 8 * k ≤ Z1.toNat ∨ Z1.toNat + 8 * (2 * m + 2) ≤ Y.toNat) →
      (Y.toNat + 8 * k ≤ E.toNat - 80 ∨ E.toNat ≤ Y.toNat) →
      wordsOf s5.mem Y i = wordsOf s4.mem Y i := hk5
  -- step 6: R[2m, 4m) := z2
  have hR2_5 : ∀ i, i < 2 * m + 2 → wordsOf s5.mem (ix R (BitVec.ofNat 64 (2 * m))) i = 0 := by
    intro i hi
    rw [K5 _ (2 * m + 2) i hi (by omega) (by lay [hL.z1R]) (by lay [hL.rFr]), hR2_4 i hi]
  have hA5 : (ws s5.mem (ix A (BitVec.ofNat 64 m)) m) = a1 := by
    rw [← hA1]
    exact ws_congr fun i hi =>
      K5 _ m i (List.mem_range.mp (List.mem_range.mpr hi)) (by omega) (by lay [hL.z1A]) (by lay [hL.aFr])
  have hB5 : (ws s5.mem (ix B (BitVec.ofNat 64 m)) m) = b1 := by
    rw [← hB1]
    exact ws_congr fun i hi =>
      K5 _ m i (List.mem_range.mp (List.mem_range.mpr hi)) (by omega) (by lay [hL.z1B]) (by lay [hL.bFr])
  obtain ⟨s6, r6, w6, sp6, cs6, kp6⟩ := hPm s5
    (ix R (BitVec.ofNat 64 (2 * m))) (ix A (BitVec.ofNat 64 m)) (ix B (BitVec.ofNat 64 m))
    (by rw [sp5]; constructor <;> lay [hL.rA, hL.rB, hL.rFr, hL.aFr, hL.bFr])
    (fun i hi => hR2_5 i (by omega))
  rw [sp5] at kp6 sp6
  have emm : m + m = 2 * m := by omega
  rw [emm, hA5, hB5] at w6
  have K6 : ∀ (Y : BitVec 64) (k i : Nat), i < k → Y.toNat + 8 * k < 2 ^ 64 →
      (Y.toNat + 8 * k ≤ (ix R (BitVec.ofNat 64 (2 * m))).toNat
        ∨ (ix R (BitVec.ofNat 64 (2 * m))).toNat + 8 * (m + m) ≤ Y.toNat) →
      (Y.toNat + 8 * k ≤ E.toNat - G ∨ E.toNat ≤ Y.toNat) →
      wordsOf s6.mem Y i = wordsOf s5.mem Y i :=
    fun Y k i hi hY h1 h2 => kept_iv (lo := E.toNat - F m) (up := E.toNat) kp6 hi hY h1
      (by omega)
  have bk : ∀ x, ¬ InFrG G E x → ¬ InBufs SA SB Z1 R m x → s6.mem x = s4.mem x := by
    intro x hf hb
    simp only [InBufs, InIv, InFrG] at hb hf
    have k6 : s6.mem x = s5.mem x :=
      kp6 x (fun h => hf ⟨by omega, h.2⟩) (by simp only [InIv]; omega)
    have k5 := sub1_bkeep _ s5 (2 * m + 2) (entry3_rcx ..)
      (by simp only [entry3_rsp, entry3_rdi, entry3_rsi, entry3_rdx, sp4]
          constructor <;> lay [hL.z1R, hL.z1Fr, hL.rFr]) h5 x
      (by rw [entry3_rsp, sp4]; exact fun h => hf ⟨by simp only [InFrT] at h; omega, h.2⟩) (by rw [entry3_rdi]; simp only [InIv]; omega)
    exact k6.trans k5
  refine ⟨s5, s6, h5, r6, sp6, fun R hR => (cs6 R hR).trans ((cs5 R hR).trans
    (entry3_cs _ _ _ _ _ R hR)), ?_, ?_, w6, ?_, ?_, bk⟩
  · rw [← hv5]
    exact ws_congr fun i hi => K6 Z1 (2 * m + 2) i hi (by omega) (by lay [hL.z1R]) (by lay [hL.z1Fr])
  · rw [← w4]
    exact ws_congr fun i hi => by
      rw [K6 R (2 * m) i hi (by omega) (by omega) (by lay [hL.rFr]),
        K5 R (2 * m) i hi (by omega) (by lay [hL.z1R]) (by lay [hL.rFr])]
  · intro i hi
    rw [K6 _ 2 i hi (by omega) (by omega) (by lay [hL.rFr]), wordsOf_ix _ _ _ _ (by omega),
      hR2_5 _ (by omega)]
  · intro i hi
    rw [K6 _ (m - 2) i hi (by omega) (by lay [hL.z1R]) (by lay [hL.z1Fr]),
      K5 _ (m - 2) i hi (by omega) (by omega) (by lay [hL.z1Fr]), hZt4 i hi]

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelMid
