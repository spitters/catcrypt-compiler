/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelMid

@[expose] public section

set_option autoImplicit false

/-!
# One Karatsuba level: calls 6 and 7

Part of the proof of one Karatsuba level over the linked one-limb kernels
(`MpnKaratsubaDrive.KaraRunP`, theorem `MpnKaratsubaLevel.mpn_kara1P_correct`), split at the state
boundaries of the driver for the heartbeat budget and the memory cap of the build-cost guard.

## Main results

* `back_keep`: the byte-level keep of the last two calls.
* `kara1_back`: `t = z1 - z0 - z2` into `Z1` and `t` added into `R + 8m` in place.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelBack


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

/-- The byte-level keep of steps 7 and 8. -/
theorem back_keep (G : Nat) (s6 s7 sf : AState) (m : Nat) (hm : 2 ≤ m) (A B SA SB Z1 R E : BitVec 64)
    (hL : KLayout G E A B SA SB Z1 R m) (sp6 : s6.regs "%rsp" = E) (sp7 : s7.regs "%rsp" = E)
    (h7 : Halts aMachine MpnSubU1Shipped.subU1Dec 0
      (entry3 s6 Z1 Z1 (ix R (BitVec.ofNat 64 (2 * m))) (2 * m + 2)) s7)
    (h8 : Halts aMachine MpnAddU1Shipped.addU1Dec 0
      (entry3 s7 (ix R (BitVec.ofNat 64 m)) (ix R (BitVec.ofNat 64 m)) Z1 (3 * m)) sf) :
    ∀ x, ¬ InFrG G E x → ¬ InBufs SA SB Z1 R m x → sf.mem x = s6.mem x := by
  kprep
  intro x hf hb
  simp only [InBufs, InIv, InFrG] at hb hf
  have k8 := add1_bkeep _ sf (3 * m) (entry3_rcx ..)
    (by simp only [entry3_rsp, entry3_rdi, entry3_rsi, entry3_rdx, sp7]
        constructor <;> lay [hL.z1R, hL.z1Fr, hL.rFr]) h8 x
    (by rw [entry3_rsp, sp7]; exact fun h => hf ⟨by simp only [InFrT] at h; omega, h.2⟩) (by rw [entry3_rdi]; simp only [InIv]; omega)
  have k7 := sub1_bkeep _ s7 (2 * m + 2) (entry3_rcx ..)
    (by simp only [entry3_rsp, entry3_rdi, entry3_rsi, entry3_rdx, sp6]
        constructor <;> lay [hL.z1R, hL.z1Fr, hL.rFr]) h7 x
    (by rw [entry3_rsp, sp6]; exact fun h => hf ⟨by simp only [InFrT] at h; omega, h.2⟩) (by rw [entry3_rdi]; simp only [InIv]; omega)
  exact k8.trans k7

/-- **Steps 7 and 8**: `t = z1 - z0 - z2` into `Z1`, and `t` added into `R + 8m`. -/
theorem kara1_back (G : Nat) (s6 : AState) (m : Nat) (hm : 2 ≤ m) (A B SA SB Z1 R E : BitVec 64)
    (hL : KLayout G E A B SA SB Z1 R m) (a0 a1 b0 b1 : List (BitVec 64))
    (la0 : a0.length = m) (la1 : a1.length = m) (lb0 : b0.length = m) (lb1 : b1.length = m)
    (sp6 : s6.regs "%rsp" = E)
    (hZ6 : (ws s6.mem Z1 (2 * m + 2))
      = subD (mulBaseD (addD a0 a1) (addD b0 b1)) (pad (mulBaseD a0 b0) (2 * m + 2)))
    (hR0 : (ws s6.mem R (2 * m)) = mulBaseD a0 b0)
    (w6 : (ws s6.mem (ix R (BitVec.ofNat 64 (2 * m))) (2 * m)) = mulBaseD a1 b1)
    (hR4 : ∀ i, i < 2 → wordsOf s6.mem (ix (ix R (BitVec.ofNat 64 (2 * m))) (BitVec.ofNat 64 (2 * m))) i = 0)
    (hZt6 : ∀ i, i < m - 2 → wordsOf s6.mem (ix Z1 (BitVec.ofNat 64 (2 * m + 2))) i = 0)
    (hsub : bignumVal (pad (mulBaseD a1 b1) (2 * m + 2))
      ≤ bignumVal (subD (mulBaseD (addD a0 a1) (addD b0 b1)) (pad (mulBaseD a0 b0) (2 * m + 2)))) :
    ∃ s7 sf : AState,
      Halts aMachine MpnSubU1Shipped.subU1Dec 0
        (entry3 s6 Z1 Z1 (ix R (BitVec.ofNat 64 (2 * m))) (2 * m + 2)) s7
      ∧ Halts aMachine MpnAddU1Shipped.addU1Dec 0
        (entry3 s7 (ix R (BitVec.ofNat 64 m)) (ix R (BitVec.ofNat 64 m)) Z1 (3 * m)) sf
      ∧ sf.regs "%rsp" = E
      ∧ (∀ R ∈ calleeSavedL, sf.regs R = s6.regs R)
      ∧ (ws sf.mem R (4 * m))
          = (mulBaseD a0 b0 ++ mulBaseD a1 b1).take m
            ++ (addD ((mulBaseD a0 b0 ++ mulBaseD a1 b1).drop m)
              (pad (subD (subD (mulBaseD (addD a0 a1) (addD b0 b1)) (pad (mulBaseD a0 b0) (2 * m + 2)))
                (pad (mulBaseD a1 b1) (2 * m + 2))) (3 * m))).take (3 * m)
      ∧ (∀ x, ¬ InFrG G E x → ¬ InBufs SA SB Z1 R m x → sf.mem x = s6.mem x) := by
  kprep
  have hR2_6 : (ws s6.mem (ix R (BitVec.ofNat 64 (2 * m))) (2 * m + 2))
      = pad (mulBaseD a1 b1) (2 * m + 2) := by
    rw [ws_split _ _ _ _ (by omega), w6, pad, ws_zero hR4,
      show 2 * m + 2 - (mulBaseD a1 b1).length = 2 by simp [mulBaseD, la1, lb1]; omega]
  -- step 7: Z1 := t, in place
  obtain ⟨s7, h7, -, -, hv7, hk7, sp7, cs7⟩ := mpn_sub_n_u1_window
    (entry3 s6 Z1 Z1 (ix R (BitVec.ofNat 64 (2 * m))) (2 * m + 2)) (2 * m + 2) (2 * m + 2) 0 Z1
    (entry3_rcx ..)
    (by simp only [entry3_rsp, entry3_rdi, entry3_rsi, entry3_rdx, sp6]
        constructor <;> lay [hL.z1R, hL.z1Fr, hL.rFr])
    (by rw [entry3_rdi, ix_zero]) (by omega) (by omega)
    (by rw [entry3_rsp, sp6]; lay [hL.z1Fr])
    (by simp only [entry3_rdx, entry3_rsi, entry3_mem]; rw [hR2_6, hZ6]; exact hsub)
  simp only [entry3_rdi, entry3_rsi, entry3_rdx, entry3_mem, entry3_rsp, sp6] at hv7 hk7 sp7
  rw [hR2_6, hZ6] at hv7
  have K7 : ∀ (Y : BitVec 64) (k i : Nat), i < k → Y.toNat + 8 * k < 2 ^ 64 →
      (Y.toNat + 8 * k ≤ Z1.toNat ∨ Z1.toNat + 8 * (2 * m + 2) ≤ Y.toNat) →
      (Y.toNat + 8 * k ≤ E.toNat - 80 ∨ E.toNat ≤ Y.toNat) →
      wordsOf s7.mem Y i = wordsOf s6.mem Y i := hk7
  have hR_7 : (ws s7.mem R (4 * m)) = mulBaseD a0 b0 ++ mulBaseD a1 b1 := by
    have := ws_split s7.mem R (2 * m) (2 * m) (by omega)
    rw [show 2 * m + 2 * m = 4 * m by omega] at this
    rw [this, ← hR0, ← w6]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · exact ws_congr fun i hi => K7 R (2 * m) i hi (by omega) (by lay [hL.z1R]) (by lay [hL.rFr])
    · exact ws_congr fun i hi => K7 _ (2 * m) i hi (by omega) (by lay [hL.z1R]) (by lay [hL.rFr])
  have hRm_7 : (ws s7.mem (ix R (BitVec.ofNat 64 m)) (3 * m))
      = (mulBaseD a0 b0 ++ mulBaseD a1 b1).drop m := by
    have := ws_split s7.mem R m (3 * m) (by omega)
    rw [show m + 3 * m = 4 * m by omega, hR_7] at this
    rw [this, List.drop_left' (lw _ _ _)]
  have hZ_7 : (ws s7.mem Z1 (3 * m))
      = pad (subD (subD (mulBaseD (addD a0 a1) (addD b0 b1)) (pad (mulBaseD a0 b0) (2 * m + 2)))
          (pad (mulBaseD a1 b1) (2 * m + 2))) (3 * m) := by
    have := ws_split s7.mem Z1 (2 * m + 2) (m - 2) (by omega)
    rw [show 2 * m + 2 + (m - 2) = 3 * m by omega] at this
    have lt : 3 * m - (subD (subD (mulBaseD (addD a0 a1) (addD b0 b1))
        (pad (mulBaseD a0 b0) (2 * m + 2))) (pad (mulBaseD a1 b1) (2 * m + 2))).length = m - 2 := by
      simp [subD, mulBaseD, addD, la0, la1, lb0, lb1]; omega
    rw [this, hv7, show ∀ w : List (BitVec 64), pad w (3 * m) = w ++ List.replicate (3 * m - w.length) 0#64
      from fun _ => rfl, lt, ws_zero fun i hi => by
      rw [K7 _ (m - 2) i hi (by omega) (by omega) (by lay [hL.z1Fr]), hZt6 i hi]]
  -- step 8: R[m, 4m) += t, in place
  obtain ⟨sf, h8, wn8, hv8, -, sp8, cs8⟩ := mpn_add_n_u1_window
    (entry3 s7 (ix R (BitVec.ofNat 64 m)) (ix R (BitVec.ofNat 64 m)) Z1 (3 * m)) (3 * m) (4 * m) m R
    (entry3_rcx ..)
    (by simp only [entry3_rsp, entry3_rdi, entry3_rsi, entry3_rdx, sp7]
        constructor <;> lay [hL.z1R, hL.z1Fr, hL.rFr])
    (by rw [entry3_rdi]) (by omega) (by omega)
    (by rw [entry3_rsp, sp7]; lay [hL.rFr])
  simp only [entry3_rdi, entry3_rsi, entry3_rdx, entry3_mem, entry3_rsp, sp7] at wn8 hv8 sp8
  rw [hRm_7, hZ_7] at hv8
  rw [hR_7] at wn8
  refine ⟨s7, sf, h7, h8, sp8, fun R hR => (cs8 R hR).trans ((entry3_cs _ _ _ _ _ R hR).trans
    ((cs7 R hR).trans (entry3_cs _ _ _ _ _ R hR))), ?_,
    back_keep G s6 s7 sf m hm A B SA SB Z1 R E hL sp6 sp7 h7 h8⟩
  rw [wn8, ← hv8, List.take_left' (lw _ _ _),
    List.drop_eq_nil_of_le (by simp [mulBaseD, la0, la1, lb0, lb1]; omega), List.append_nil]

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelBack
