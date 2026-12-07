/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaDrive

@[expose] public section

set_option autoImplicit false

/-!
# One Karatsuba level: calls 1 to 3

Part of the proof of one Karatsuba level over the linked one-limb kernels
(`MpnKaratsubaDrive.KaraRunP`, theorem `MpnKaratsubaLevel.mpn_kara1P_correct`), split at the state
boundaries of the driver for the heartbeat budget and the memory cap of the build-cost guard.

## Main results

* `kara1_front`: the half sums with their carries stored, `z1` into `Z1` and `z0` into `R`,
  with the words, registers and bytes the later calls need.
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelFront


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

/-- **Steps 1 to 4**: the half sums, `z1` into `Z1`, `z0` into `R`. -/
theorem kara1_front (Run : RunT) (F : Nat → Nat) (G : Nat) (s0 : AState)
    (m : Nat) (hm : 2 ≤ m) (hPm : ProdSpecAt Run (F m) m)
    (hPm1 : ProdSpecAt Run (F (m + 1)) (m + 1)) (hF1 : 208 ≤ F m) (hF2 : 208 ≤ F (m + 1)) (hF3 : F m ≤ G)
    (hF4 : F (m + 1) ≤ G) (A B SA SB Z1 R E : BitVec 64)
    (hE : s0.regs "%rsp" = E) (hL : KLayout G E A B SA SB Z1 R m)
    (hz1 : ∀ i, i < 3 * m + 2 → wordsOf s0.mem Z1 i = 0)
    (hzr : ∀ i, i < 4 * m + 2 → wordsOf s0.mem R i = 0) :
    ∃ s1 s2 s3 s4 : AState,
      Halts aMachine MpnAddU1Shipped.addU1Dec 0 (entry3 s0 SA A (ix A (BitVec.ofNat 64 m)) m) s1
      ∧ Halts aMachine MpnAddU1Shipped.addU1Dec 0
          (entry3 (storeAt s1 (ix SA (BitVec.ofNat 64 m))) SB B (ix B (BitVec.ofNat 64 m)) m) s2
      ∧ Run Z1 SA SB (m + 1) (storeAt s2 (ix SB (BitVec.ofNat 64 m))) s3
      ∧ Run R A B m s3 s4
      ∧ s4.regs "%rsp" = E
      ∧ (∀ R ∈ calleeSavedL, s4.regs R = s0.regs R)
      ∧ (ws s4.mem Z1 (2 * m + 2)) = mulBaseD (addD (ws s0.mem A m) (ws s0.mem (ix A (BitVec.ofNat 64 m)) m))
          (addD (ws s0.mem B m) (ws s0.mem (ix B (BitVec.ofNat 64 m)) m))
      ∧ (ws s4.mem R (2 * m)) = mulBaseD (ws s0.mem A m) (ws s0.mem B m)
      ∧ (∀ i, i < 2 * m + 2 → wordsOf s4.mem (ix R (BitVec.ofNat 64 (2 * m))) i = 0)
      ∧ (∀ i, i < m - 2 → wordsOf s4.mem (ix Z1 (BitVec.ofNat 64 (2 * m + 2))) i = 0)
      ∧ (∀ i, i < 2 * m → wordsOf s4.mem A i = wordsOf s0.mem A i)
      ∧ (∀ i, i < 2 * m → wordsOf s4.mem B i = wordsOf s0.mem B i)
      ∧ (∀ x, ¬ InFrG G E x → ¬ InBufs SA SB Z1 R m x → s4.mem x = s0.mem x) := by
  kprep
  have eSAm := toNat_ix SA m (by omega)
  have eSBm := toNat_ix SB m (by omega)
  -- step 1: SA := addD a0 a1
  obtain ⟨s1, h1, -, hv1, hk1, sp1, cs1⟩ := mpn_add_n_u1_window
    (entry3 s0 SA A (ix A (BitVec.ofNat 64 m)) m) m m 0 SA (entry3_rcx ..)
    (by simp only [entry3_rsp, entry3_rdi, entry3_rsi, entry3_rdx, hE]
        constructor <;> lay [hL.saA, hL.saFr, hL.aFr])
    (by rw [entry3_rdi, ix_zero]) (by omega) (by omega) (by rw [entry3_rsp, hE]; lay [hL.saFr])
  simp only [entry3_rdi, entry3_rsi, entry3_rdx, entry3_mem, entry3_rsp, hE] at hv1 hk1 sp1
  -- the store of the carry of `SA`
  set t1 := storeAt s1 (ix SA (BitVec.ofNat 64 m)) with ht1
  have K1 : ∀ (Y : BitVec 64) (k i : Nat), i < k → Y.toNat + 8 * k < 2 ^ 64 →
      (Y.toNat + 8 * k ≤ SA.toNat ∨ SA.toNat + 8 * (m + 1) ≤ Y.toNat) →
      (Y.toNat + 8 * k ≤ E.toNat - 80 ∨ E.toNat ≤ Y.toNat) →
      wordsOf t1.mem Y i = wordsOf s0.mem Y i := by
    intro Y k i hi hY h1 h2
    have ei := toNat_ix Y i (by omega)
    show read64 (write64 s1.mem _ _) _ = _
    rw [read_store_other _ _ _ _ (by omega) (by omega) (by omega)]
    exact hk1 Y k i hi hY (by omega) h2
  have q1 : (ws t1.mem SA (m + 1)) = addD (ws s0.mem A m) (ws s0.mem (ix A (BitVec.ofNat 64 m)) m) := by
    show (ws (write64 s1.mem _ _) SA (m + 1)) = _
    rw [ws_store _ _ _ _ (by omega), hv1]
  have tsp1 : t1.regs "%rsp" = E := sp1
  -- step 2: SB := addD b0 b1
  obtain ⟨s2, h2, -, hv2, hk2, sp2, cs2⟩ := mpn_add_n_u1_window
    (entry3 t1 SB B (ix B (BitVec.ofNat 64 m)) m) m m 0 SB (entry3_rcx ..)
    (by simp only [entry3_rsp, entry3_rdi, entry3_rsi, entry3_rdx, tsp1]
        constructor <;> lay [hL.sbB, hL.sbFr, hL.bFr])
    (by rw [entry3_rdi, ix_zero]) (by omega) (by omega) (by rw [entry3_rsp, tsp1]; lay [hL.sbFr])
  simp only [entry3_rdi, entry3_rsi, entry3_rdx, entry3_mem, entry3_rsp, tsp1] at hv2 hk2 sp2
  have hB1 : (ws t1.mem B m) = (ws s0.mem B m) :=
    ws_congr fun i hi => K1 B m i hi (by omega) (by lay [hL.saB]) (by lay [hL.bFr])
  have hB2 : (ws t1.mem (ix B (BitVec.ofNat 64 m)) m) = (ws s0.mem (ix B (BitVec.ofNat 64 m)) m) :=
    ws_congr fun i hi => K1 _ m i hi (by omega) (by lay [hL.saB]) (by lay [hL.bFr])
  rw [hB1, hB2] at hv2
  set t2 := storeAt s2 (ix SB (BitVec.ofNat 64 m)) with ht2
  have K2 : ∀ (Y : BitVec 64) (k i : Nat), i < k → Y.toNat + 8 * k < 2 ^ 64 →
      (Y.toNat + 8 * k ≤ SB.toNat ∨ SB.toNat + 8 * (m + 1) ≤ Y.toNat) →
      (Y.toNat + 8 * k ≤ E.toNat - 80 ∨ E.toNat ≤ Y.toNat) →
      wordsOf t2.mem Y i = wordsOf t1.mem Y i := by
    intro Y k i hi hY h1 h2
    have ei := toNat_ix Y i (by omega)
    show read64 (write64 s2.mem _ _) _ = _
    rw [read_store_other _ _ _ _ (by omega) (by omega) (by omega)]
    exact hk2 Y k i hi hY (by omega) h2
  have q2 : (ws t2.mem SB (m + 1)) = addD (ws s0.mem B m) (ws s0.mem (ix B (BitVec.ofNat 64 m)) m) := by
    show (ws (write64 s2.mem _ _) SB (m + 1)) = _
    rw [ws_store _ _ _ _ (by omega), hv2]
  have q1' : (ws t2.mem SA (m + 1)) = addD (ws s0.mem A m) (ws s0.mem (ix A (BitVec.ofNat 64 m)) m) := by
    rw [← q1]
    exact ws_congr fun i hi => K2 SA (m + 1) i hi (by omega) (by lay [hL.saSb]) (by lay [hL.saFr])
  have tsp2 : t2.regs "%rsp" = E := sp2
  -- step 3: Z1 := z1, the row basecase of the half sums
  obtain ⟨s3, r3, w3, sp3, cs3, kp3⟩ := hPm1 t2 Z1 SA SB
    (by rw [tsp2]; constructor <;> lay [hL.saZ1, hL.sbZ1, hL.z1Fr, hL.saFr, hL.sbFr])
    (by
      intro i hi
      rw [K2 Z1 (3 * m + 2) i (by omega) z1Fit (by lay [hL.sbZ1]) (by lay [hL.z1Fr]),
        K1 Z1 (3 * m + 2) i (by omega) z1Fit (by lay [hL.saZ1]) (by lay [hL.z1Fr]), hz1 i (by omega)])
  rw [q1', q2] at w3
  rw [tsp2] at kp3 sp3
  have K3 : ∀ (Y : BitVec 64) (k i : Nat), i < k → Y.toNat + 8 * k < 2 ^ 64 →
      (Y.toNat + 8 * k ≤ Z1.toNat ∨ Z1.toNat + 8 * ((m + 1) + (m + 1)) ≤ Y.toNat) →
      (Y.toNat + 8 * k ≤ E.toNat - G ∨ E.toNat ≤ Y.toNat) →
      wordsOf s3.mem Y i = wordsOf t2.mem Y i :=
    fun Y k i hi hY h1 h2 => kept_iv (lo := E.toNat - F (m + 1)) (up := E.toNat) kp3 hi hY h1
      (by omega)
  have hA3 : ∀ i, i < 2 * m → wordsOf s3.mem A i = wordsOf s0.mem A i := by
    intro i hi
    rw [K3 A (2 * m) i hi aFit (by lay [hL.z1A]) (by lay [hL.aFr]),
      K2 A (2 * m) i hi aFit (by lay [hL.sbA]) (by lay [hL.aFr]),
      K1 A (2 * m) i hi aFit (by lay [hL.saA]) (by lay [hL.aFr])]
  have hB3 : ∀ i, i < 2 * m → wordsOf s3.mem B i = wordsOf s0.mem B i := by
    intro i hi
    rw [K3 B (2 * m) i hi bFit (by lay [hL.z1B]) (by lay [hL.bFr]),
      K2 B (2 * m) i hi bFit (by lay [hL.sbB]) (by lay [hL.bFr]),
      K1 B (2 * m) i hi bFit (by lay [hL.saB]) (by lay [hL.bFr])]
  have hR3 : ∀ i, i < 4 * m + 2 → wordsOf s3.mem R i = 0 := by
    intro i hi
    rw [K3 R (4 * m + 2) i hi rFit (by lay [hL.z1R]) (by lay [hL.rFr]),
      K2 R (4 * m + 2) i hi rFit (by lay [hL.sbR]) (by lay [hL.rFr]),
      K1 R (4 * m + 2) i hi rFit (by lay [hL.saR]) (by lay [hL.rFr]), hzr i hi]
  have hZt3 : ∀ i, i < m - 2 → wordsOf s3.mem (ix Z1 (BitVec.ofNat 64 (2 * m + 2))) i = 0 := by
    intro i hi
    rw [K3 _ (m - 2) i hi (by omega) (by omega) (by lay [hL.z1Fr]), wordsOf_ix _ _ _ _ (by omega),
      K2 Z1 (3 * m + 2) _ (by omega) z1Fit (by lay [hL.sbZ1]) (by lay [hL.z1Fr]),
      K1 Z1 (3 * m + 2) _ (by omega) z1Fit (by lay [hL.saZ1]) (by lay [hL.z1Fr]), hz1 _ (by omega)]
  -- step 4: R[0, 2m) := z0
  obtain ⟨s4, r4, w4, sp4, cs4, kp4⟩ := hPm s3 R A B
    (by rw [sp3]; constructor <;> lay [hL.rA, hL.rB, hL.rFr, hL.aFr, hL.bFr])
    (fun i hi => hR3 i (by omega))
  rw [sp3] at kp4 sp4
  have K4 : ∀ (Y : BitVec 64) (k i : Nat), i < k → Y.toNat + 8 * k < 2 ^ 64 →
      (Y.toNat + 8 * k ≤ R.toNat ∨ R.toNat + 8 * (m + m) ≤ Y.toNat) →
      (Y.toNat + 8 * k ≤ E.toNat - G ∨ E.toNat ≤ Y.toNat) →
      wordsOf s4.mem Y i = wordsOf s3.mem Y i :=
    fun Y k i hi hY h1 h2 => kept_iv (lo := E.toNat - F m) (up := E.toNat) kp4 hi hY h1
      (by omega)
  have hA0 : (ws s3.mem A m) = (ws s0.mem A m) := ws_congr fun i hi => hA3 i (by omega)
  have hB0 : (ws s3.mem B m) = (ws s0.mem B m) := ws_congr fun i hi => hB3 i (by omega)
  rw [hA0, hB0] at w4
  have e22 : (m + 1) + (m + 1) = 2 * m + 2 := by omega
  rw [e22] at w3
  have emm : m + m = 2 * m := by omega
  rw [emm] at w4
  have bk : ∀ x, ¬ InFrG G E x → ¬ InBufs SA SB Z1 R m x → s4.mem x = s0.mem x := by
    intro x hf hb
    simp only [InBufs, InIv, InFrG] at hb hf
    have k4 : s4.mem x = s3.mem x :=
      kp4 x (fun h => hf ⟨by omega, h.2⟩) (by simp only [InIv]; omega)
    have k3 : s3.mem x = t2.mem x :=
      kp3 x (fun h => hf ⟨by omega, h.2⟩) (by simp only [InIv]; omega)
    have k2s : t2.mem x = s2.mem x :=
      store_bkeep s2.mem _ _ (by omega) x (by simp only [InIv]; omega)
    have k2 := add1_bkeep _ s2 m (entry3_rcx ..)
      (by simp only [entry3_rsp, entry3_rdi, entry3_rsi, entry3_rdx, tsp1]
          constructor <;> lay [hL.sbB, hL.sbFr, hL.bFr]) h2 x
      (by rw [entry3_rsp, tsp1]; exact fun h => hf ⟨by simp only [InFrT] at h; omega, h.2⟩) (by rw [entry3_rdi]; simp only [InIv]; omega)
    have k1s : t1.mem x = s1.mem x :=
      store_bkeep s1.mem _ _ (by omega) x (by simp only [InIv]; omega)
    have k1 := add1_bkeep _ s1 m (entry3_rcx ..)
      (by simp only [entry3_rsp, entry3_rdi, entry3_rsi, entry3_rdx, hE]
          constructor <;> lay [hL.saA, hL.saFr, hL.aFr]) h1 x
      (by rw [entry3_rsp, hE]; exact fun h => hf ⟨by simp only [InFrT] at h; omega, h.2⟩) (by rw [entry3_rdi]; simp only [InIv]; omega)
    exact k4.trans (k3.trans (k2s.trans (k2.trans (k1s.trans k1))))
  refine ⟨s1, s2, s3, s4, h1, h2, r3, r4, sp4, fun R hR => (cs4 R hR).trans ((cs3 R hR).trans
    ((cs2 R hR).trans ((entry3_cs _ _ _ _ _ R hR).trans ((cs1 R hR).trans
      (entry3_cs _ _ _ _ _ R hR))))), ?_, w4, ?_, ?_, ?_, ?_, bk⟩
  · rw [← w3]
    exact ws_congr fun i hi => K4 Z1 (2 * m + 2) i hi (by omega) (by lay [hL.z1R]) (by lay [hL.z1Fr])
  · intro i hi
    rw [K4 _ (2 * m + 2) i hi (by omega) (by omega) (by lay [hL.rFr]), wordsOf_ix _ _ _ _ (by omega),
      hR3 _ (by omega)]
  · intro i hi
    rw [K4 _ (m - 2) i hi (by omega) (by lay [hL.z1R]) (by lay [hL.z1Fr]), hZt3 i hi]
  · intro i hi
    rw [K4 A (2 * m) i hi aFit (by lay [hL.rA]) (by lay [hL.aFr]), hA3 i hi]
  · intro i hi
    rw [K4 B (2 * m) i hi bFit (by lay [hL.rB]) (by lay [hL.bFr]), hB3 i hi]

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaLevelFront
