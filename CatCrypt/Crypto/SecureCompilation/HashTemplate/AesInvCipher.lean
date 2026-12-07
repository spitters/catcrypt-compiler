/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.AesCipher
public import CatCrypt.Crypto.SecureCompilation.HashTemplate.AesInvBitslice

/-!
# The bitsliced AES inverse cipher as a constant-time `jasminDialect` template

AES decryption (FIPS 197, §5.3) under a key of `nk` words, for every `nk > 0` and in
particular AES-128, AES-192 and AES-256 (`nk = 4, 6, 8`), on `w` blocks at once, as a
straight-line program of `jasminDialect` on `w`-bit words generated through the compiler of
`HashTemplate.StraightLine`.

The layout is that of `HashTemplate.AesCipher`: the input array holds the 128 planes of the
ciphertext blocks and then the `32 nk` planes of the keys. The program computes the key schedule
of `HashTemplate.AesKeySchedule` once on the key planes, then the `AddRoundKey` of round key
`nk + 6`, the `nk + 5` rounds of the inverse cipher of `HashTemplate.AesInvBitslice` at the round
keys `nk + 5, …, 1` and the final round at round key `0`, and stores the 128 planes of the
plaintexts by register index into the output array, which it does not read. It has no branch and
no memory access at an index that depends on its inputs.

## Main definitions

* `aesInvRoundStepB`: a round of the inverse cipher appended to the cipher under construction.
* `aesDecB`: the let-list of the inverse cipher and the words of the plaintext planes.
* `aesDecBody`: the program.

## Main results

* `aesDecB_spec`: in each lane, the plaintext words hold the planes of `AES.decrypt`.
* `aesDecBody_value`: the program returns, in every lane, the planes of
  `AES.decrypt nk key block` at that lane's key and block, whatever the contents of the output
  array; `aesDecBody_value_aes128`, `_aes192`, `_aes256` at `nk = 4, 6, 8`.
* `aesDecBody_events`: the program emits the same events at every two valuations, at leakage
  parameters with no variable-time operation.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.Primitives
open CatCrypt.Crypto.SecureCompilation.Algebraic.ModArithLimbTemplate (LeakFixed)
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel)
open Ctxt (Var Valuation)

variable {w : Nat}

/-! ## 1. The inverse cipher on planes -/

/-- A round of the inverse cipher appended to the cipher under construction, at the round-key
    words `kw`. -/
def aesInvRoundStepB (final : Bool) (kw : Nat → Nat) (a : AesEncSt w) : AesEncSt w :=
  ⟨aesInvRoundB final a.sw kw a.st, fun p => a.st.next + aesInvRoundOff final + p⟩

/-- **The bitsliced inverse cipher on planes** for a key of `nk` words: the key expansion, the
    `AddRoundKey` of round key `nk + 6`, the `nk + 5` rounds at the round keys `nk + 5, …, 1`
    and the final round at round key `0`. -/
def aesDecB (w nk : Nat) : AesEncSt w :=
  let ks := aesEncKs w nk
  aesInvRoundStepB true (fun q => ks.kx q)
    (Fin.foldl (nk + 5) (fun a (r : Fin (nk + 5)) =>
        aesInvRoundStepB false (fun q => ks.kx (128 * (nk + 5 - r.val) + q)) a)
      (aesArkB (fun q => ks.kx (128 * (nk + 6) + q)) ks.st))

/-! ## 2. The inverse cipher on planes in each lane -/

/-- A round of the inverse cipher keeps the invariant. -/
theorem aesInvRoundStepB_inv {N : Nat} {ρ : Nat → BitVec w} {l : Nat} (hl : l < w)
    (final : Bool) (kw : Nat → Nat) {s0 : LetSt w} {v : Vector UInt8 16} {a : AesEncSt w}
    (hs0 : s0.Good N) (hQ : AesEncInv N ρ l s0 v a) (K : AES128.State)
    (hkw : ∀ p < 128, AesHolds N ρ l s0 (kw p) ((aesSb K (p / 8)).toBitVec.getLsbD (p % 8))) :
    AesEncInv N ρ l s0 (Vector.ofFn (aesInvRoundSpec final v.get K))
      (aesInvRoundStepB final kw a) := by
  obtain ⟨hg, hE, hsw⟩ := hQ
  obtain ⟨hg2, hE2, h⟩ := aesInvRoundB_spec hl final a.sw kw v.get K hg hsw
    fun p hp => (hkw p hp).ext hs0 hg hE
  refine ⟨hg2, hE.trans hE2, fun p hp => ?_⟩
  rw [aes_vector_get_ofFn]
  exact h p hp

/-- **The bitsliced inverse cipher on planes in each lane**: lane `l` of the plaintext words
    holds the planes of `AES.decrypt nk` at the key and the block of lane `l`. -/
theorem aesDecB_spec {ρ : Nat → BitVec w} {l : Nat} (hl : l < w) (nk : Nat) (hnk : 0 < nk) :
    (aesDecB w nk).st.Good (aesEncN nk) ∧ ∀ p < 128,
      AesHolds (aesEncN nk) ρ l (aesDecB w nk).st ((aesDecB w nk).sw p)
        ((aesSb (AES.decrypt nk (aesKeyAt ρ l nk) (aesUnpack ρ 0 l)) (p / 8)).toBitVec.getLsbD
          (p % 8)) := by
  have hge : LetSt.Good (aesEncN nk) (⟨aesEncN nk, []⟩ : LetSt w) := rfl
  have hg0 : (aesKs0 w nk).st.Good (aesEncN nk) := LetSt.push_good _ hge
  have hones : AesHolds (aesEncN nk) ρ l (aesKs0 w nk).st (aesEncN nk) true := by
    refine ⟨by simp [aesKs0, LetSt.push], ?_⟩
    unfold aesLane aesKs0
    rw [LetSt.push_val _ hge]
    simp [WExp.eval, hl]
  have hkey : ∀ y (hy : y < 4 * nk), ∀ b < 8, AesHolds (aesEncN nk) ρ l (aesKs0 w nk).st
      ((aesKs0 w nk).kx (8 * y + b)) ((aesKeyAt ρ l nk ⟨y, hy⟩).toBitVec.getLsbD b) := by
    intro y hy b hb
    change AesHolds _ ρ l _ (128 + (8 * y + b)) ((aesByteAt ρ 128 l y).toBitVec.getLsbD b)
    rw [aesByteAt_getLsbD _ _ _ _ _ hb, ← Nat.add_assoc]
    exact aesHolds_input ρ l hg0 _ (by unfold aesEncN; omega)
  obtain ⟨hgK, hEK, -, hK⟩ := aesKsRun_spec hl nk (aesEncN nk) hnk (aesKeyAt ρ l nk)
    (aesKs0 w nk) hg0 hones hkey
  have hrk : ∀ r (hr : r < nk + 7), ∀ p < 128, AesHolds (aesEncN nk) ρ l (aesEncKs w nk).st
      ((aesEncKs w nk).kx (128 * r + p))
      ((aesSb (AES.roundKey (AES.keyExpansionVec nk (aesKeyAt ρ l nk)).get ⟨r, hr⟩) (p / 8)
        ).toBitVec.getLsbD (p % 8)) := by
    intro r hr p hp
    have h := hK (16 * r + p / 8) (by omega) (p % 8) (by omega)
    rw [show 8 * (16 * r + p / 8) + p % 8 = 128 * r + p by omega] at h
    simpa [aesSb, show p / 8 < 16 by omega, AES.roundKey, AES.keyExpansion, aesEncKs] using h
  have hblk : ∀ p < 128, AesHolds (aesEncN nk) ρ l (aesEncKs w nk).st p
      ((aesSb (aesUnpack ρ 0 l) (p / 8)).toBitVec.getLsbD (p % 8)) := by
    intro p hp
    have h := aesHolds_input ρ l hgK p (by unfold aesEncN; omega)
    simpa [aesSb, show p / 8 < 16 by omega, aesUnpack,
      aesByteAt_getLsbD _ _ _ _ _ (show p % 8 < 8 by omega),
      show 8 * (p / 8) + p % 8 = p by omega, aesEncKs] using h
  unfold AES.decrypt AES.decryptVec aesDecB
  dsimp only
  refine (fun h => ⟨h.1, h.2.2⟩) (aesInvRoundStepB_inv hl true _ (s0 := (aesEncKs w nk).st) hgK
    ?_ _ fun p hp => by simpa using hrk 0 (by omega) p hp)
  apply aes_fin_foldl_inv2 (fun _ v a => AesEncInv (aesEncN nk) ρ l (aesEncKs w nk).st v a)
  · exact aesArkB_inv hl _ hgK _ _ hblk (hrk (nk + 6) (by omega))
  · intro r v a hQ
    exact aesInvRoundStepB_inv hl false _ hgK hQ _ (hrk (nk + 5 - r.val) (by omega))

/-! ## 3. The program -/

/-- The let-bound word expressions of the inverse cipher, binding the words from
    `aesEncN nk`. -/
def aesDecLets (w nk : Nat) : List (WExp w) := (aesDecB w nk).st.rev.reverse

/-- The stores of the plaintext planes: the word of plane `p` at the index `p`. -/
def aesDecStores (w nk : Nat) : List (Nat × Nat) :=
  (List.range 128).map fun p => (p, (aesDecB w nk).sw p)

/-- **The bitsliced AES inverse cipher as a `jasminDialect` program** for a key of `nk` words:
    the loads of the input array as the words numbered `0, …, aesEncN nk - 1`, the compiled
    let-list of the inverse cipher, and the stores of the 128 plaintext planes into the output
    array at register indices. -/
def aesDecBody (w nk : Nat) : Com jasminDialect (aesEncCtxt w nk) (.stackArr w 128) :=
  genLoad Var.here 0 fun ρ0 v0 =>
  genLoads (List.range' 1 (aesEncN nk - 1)) (ρ0 _ .here) 1 (fun _ => v0) fun ρ1 env1 =>
  genLetsR (aesDecLets w nk) (aesEncN nk) env1 fun ρ2 env2 =>
  genStoresIdx (aesDecStores w nk) (ρ2 _ (ρ1 _ (ρ0 _ (.there .here)))) env2

/-! ## 4. Values and events -/

/-- **The value of the bitsliced AES inverse cipher**: at the input array `S` of the ciphertext
    planes and the key planes and any contents `O` of the output array, the program returns the
    planes of `AES.decrypt nk` of each of the `w` blocks under the key of its lane. -/
theorem aesDecBody_value (w nk : Nat) (hnk : 0 < nk) (hN : aesEncN nk ≤ 2 ^ 64)
    (S : Fin (aesEncN nk) → BitVec w) (O : Fin 128 → BitVec w) :
    (aesDecBody w nk).denote (.cons S (.cons O .nil)) =
      aesPack w fun j =>
        AES.decrypt nk (aesKeyAt (stackGet S) j nk) (aesUnpack (stackGet S) 0 j) := by
  have hL : ∀ q ∈ aesDecStores w nk, q.1 < 2 ^ 64 := by
    intro q hq
    simp only [aesDecStores, List.mem_map, List.mem_range] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    simp only
    omega
  unfold aesDecBody
  refine genLoad_denote _ 0 _ _ S rfl _ fun ρ0 V0 v0 hρ0 hv0 => ?_
  refine genLoads_denote _ _ 1 _ _ V0 S (hρ0 _ _) (fun _ => stackGet S (BitVec.ofNat 64 0).toNat)
    (fun _ => hv0) _ fun ρ1 V1 env1 hρ1 henv1 => ?_
  refine genLetsR_denote _ _ env1 _ V1 _ henv1 _ fun ρ2 V2 env2 hρ2 henv2 => ?_
  refine (genStoresIdx_denote _ (ρ2 _ (ρ1 _ (ρ0 _ (.there .here)))) env2 V2 O
    ((hρ2 _ _).trans ((hρ1 _ _).trans (hρ0 _ _))) _ henv2 hL).trans ?_
  rw [aesDecStores, aesStoresMap_foldl]
  set ρ := loadVals S (fun _ => stackGet S (BitVec.ofNat 64 0).toNat) 1
    (List.range' 1 (aesEncN nk - 1)) with hρdef
  have hagree : ∀ i < aesEncN nk, ρ i = stackGet S i := by
    intro i hi
    rw [hρdef, loadVals_apply]
    by_cases h0 : i = 0
    · subst h0
      rw [ite_eq_right (by omega)]
      simp
    · rw [ite_eq_left (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_range', show 1 + 1 * (i - 1) = i by omega, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
  have hbyte : ∀ off j k, off + 8 * k + 8 ≤ aesEncN nk →
      aesByteAt ρ off j k = aesByteAt (stackGet S) off j k := by
    intro off j k hk
    simp only [aesByteAt]
    exact congrArg UInt8.ofBitVec
      (aesLanes_congr 8 _ _ fun b hb => by rw [hagree _ (by omega)])
  have hun : ∀ j, aesUnpack ρ 0 j = aesUnpack (stackGet S) 0 j := by
    intro j
    funext k
    exact hbyte 0 j k.val (by unfold aesEncN; omega)
  have hkey : ∀ j, aesKeyAt ρ j nk = aesKeyAt (stackGet S) j nk := by
    intro j
    funext k
    exact hbyte 128 j k.val (by unfold aesEncN; omega)
  funext p
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := ((aesDecB_spec (ρ := ρ) hj nk hnk).2 p.val p.isLt).2
  unfold aesLane LetSt.val at h
  rw [aesPack, aesLanes_getLsbD _ _ _ hj, ← hun j, ← hkey j]
  rw [aesDecLets] at *
  simpa [aesSb, show p.val / 8 < 16 by omega] using h

/-- **The value of the bitsliced AES-128 inverse cipher**: in every lane, the planes of
    `AES.aes128_decrypt` at that lane's key and block. -/
theorem aesDecBody_value_aes128 (w : Nat) (S : Fin (aesEncN 4) → BitVec w)
    (O : Fin 128 → BitVec w) :
    (aesDecBody w 4).denote (.cons S (.cons O .nil)) =
      aesPack w fun j =>
        AES.aes128_decrypt (aesKeyAt (stackGet S) j 4) (aesUnpack (stackGet S) 0 j) :=
  aesDecBody_value w 4 (by decide) (by simp [aesEncN]) S O

/-- **The value of the bitsliced AES-192 inverse cipher**: in every lane, the planes of
    `AES.aes192_decrypt` at that lane's key and block. -/
theorem aesDecBody_value_aes192 (w : Nat) (S : Fin (aesEncN 6) → BitVec w)
    (O : Fin 128 → BitVec w) :
    (aesDecBody w 6).denote (.cons S (.cons O .nil)) =
      aesPack w fun j =>
        AES.aes192_decrypt (aesKeyAt (stackGet S) j 6) (aesUnpack (stackGet S) 0 j) :=
  aesDecBody_value w 6 (by decide) (by simp [aesEncN]) S O

/-- **The value of the bitsliced AES-256 inverse cipher**: in every lane, the planes of
    `AES.aes256_decrypt` at that lane's key and block. -/
theorem aesDecBody_value_aes256 (w : Nat) (S : Fin (aesEncN 8) → BitVec w)
    (O : Fin 128 → BitVec w) :
    (aesDecBody w 8).denote (.cons S (.cons O .nil)) =
      aesPack w fun j =>
        AES.aes256_decrypt (aesKeyAt (stackGet S) j 8) (aesUnpack (stackGet S) 0 j) :=
  aesDecBody_value w 8 (by decide) (by simp [aesEncN]) S O

/-- **The events of the bitsliced AES inverse cipher are fixed**: at leakage parameters with no
    variable-time operation, the program emits the same events at every two valuations. -/
theorem aesDecBody_events (Pj : JLeakParams) (hV : ∀ op, Pj.opVT op = none) (w nk : Nat) :
    LeakFixed (jLeakModel Pj) (aesDecBody w nk) := by
  unfold aesDecBody
  exact genLoad_fixed Pj hV _ _ _ fun _ _ => genLoads_fixed Pj hV _ _ _ _ _ fun _ _ =>
    genLetsR_fixed Pj hV _ _ _ _ fun _ _ => genStoresIdx_fixed Pj hV _ _ _

end CatCrypt.Crypto.SecureCompilation.HashTemplate
