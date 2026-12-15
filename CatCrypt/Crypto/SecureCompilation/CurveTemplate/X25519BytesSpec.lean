/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Bytes
public import CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Spec

/-!
# The X25519 kernel on bytes computes the X25519 function of RFC 7748

The kernel `x25519BytesBody` of `CurveTemplate.X25519Bytes` at `p = 2 ^ 255 - 19` and the
constant `121665`, on the secret key and the u-coordinate given as arrays of `32` words with one
byte per word (`bytesArr`), returns the bytes of `Spec.x25519_spec sk pk`, for every field record
whose encoding of an element is the four canonical 64-bit limbs of its value.

The byte passes of the kernel are read as a carry chain over natural numbers (`chainN`): a byte
step adds the carry to the masked byte, keeps the masked low bits as the digit and shifts the
rest out as the next carry. On the u-coordinate the chain from the carry `19` gives bit `255` of
`u + 19` for the masked `u`, and the chain from `19` times that bit gives the masked value
reduced once by `p`; on the secret key the carry stays `0` and the digits are the clamped bytes.

## Main definitions

* `bytesArr`: 32 bytes as an array of 32 words, one byte per word.
* `byteAt`: byte `i` of 32 bytes as a number.
* `chainN`: the carry and the digit sum of a byte pass over natural numbers.

## Main results

* `limbW_eq`, `limbsW_four`: the word functions of the byte passes are the chain `chainN`.
* `pkLimbsW_bytesArr`: the packed limbs of the u-coordinate bytes are the four limbs of the
  value of `Spec.decodeUCoord pk`.
* `keyW_bytesArr`: the scalar words are the limbs of the clamped secret key.
* `outW_limbsN`: the output bytes of the limbs of `u.val` are the bytes of
  `Spec.encodeUCoord u`.
* `x25519BytesBody_spec`: the kernel returns the bytes of `Spec.x25519_spec sk pk`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519BytesSpec

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt
open CatCrypt.Crypto.SecureCompilation.VIR.FieldDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.MultiBlockLowering
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont (limbsN Rn)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbs
open CatCrypt.Crypto.SecureCompilation.VIR.EllipticCurveDialect.JacLower (eAdd eSub eMul eSq)
open CatCrypt.Crypto.SecureCompilation.CurveTemplate.MontLadder
open CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Bytes
open CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Spec
open CatCrypt.Crypto.KeyAgreement.X25519
open CatCrypt.Crypto.ECC

/-! ## 1. Bytes as words -/

/-- 32 bytes as an array of 32 words, one byte per word. -/
def bytesArr (b : Spec.X25519Word) : Fin 32 → BitVec 64 := fun i => BitVec.ofNat 64 b[i].toNat

/-- Byte `i` of 32 bytes as a number, `0` past the last byte. -/
def byteAt (b : Spec.X25519Word) (i : Nat) : Nat := if h : i < 32 then b[i].toNat else 0

/-- A byte is below `256`. -/
theorem byteAt_lt (b : Spec.X25519Word) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  split
  · exact UInt8.toNat_lt _
  · omega

/-- The word read at index `i < 32` of the array of bytes is byte `i`. -/
theorem stackGet_bytesArr (b : Spec.X25519Word) (i : Nat) (hi : i < 32) :
    stackGet (bytesArr b) (BitVec.ofNat 64 i).toNat = BitVec.ofNat 64 (byteAt b i) := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp [stackGet, bytesArr, byteAt, hi, Nat.mod_eq_of_lt hi]

/-! ## 2. Byte passes as a carry chain -/

/-- The carry and the digit sum of `cnt` byte steps from byte `i` at the carry `c`, over the
    bytes `x` with the masks `mk`: a step forms `s = (x i &&& mk i) + c`, passes the carry
    `s / 2 ^ flagShift i` on and adds the digit `s &&& mk i` at bit `8 (i % 8)`. -/
def chainN (mk x : Nat → Nat) : (cnt i c : Nat) → Nat × Nat
  | 0, _, c => (c, 0)
  | cnt + 1, i, c =>
    ((chainN mk x cnt (i + 1) (((x i &&& mk i) + c) / 2 ^ flagShift i)).1,
      (((x i &&& mk i) + c) &&& mk i) * 2 ^ (8 * (i % 8))
        + (chainN mk x cnt (i + 1) (((x i &&& mk i) + c) / 2 ^ flagShift i)).2)

/-- The shift of the carry is at least `7`. -/
theorem flagShift_ge (i : Nat) : 7 ≤ flagShift i ∧ flagShift i ≤ 8 := by
  unfold flagShift
  split <;> omega

/-- The carries of a chain over bytes from a carry below `256` stay below `256`. -/
theorem chainN_fst_lt (mk x : Nat → Nat) (hx : ∀ k, x k < 256) (hmk : ∀ k, mk k < 256) :
    ∀ (cnt i c : Nat), c < 256 → (chainN mk x cnt i c).1 < 256
  | 0, _, _, hc => hc
  | cnt + 1, i, c, hc => by
    refine chainN_fst_lt mk x hx hmk cnt (i + 1) _ ?_
    have h1 : x i &&& mk i ≤ mk i := Nat.and_le_right
    have h2 := hmk i
    have h3 := (flagShift_ge i).1
    have h4 : 2 ^ 7 ≤ 2 ^ flagShift i := Nat.pow_le_pow_right (by norm_num) h3
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    omega

/-- **One byte step on words** is one step of the chain. -/
theorem byteW_eq {M : Nat} (mk : Nat → Nat) (A : Fin M → BitVec 64) (x : Nat → Nat) (i : Nat)
    (hA : stackGet A (BitVec.ofNat 64 i).toNat = BitVec.ofNat 64 (x i)) (hx : x i < 256)
    (hmk : mk i < 256) (C Acc : BitVec 64) (hC : C.toNat < 256) :
    byteW mk A i (C, Acc)
      = (BitVec.ofNat 64 (((x i &&& mk i) + C.toNat) / 2 ^ flagShift i),
        Acc + BitVec.ofNat 64 ((((x i &&& mk i) + C.toNat) &&& mk i) * 2 ^ (8 * (i % 8)))) := by
  have hand : x i &&& mk i ≤ mk i := Nat.and_le_right
  have hs : (x i &&& mk i) + C.toNat < 2 ^ 64 := by omega
  have hf := flagShift_ge i
  have e1 : shiftMask 64 (BitVec.ofNat 64 (flagShift i)).toNat = flagShift i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact shiftMask_of_lt (by omega)
  have e2 : shiftMask 64 (BitVec.ofNat 64 (8 * (i % 8))).toNat = 8 * (i % 8) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact shiftMask_of_lt (by omega)
  have ex : (BitVec.ofNat 64 (x i) &&& BitVec.ofNat 64 (mk i)) + C
      = BitVec.ofNat 64 ((x i &&& mk i) + C.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show mk i < 2 ^ 64 by omega)]
  unfold byteW
  rw [hA]
  simp only [JasminBinOp.apply, e1, e2, ex]
  refine Prod.ext (BitVec.eq_of_toNat_eq ?_) (congrArg (Acc + ·) (BitVec.eq_of_toNat_eq ?_))
  · rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hs)]
  · rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (show mk i < 2 ^ 64 by omega),
      Nat.shiftLeft_eq]

/-- **A byte pass on words** is the chain `chainN`. -/
theorem limbW_eq {M : Nat} (mk : Nat → Nat) (A : Fin M → BitVec 64) (x : Nat → Nat)
    (hA : ∀ k, k < 32 → stackGet A (BitVec.ofNat 64 k).toNat = BitVec.ofNat 64 (x k))
    (hx : ∀ k, x k < 256) (hmk : ∀ k, mk k < 256) :
    ∀ (cnt i : Nat) (C Acc : BitVec 64), i + cnt ≤ 32 → C.toNat < 256 →
      limbW mk A cnt i (C, Acc)
        = (BitVec.ofNat 64 (chainN mk x cnt i C.toNat).1,
          Acc + BitVec.ofNat 64 (chainN mk x cnt i C.toNat).2)
  | 0, _, C, Acc, _, _ => by
    simp [limbW, chainN]
  | cnt + 1, i, C, Acc, hic, hC => by
    have hc' : (((x i &&& mk i) + C.toNat) / 2 ^ flagShift i) < 256 := by
      have := chainN_fst_lt mk x hx hmk 1 i C.toNat hC
      simpa [chainN] using this
    have hc'' : (BitVec.ofNat 64 (((x i &&& mk i) + C.toNat) / 2 ^ flagShift i)).toNat
        = ((x i &&& mk i) + C.toNat) / 2 ^ flagShift i := by
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    rw [limbW, byteW_eq mk A x i (hA i (by omega)) (hx i) (hmk i) C Acc hC,
      limbW_eq mk A x hA hx hmk cnt (i + 1) _ _ (by omega) (hc''.symm ▸ hc'), hc'']
    simp only [chainN]
    rw [BitVec.ofNat_add, BitVec.add_assoc]

/-- **The four limbs of a pass** are four chains of eight bytes, each started at the carry of
    the previous one. -/
theorem limbsW_four {M : Nat} (mk ai : Nat → Nat) (A : Fin M → BitVec 64) (x : Nat → Nat)
    (hA : ∀ k, k < 32 → stackGet A (BitVec.ofNat 64 k).toNat = BitVec.ofNat 64 (x k))
    (hx : ∀ k, x k < 256) (hmk : ∀ k, mk k < 256) (C : BitVec 64) (hC : C.toNat < 256) :
    limbsW mk ai A 4 0 C
      = (BitVec.ofNat 64 (chainN mk x 8 24 (chainN mk x 8 16 (chainN mk x 8 8
            (chainN mk x 8 0 C.toNat).1).1).1).1,
        .cons (BitVec.ofNat 64 (ai 0) + BitVec.ofNat 64 (chainN mk x 8 0 C.toNat).2)
        (.cons (BitVec.ofNat 64 (ai 1) + BitVec.ofNat 64 (chainN mk x 8 8
            (chainN mk x 8 0 C.toNat).1).2)
        (.cons (BitVec.ofNat 64 (ai 2) + BitVec.ofNat 64 (chainN mk x 8 16 (chainN mk x 8 8
            (chainN mk x 8 0 C.toNat).1).1).2)
        (.cons (BitVec.ofNat 64 (ai 3) + BitVec.ofNat 64 (chainN mk x 8 24 (chainN mk x 8 16
            (chainN mk x 8 8 (chainN mk x 8 0 C.toNat).1).1).1).2) .nil)))) := by
  have t : ∀ n, n < 256 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have b0 := chainN_fst_lt mk x hx hmk 8 0 _ hC
  have b1 := chainN_fst_lt mk x hx hmk 8 8 _ b0
  have b2 := chainN_fst_lt mk x hx hmk 8 16 _ b1
  simp only [limbsW, Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd]
  rw [limbW_eq mk A x hA hx hmk 8 0 C _ (by norm_num) hC]
  rw [limbW_eq mk A x hA hx hmk 8 8 _ _ (by norm_num) (by rw [t _ b0]; exact b0), t _ b0]
  rw [limbW_eq mk A x hA hx hmk 8 16 _ _ (by norm_num) (by rw [t _ b1]; exact b1), t _ b1]
  rw [limbW_eq mk A x hA hx hmk 8 24 _ _ (by norm_num) (by rw [t _ b2]; exact b2), t _ b2]

/-! ## 3. The u-coordinate -/

/-- The u-coordinate masks keep the low `flagShift i` bits. -/
theorem uMask_lt (k : Nat) : uMask k < 256 := by
  unfold uMask
  split <;> omega

/-- The packed limb `j` in bytes. -/
theorem packLimb_eq_byteAt (b : Spec.X25519Word) (j : Fin 4) :
    packLimb b j = byteAt b (8 * j) + 2 ^ 8 * (byteAt b (8 * j + 1)
      + 2 ^ 8 * (byteAt b (8 * j + 2)
      + 2 ^ 8 * (byteAt b (8 * j + 3) + 2 ^ 8 * (byteAt b (8 * j + 4)
      + 2 ^ 8 * (byteAt b (8 * j + 5) + 2 ^ 8 * (byteAt b (8 * j + 6)
      + 2 ^ 8 * byteAt b (8 * j + 7))))))) := by
  fin_cases j <;> simp [packLimb, Fin.sum_univ_eight, byteAt] <;> ring

/-- **The u-coordinate chain on a limb below the last**: the digits and the carry out are the
    carry in plus the packed limb. -/
theorem chainU_low (pk : Spec.X25519Word) (c : Nat) (j : Nat) (hj : j < 3) :
    (chainN uMask (byteAt pk) 8 (8 * j) c).2 + 2 ^ 64 * (chainN uMask (byteAt pk) 8 (8 * j) c).1
      = c + packLimb pk ⟨j, by omega⟩ ∧ (chainN uMask (byteAt pk) 8 (8 * j) c).2 < 2 ^ 64 := by
  have l255 : ∀ n : Nat, n &&& 255 = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
  have h0 := byteAt_lt pk (8 * j)
  have h1 := byteAt_lt pk (8 * j + 1)
  have h2 := byteAt_lt pk (8 * j + 2)
  have h3 := byteAt_lt pk (8 * j + 3)
  have h4 := byteAt_lt pk (8 * j + 4)
  have h5 := byteAt_lt pk (8 * j + 5)
  have h6 := byteAt_lt pk (8 * j + 6)
  have h7 := byteAt_lt pk (8 * j + 7)
  rw [packLimb_eq_byteAt]
  interval_cases j <;> simp only [chainN, uMask, flagShift, Nat.reduceMul, Nat.reduceAdd,
    Nat.reduceMod] at * <;> norm_num [l255] <;> omega

/-- **The u-coordinate chain on the last limb**: bit `7` of byte `31` is masked and the carry
    out is bit `255`. -/
theorem chainU_last (pk : Spec.X25519Word) (c : Nat) :
    (chainN uMask (byteAt pk) 8 24 c).2 + 2 ^ 63 * (chainN uMask (byteAt pk) 8 24 c).1
      = c + packLimb pk 3 % 2 ^ 63 ∧ (chainN uMask (byteAt pk) 8 24 c).2 < 2 ^ 63 := by
  have l255 : ∀ n : Nat, n &&& 255 = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
  have l127 : ∀ n : Nat, n &&& 127 = n % 128 := fun n => Nat.and_two_pow_sub_one_eq_mod n 7
  have h0 := byteAt_lt pk 24
  have h1 := byteAt_lt pk 25
  have h2 := byteAt_lt pk 26
  have h3 := byteAt_lt pk 27
  have h4 := byteAt_lt pk 28
  have h5 := byteAt_lt pk 29
  have h6 := byteAt_lt pk 30
  have h7 := byteAt_lt pk 31
  rw [packLimb_eq_byteAt]
  simp only [chainN, uMask, flagShift, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod]
  norm_num [l255, l127]
  omega

/-- **The packed limbs of the u-coordinate bytes** are the four limbs of the value of the
    decoded u-coordinate. -/
theorem pkLimbsW_bytesArr (pk : Spec.X25519Word) :
    pkLimbsW (bytesArr pk) = limbsN 4 (Spec.decodeUCoord pk).val := by
  have hA := stackGet_bytesArr pk
  have hx := byteAt_lt pk
  have hum := natOfLeBytes_mod_two_pow_255 pk
  have hP0 := packLimb_lt pk 0
  have hP1 := packLimb_lt pk 1
  have hP2 := packLimb_lt pk 2
  have hP3 := packLimb_lt pk 3
  have hp : curve25519Prime = 2 ^ 255 - 19 := rfl
  -- the comparison pass from the carry `19`
  have hF := limbsW_four uMask (fun _ => 0) (bytesArr pk) (byteAt pk) hA hx uMask_lt
    (BitVec.ofNat 64 19) (by decide)
  rw [show (BitVec.ofNat 64 19).toNat = 19 from rfl] at hF
  set r0 := chainN uMask (byteAt pk) 8 0 19 with hr0
  set r1 := chainN uMask (byteAt pk) 8 8 r0.1 with hr1
  set r2 := chainN uMask (byteAt pk) 8 16 r1.1 with hr2
  set r3 := chainN uMask (byteAt pk) 8 24 r2.1 with hr3
  have e0 : r0.2 + 2 ^ 64 * r0.1 = 19 + packLimb pk 0 ∧ r0.2 < 2 ^ 64 :=
    chainU_low pk 19 0 (by omega)
  have e1 : r1.2 + 2 ^ 64 * r1.1 = r0.1 + packLimb pk 1 ∧ r1.2 < 2 ^ 64 :=
    chainU_low pk r0.1 1 (by omega)
  have e2 : r2.2 + 2 ^ 64 * r2.1 = r1.1 + packLimb pk 2 ∧ r2.2 < 2 ^ 64 :=
    chainU_low pk r1.1 2 (by omega)
  have e3 : r3.2 + 2 ^ 63 * r3.1 = r2.1 + packLimb pk 3 % 2 ^ 63 ∧ r3.2 < 2 ^ 63 :=
    chainU_last pk r2.1
  have hflag : flagW (bytesArr pk) = BitVec.ofNat 64 r3.1 := by
    unfold flagW
    rw [hF]
  -- the reducing pass from the carry `19` times the flag
  have hc : (BitVec.ofNat 64 0 - flagW (bytesArr pk)) &&& BitVec.ofNat 64 19
      = BitVec.ofNat 64 (if natOfLeBytes pk % 2 ^ 255 < 2 ^ 255 - 19 then 0 else 19) := by
    rw [hflag]
    split_ifs with h
    · rw [show r3.1 = 0 by omega]
      decide
    · rw [show r3.1 = 1 by omega]
      decide
  generalize hc0 : (if natOfLeBytes pk % 2 ^ 255 < 2 ^ 255 - 19 then 0 else 19) = c0 at hc
  have hc0' : c0 < 256 := by split_ifs at hc0 <;> omega
  have hG := limbsW_four uMask (fun _ => 0) (bytesArr pk) (byteAt pk) hA hx uMask_lt
    (BitVec.ofNat 64 c0) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hc0')
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c0 < 2 ^ 64 by omega)] at hG
  set s0 := chainN uMask (byteAt pk) 8 0 c0 with hs0
  set s1 := chainN uMask (byteAt pk) 8 8 s0.1 with hs1
  set s2 := chainN uMask (byteAt pk) 8 16 s1.1 with hs2
  set s3 := chainN uMask (byteAt pk) 8 24 s2.1 with hs3
  have f0 : s0.2 + 2 ^ 64 * s0.1 = c0 + packLimb pk 0 ∧ s0.2 < 2 ^ 64 :=
    chainU_low pk c0 0 (by omega)
  have f1 : s1.2 + 2 ^ 64 * s1.1 = s0.1 + packLimb pk 1 ∧ s1.2 < 2 ^ 64 :=
    chainU_low pk s0.1 1 (by omega)
  have f2 : s2.2 + 2 ^ 64 * s2.1 = s1.1 + packLimb pk 2 ∧ s2.2 < 2 ^ 64 :=
    chainU_low pk s1.1 2 (by omega)
  have f3 : s3.2 + 2 ^ 63 * s3.1 = s2.1 + packLimb pk 3 % 2 ^ 63 ∧ s3.2 < 2 ^ 63 :=
    chainU_last pk s2.1
  have hv : (Spec.decodeUCoord pk).val
      = s0.2 + 2 ^ 64 * (s1.2 + 2 ^ 64 * (s2.2 + 2 ^ 64 * s3.2)) := by
    rw [decodeUCoord_val, hp]
    split_ifs at hc0 ⊢ <;> omega
  unfold pkLimbsW
  rw [hc, hG, hv, limbsN_four]
  simp only [BitVec.zero_add]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl))) <;>
    apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_ofNat] <;> omega

/-! ## 4. The scalar -/

/-- The scalar masks are bytes. -/
theorem skMask_lt (k : Nat) : skMask k < 256 := by
  unfold skMask
  split_ifs <;> omega

/-- Byte `31` of the clamped scalar: bits `6, 7` replaced by `01`. -/
theorem clamp_byte31 (n : Nat) (hn : n < 256) : (n &&& 127) ||| 64 = n % 64 + 64 := by
  revert n
  decide +kernel

/-- A chain whose masked bytes are below `2 ^ flagShift` keeps the carry `0`. -/
theorem chainN_zero_fst (mk x : Nat → Nat) (h : ∀ k, (x k &&& mk k) < 2 ^ flagShift k) :
    ∀ cnt i, (chainN mk x cnt i 0).1 = 0
  | 0, _ => rfl
  | cnt + 1, i => by
    simp only [chainN, Nat.add_zero, Nat.div_eq_of_lt (h i)]
    exact chainN_zero_fst mk x h cnt (i + 1)

/-- A chain whose masked bytes are below `2 ^ flagShift` adds the masked bytes as digits. -/
theorem chainN_zero_succ (mk x : Nat → Nat) (h : ∀ k, (x k &&& mk k) < 2 ^ flagShift k)
    (cnt i : Nat) :
    (chainN mk x (cnt + 1) i 0).2
      = (x i &&& mk i) * 2 ^ (8 * (i % 8)) + (chainN mk x cnt (i + 1) 0).2 := by
  simp only [chainN, Nat.add_zero, Nat.div_eq_of_lt (h i), Nat.and_assoc, Nat.and_self]

/-- **The bytes of the clamped scalar** (RFC 7748 §5). -/
theorem byteAt_clamp (sk : Spec.X25519Word) (k : Nat) :
    byteAt (Spec.clamp sk) k
      = if k = 0 then byteAt sk 0 &&& 248 else if k = 31 then byteAt sk 31 % 64 + 64
        else byteAt sk k := by
  unfold byteAt
  by_cases hk : k < 32
  · by_cases h0 : k = 0
    · subst h0
      simp [Spec.clamp, UInt8.toNat_and]
    · by_cases h31 : k = 31
      · subst h31
        simp only [Spec.clamp, Vector.getElem_ofFn]
        exact clamp_byte31 _ (UInt8.toNat_lt _)
      · have h0' : (⟨k, hk⟩ : Fin 32) ≠ ⟨0, by omega⟩ := fun h => h0 (congrArg Fin.val h)
        have h31' : (⟨k, hk⟩ : Fin 32) ≠ ⟨31, by omega⟩ := fun h => h31 (congrArg Fin.val h)
        simp only [hk, h0, h31, h0', h31', Spec.clamp, Vector.getElem_ofFn, ↓reduceDIte,
          ↓reduceIte]
  · simp only [hk, ↓reduceDIte]
    split_ifs <;> omega

/-- **The scalar chain on limb `j`**: the carry stays `0`, and the digits after the initial
    accumulator `skInit j` are the packed limb `j` of the clamped scalar. -/
theorem chainS (sk : Spec.X25519Word) (j : Nat) (hj : j < 4) :
    (chainN skMask (byteAt sk) 8 (8 * j) 0).1 = 0
      ∧ skInit j + (chainN skMask (byteAt sk) 8 (8 * j) 0).2
        = packLimb (Spec.clamp sk) ⟨j, hj⟩ := by
  have hz : ∀ k, (byteAt sk k &&& skMask k) < 2 ^ flagShift k := fun k => by
    have := @Nat.and_le_right (byteAt sk k) (skMask k)
    unfold skMask flagShift at *
    split_ifs at * <;> omega
  refine ⟨chainN_zero_fst _ _ hz _ _, ?_⟩
  have l255 : ∀ n : Nat, n &&& 255 = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
  have l63 : ∀ n : Nat, n &&& 63 = n % 64 := fun n => Nat.and_two_pow_sub_one_eq_mod n 6
  have hb : byteAt sk 0 &&& 248 ≤ 248 := Nat.and_le_right
  have h0 := byteAt_lt sk (8 * j)
  have h1 := byteAt_lt sk (8 * j + 1)
  have h2 := byteAt_lt sk (8 * j + 2)
  have h3 := byteAt_lt sk (8 * j + 3)
  have h4 := byteAt_lt sk (8 * j + 4)
  have h5 := byteAt_lt sk (8 * j + 5)
  have h6 := byteAt_lt sk (8 * j + 6)
  have h7 := byteAt_lt sk (8 * j + 7)
  rw [packLimb_eq_byteAt]
  simp only [byteAt_clamp]
  interval_cases j <;> simp only [Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5 h6 h7 <;>
    simp only [chainN_zero_succ _ _ hz] <;>
    simp only [chainN, skMask, skInit, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod, Nat.add_zero,
      ↓reduceIte] <;> norm_num [l255, l63] <;> omega

/-- **The scalar words are the limbs of the clamped secret key.** -/
theorem keyW_bytesArr (sk : Spec.X25519Word) (j : Nat) (hj : j < 4) :
    stackGet (keyW (bytesArr sk)) j
      = BitVec.ofNat 64 (Spec.bytesToNat (Spec.clamp sk) / 2 ^ (64 * j)) := by
  rw [bytesToNat_eq_natOfLeBytes]
  refine Eq.trans ?_ (ofNat_natOfLeBytes_div (Spec.clamp sk) ⟨j, hj⟩).symm
  have hK := limbsW_four skMask skInit (bytesArr sk) (byteAt sk) (stackGet_bytesArr sk)
    (byteAt_lt sk) skMask_lt (BitVec.ofNat 64 0) (by decide)
  have c0 : (chainN skMask (byteAt sk) 8 0 0).1 = 0 := (chainS sk 0 (by omega)).1
  have c1 : (chainN skMask (byteAt sk) 8 8 0).1 = 0 := (chainS sk 1 (by omega)).1
  have c2 : (chainN skMask (byteAt sk) 8 16 0).1 = 0 := (chainS sk 2 (by omega)).1
  rw [show (BitVec.ofNat 64 0).toNat = 0 from rfl, c0, c1, c2] at hK
  have d0 : skInit 0 + (chainN skMask (byteAt sk) 8 0 0).2 = packLimb (Spec.clamp sk) 0 :=
    (chainS sk 0 (by omega)).2
  have d1 : skInit 1 + (chainN skMask (byteAt sk) 8 8 0).2 = packLimb (Spec.clamp sk) 1 :=
    (chainS sk 1 (by omega)).2
  have d2 : skInit 2 + (chainN skMask (byteAt sk) 8 16 0).2 = packLimb (Spec.clamp sk) 2 :=
    (chainS sk 2 (by omega)).2
  have d3 : skInit 3 + (chainN skMask (byteAt sk) 8 24 0).2 = packLimb (Spec.clamp sk) 3 :=
    (chainS sk 3 (by omega)).2
  unfold keyW skLimbsW
  rw [hK]
  simp only [← BitVec.ofNat_add, d0, d1, d2, d3]
  interval_cases j <;> rfl

/-! ## 5. The output bytes -/

/-- Byte `8 q + r` of the encoding of `u` is the masked shift of limb `q` by `8 r` bits. -/
theorem stackGet_encode (u : Fp25519) (q r : Nat) (hq : q < 4) (hr : r < 8) :
    stackGet (bytesArr (Spec.encodeUCoord u)) (8 * q + r)
      = JasminBinOp.apply .shr (BitVec.ofNat 64 (u.val / 2 ^ (64 * q))) (BitVec.ofNat 64 (8 * r))
        &&& BitVec.ofNat 64 255 := by
  have h := stackGet_bytesArr (Spec.encodeUCoord u) (8 * q + r) (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  rw [h]
  have hd : (8 * q + r) / 8 = q := by omega
  have hm : (8 * q + r) % 8 = r := by omega
  simp only [byteAt, show 8 * q + r < 32 by omega, dite_true,
    encodeUCoord_getElem u _ (show 8 * q + r < 32 by omega), hd, hm, UInt8.toNat_ofNat']
  apply BitVec.eq_of_toNat_eq
  simp only [JasminBinOp.apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * r < 2 ^ 64 by omega),
    shiftMask_of_lt (show 8 * r < 64 by omega), BitVec.toNat_and, BitVec.toNat_ushiftRight]
  grind

/-- Bytes `r, …, r + cnt - 1` of limb `q` of the encoding of `u` are the bytes `bytesW` of the
    limb. -/
theorem arrLimbs_encode (u : Fp25519) (q : Nat) (hq : q < 4) :
    ∀ cnt r, r + cnt ≤ 8 → arrLimbs (bytesArr (Spec.encodeUCoord u)) cnt (8 * q + r)
      = bytesW (BitVec.ofNat 64 (u.val / 2 ^ (64 * q))) cnt r
  | 0, _, _ => rfl
  | cnt + 1, r, h => by
    change (HVector.cons (stackGet (bytesArr (Spec.encodeUCoord u)) (8 * q + r))
        (arrLimbs (bytesArr (Spec.encodeUCoord u)) cnt (8 * q + r + 1)) : ListDenote (Rn (cnt + 1)))
      = HVector.cons _ (bytesW (BitVec.ofNat 64 (u.val / 2 ^ (64 * q))) cnt (r + 1))
    rw [stackGet_encode u q r hq (by omega), show 8 * q + r + 1 = 8 * q + (r + 1) by omega,
      arrLimbs_encode u q hq cnt (r + 1) (by omega)]

/-- **The output bytes of the limbs of `u`** are the bytes of `Spec.encodeUCoord u`. -/
theorem outW_limbsN (u : Fp25519) : outW (limbsN 4 u.val) = bytesArr (Spec.encodeUCoord u) := by
  funext i
  rw [← stackGet_id (outW _) i, ← stackGet_id (bytesArr _) i]
  obtain ⟨q, r, hq, hr, hi⟩ : ∃ q r, q < 4 ∧ r < 8 ∧ i.val = 8 * q + r :=
    ⟨i.val / 8, i.val % 8, by omega, by omega, by omega⟩
  rw [hi]
  refine stackGet_eq_of_arrLimbs_het _ _ 8 (8 * q) ?_ r hr
  have he := arrLimbs_encode u q hq 8 0 (by omega)
  rw [Nat.add_zero] at he
  rw [he, outW, arrLimbs_storeChunks 8 (outChunks 4 (limbsN 4 u.val)) (fun _ => 0) 0 q (8 * q)
    (by rw [outChunks_length]; omega) (by omega) (by rw [outChunks_length])]
  rw [limbsN_four]
  interval_cases q <;> simp [outChunks]

/-! ## 6. The kernel -/

section Kernel

variable (lo : LimbBlocks 4) (enc : (loweringOf lo).Enc)
  (Good : ∀ {Γ : Ctxt fieldDialect} {t : FieldTy}, Expr fieldDialect Γ t → Prop)
  (hsq : (loweringOf lo).BlockSquare enc Good)
  (hA : ∀ {Γ : Ctxt fieldDialect} (a b : Var Γ (FieldTy.fp curve25519Prime)), Good (eAdd a b))
  (hS : ∀ {Γ : Ctxt fieldDialect} (a b : Var Γ (FieldTy.fp curve25519Prime)), Good (eSub a b))
  (hM : ∀ {Γ : Ctxt fieldDialect} (a b : Var Γ (FieldTy.fp curve25519Prime)), Good (eMul a b))
  (hQ : ∀ {Γ : Ctxt fieldDialect} (a : Var Γ (FieldTy.fp curve25519Prime)), Good (eSq a))
  (hC : ∀ {Γ : Ctxt fieldDialect} (c : ZMod curve25519Prime),
    Good (EllipticCurveDialect.JacLower.eConst (Γ := Γ) c))

include hsq hA hS hM hQ hC in
/-- **The X25519 kernel on bytes is X25519** (RFC 7748): at every field record with a block
    square whose encoding of an element of `𝔽_p`, `p = 2 ^ 255 - 19`, is the four limbs of its
    value, the kernel at the constant `121665` maps the byte arrays of `sk` and `pk` to the byte
    array of `Spec.x25519_spec sk pk`. -/
theorem x25519BytesBody_spec
    (henc : ∀ x : Fp25519, encF lo enc curve25519Prime x = limbsN 4 x.val)
    (fuel : Nat) (sk pk : Spec.X25519Word) :
    (x25519BytesBody lo (121665 : Fp25519)).denote fuel
        (.cons (bytesArr pk) (.cons (bytesArr sk) .nil))
      = some (.cons (bytesArr (Spec.x25519_spec sk pk)) .nil) := by
  rw [x25519BytesBody_value_inv lo enc Good hsq hA hS hM hQ hC rfl (121665 : Fp25519) fuel
      (bytesArr sk) (bytesArr pk) (Spec.decodeUCoord pk)
      ((pkLimbsW_bytesArr pk).trans (henc _).symm),
    henc, outW_limbsN,
    ladderOut_x25519_spec_of_limbs (keyW (bytesArr sk)) sk pk
      fun j hj => keyW_bytesArr sk j hj]

end Kernel

end CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519BytesSpec
