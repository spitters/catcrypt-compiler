/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.CurveTemplate.MontLadder
public import CatCryptCore.Crypto.KeyAgreement.X25519Spec
public import CatCryptCore.Crypto.KeyAgreement.Curve25519LadderU

/-!
# The ladder of the curve template is the X25519 function of RFC 7748

The template ladder `ladderOut` of `CurveTemplate.MontLadder` at `p = 2 ^ 255 - 19` and the
constant `121665` against the specification `Spec.x25519_spec` of RFC 7748, which runs
`xladderFold` at `a24 = 121666`, and the byte codecs of the specification against the four
64-bit limbs `limbsN 4` that the template reads and writes.

The double-and-add `daddF` computes `z2 := e · (aa + 121665 · e)` with `e = aa - bb`, and
`xdbl` computes `e · (bb + 121666 · e)`; the two agree because `aa = bb + e`
(`ladderPts_ladderStepF`, at every constant `a24` against `a24 + 1`).

## Main definitions

* `ladderPts`: the two projective points `((x2, z2), (x3, z3))` of a ladder state.
* `packLimb`: limb `j` of 32 bytes, the bytes `8 j, …, 8 j + 7` read little-endian.

## Main results

* `ladderPts_ladderStepF`: one template step is one `xladderStep` at `a24 + 1` with the base
  point `(u, 1)`.
* `ladderOut_x25519_spec`: the affine coordinate of `ladderOut 121665 K (decodeUCoord pk)`
  encodes to `Spec.x25519_spec sk pk` when the scalar bits read from `K` are the bits
  `254, …, 0` of the clamped scalar.
* `scalarBitAt_of_limbs`, `ladderOut_x25519_spec_of_limbs`: the bits read from four words
  holding the limbs of a number are its bits, so the equation holds when the words are the
  limbs of `bytesToNat (clamp sk)`.
* `limbsN_four`, `natOfLeBytes_eq_packLimb`, `limbsN_natOfLeBytes`: the limbs of the number
  of 32 bytes are the packed bytes.
* `decodeUCoord_eq_mod`, `natOfLeBytes_mod_two_pow_255`, `decodeUCoord_val`,
  `limbsN_decodeUCoord`: decoding masks bit 63 of limb 3, and the canonical value is one
  conditional subtraction of `p`.
* `encodeUCoord_getElem`: byte `j` of the encoding is byte `j % 8` of limb `j / 8`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Spec

open CatCrypt.Crypto.SecureCompilation.CurveTemplate.MontLadder
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect (stackGet)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont (limbsN Rn)
open CatCrypt.Crypto.SecureCompilation.VIR (ListDenote)
open CatCrypt.Crypto.KeyAgreement.X25519
open CatCrypt.Crypto.ECC

/-! ## 1. The template step is the x-only ladder step -/

section Step

variable {p : Nat}

/-- The two projective points `((x2, z2), (x3, z3))` of a ladder state. -/
def ladderPts (s : LadderState p) : (ZMod p × ZMod p) × (ZMod p × ZMod p) :=
  ((s.x2, s.z2), (s.x3, s.z3))

/-- A template step keeps the base coordinate. -/
theorem ladderStepF_u (a24 : ZMod p) (b : Bool) (s : LadderState p) :
    (ladderStepF a24 b s).u = s.u := by
  cases b <;> rfl

/-- **One template step is one x-only ladder step**: at the constant `a24` of the template and
    `a24 + 1` of `xdbl`, with the base point `(u, 1)`. -/
theorem ladderPts_ladderStepF (a24 : ZMod p) (b : Bool) (s : LadderState p) :
    ladderPts (ladderStepF a24 b s) = xladderStep (a24 + 1) (s.u, 1) (ladderPts s) b := by
  cases b <;> simp only [ladderPts, ladderStepF, cswapF, daddF, xladderStep, xdbl, xdadd,
    Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    first | trivial | ring

/-- A fold of template steps keeps the base coordinate. -/
theorem foldl_ladderStepF_u (a24 : ZMod p) (bs : List Bool) (s : LadderState p) :
    (bs.foldl (fun s b => ladderStepF a24 b s) s).u = s.u := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih, ladderStepF_u]

/-- A fold of template steps is the fold of x-only ladder steps. -/
theorem ladderPts_foldl (a24 : ZMod p) (bs : List Bool) (s : LadderState p) :
    ladderPts (bs.foldl (fun s b => ladderStepF a24 b s) s)
      = bs.foldl (fun acc b => xladderStep (a24 + 1) (s.u, 1) acc b) (ladderPts s) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih, ladderStepF_u, List.foldl_cons, ladderPts_ladderStepF]

end Step

/-! ## 2. The ladder of the specification as a left fold -/

/-- `xladderFold` over a reversed list is the left fold of `xladderStep`. -/
theorem xladderFold_reverse {F : Type*} [CommRing F] (a24 : F) (xP : F × F) (l : List Bool) :
    xladderFold a24 xP l.reverse
      = l.foldl (fun acc b => xladderStep a24 xP acc b) ((1, 0), xP) := by
  have h : ∀ l : List Bool,
      xladderFold a24 xP l = l.foldr (fun b acc => xladderStep a24 xP acc b) ((1, 0), xP) :=
    fun l => by
      induction l with
      | nil => rfl
      | cons b l ih => rw [List.foldr_cons, ← ih]; rfl
  rw [h, List.foldr_reverse]

/-- `bitsOfMSB m k` lists the bits `m - 1, …, 0` of `k` by position. -/
theorem bitsOfMSB_eq_map_range (m k : Nat) :
    Spec.bitsOfMSB m k = (List.range m).map fun i => k.testBit (m - 1 - i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Spec.bitsOfMSB, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, List.cons.injEq]
    refine ⟨?_, List.map_congr_left fun a _ => by congr 1; omega⟩
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp

/-- The constant of the specification is `121665 + 1`. -/
theorem a24_eq : Spec.a24 = (121665 : Fp25519) + 1 := by
  simp [Spec.a24, curve25519FpParams, curve25519Params]
  norm_num

/-! ## 3. The template ladder computes X25519 -/

/-- **The ladder of the template at `2 ^ 255 - 19` is X25519**: at a scalar array whose bits
    `254` down to `0` are those of the clamped scalar of `sk`, the affine coordinate of the
    ladder state from the decoded u-coordinate of `pk`, at the constant `121665`, encodes to
    `Spec.x25519_spec sk pk`. -/
theorem ladderOut_x25519_spec {M : Nat} (K : Fin M → BitVec 64) (sk pk : Spec.X25519Word)
    (hK : ∀ i, i ≤ 254 →
      scalarBitAt K i = (Spec.bytesToNat (Spec.clamp sk)).testBit (254 - i)) :
    Spec.x25519_spec sk pk
      = Spec.encodeUCoord
          ((ladderOut (121665 : Fp25519) K (Spec.decodeUCoord pk)).x2
            * (ladderOut (121665 : Fp25519) K (Spec.decodeUCoord pk)).z2⁻¹) := by
  have hbits : (List.range 255).map (scalarBitAt K)
      = Spec.bitsOfMSB 255 (Spec.bytesToNat (Spec.clamp sk)) := by
    rw [bitsOfMSB_eq_map_range]
    exact List.map_congr_left fun i hi => hK i (by simp at hi; omega)
  have key : xladderFold Spec.a24 (Spec.decodeUCoord pk, 1) (Spec.scalarBits sk)
      = ladderPts (ladderOut (121665 : Fp25519) K (Spec.decodeUCoord pk)) := by
    have hf : ladderOut (121665 : Fp25519) K (Spec.decodeUCoord pk)
        = ((List.range 255).map (scalarBitAt K)).foldl (fun s b => ladderStepF 121665 b s)
            (initF (Spec.decodeUCoord pk)) := by
      rw [ladderOut, List.foldl_map]
    rw [Spec.scalarBits]
    dsimp only
    rw [← hbits, xladderFold_reverse, hf, ladderPts_foldl, a24_eq]
    rfl
  simp only [Spec.x25519_spec, key]
  rfl

/-! ## 4. Scalar bits from limbs -/

/-- **The bits read from four limb words**: when the words `0, …, 3` of `K` are the limbs of
    `v`, the scalar bit of iteration `i ≤ 254` is bit `254 - i` of `v`. -/
theorem scalarBitAt_of_limbs {M : Nat} (K : Fin M → BitVec 64) (v : Nat)
    (hK : ∀ j, j < 4 → stackGet K j = BitVec.ofNat 64 (v / 2 ^ (64 * j))) (i : Nat)
    (hi : i ≤ 254) : scalarBitAt K i = v.testBit (254 - i) := by
  rw [scalarBitAt_eq_testBit K i hi, hK _ (by omega), BitVec.toNat_ofNat,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  grind

/-- **The template ladder at the limbs of the clamped scalar is X25519**. -/
theorem ladderOut_x25519_spec_of_limbs {M : Nat} (K : Fin M → BitVec 64)
    (sk pk : Spec.X25519Word)
    (hK : ∀ j, j < 4 →
      stackGet K j = BitVec.ofNat 64 (Spec.bytesToNat (Spec.clamp sk) / 2 ^ (64 * j))) :
    Spec.x25519_spec sk pk
      = Spec.encodeUCoord
          ((ladderOut (121665 : Fp25519) K (Spec.decodeUCoord pk)).x2
            * (ladderOut (121665 : Fp25519) K (Spec.decodeUCoord pk)).z2⁻¹) :=
  ladderOut_x25519_spec K sk pk fun i hi => scalarBitAt_of_limbs K _ hK i hi

/-! ## 5. Bytes and limbs -/

/-- The four limbs of a number: the words `v / 2 ^ (64 j)` for `j = 0, …, 3`. -/
theorem limbsN_four (v : Nat) :
    (limbsN 4 v : ListDenote (Rn 4))
      = .cons (BitVec.ofNat 64 v) (.cons (BitVec.ofNat 64 (v / 2 ^ 64))
          (.cons (BitVec.ofNat 64 (v / 2 ^ 128))
            (.cons (BitVec.ofNat 64 (v / 2 ^ 192)) .nil))) := by
  simp [limbsN, Nat.div_div_eq_div_mul]

/-- Limb `j` of 32 bytes: the bytes `8 j, …, 8 j + 7`, little-endian. -/
def packLimb (b : Spec.X25519Word) (j : Fin 4) : Nat :=
  ∑ k : Fin 8, (b[8 * j.val + k.val]'(by omega)).toNat * 256 ^ k.val

/-- A limb of bytes is below `2 ^ 64`. -/
theorem packLimb_lt (b : Spec.X25519Word) (j : Fin 4) : packLimb b j < 2 ^ 64 :=
  lt_of_lt_of_eq (Fin.sum_toNat_mul_256_pow_lt _) (by norm_num)

/-- **The number of 32 bytes in four limbs**. -/
theorem natOfLeBytes_eq_packLimb (b : Spec.X25519Word) :
    natOfLeBytes b = packLimb b 0 + 2 ^ 64 * (packLimb b 1 + 2 ^ 64 * (packLimb b 2
      + 2 ^ 64 * packLimb b 3)) := by
  simp only [natOfLeBytes, packLimb, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.getElem_fin,
    Fin.val_zero, Fin.val_succ, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : Nat) = 3 from rfl]
  ring

/-- Limb `j` of the number of 32 bytes is the packed limb `j`. -/
theorem ofNat_natOfLeBytes_div (b : Spec.X25519Word) (j : Fin 4) :
    BitVec.ofNat 64 (natOfLeBytes b / 2 ^ (64 * j.val)) = BitVec.ofNat 64 (packLimb b j) := by
  have h := natOfLeBytes_eq_packLimb b
  have h0 := packLimb_lt b 0
  have h1 := packLimb_lt b 1
  have h2 := packLimb_lt b 2
  have h3 := packLimb_lt b 3
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  fin_cases j <;> simp <;> omega

/-- **The limbs of the number of 32 bytes are the packed bytes.** -/
theorem limbsN_natOfLeBytes (b : Spec.X25519Word) :
    (limbsN 4 (natOfLeBytes b) : ListDenote (Rn 4))
      = .cons (BitVec.ofNat 64 (packLimb b 0)) (.cons (BitVec.ofNat 64 (packLimb b 1))
          (.cons (BitVec.ofNat 64 (packLimb b 2))
            (.cons (BitVec.ofNat 64 (packLimb b 3)) .nil))) := by
  rw [limbsN_four, ← ofNat_natOfLeBytes_div b 0, ← ofNat_natOfLeBytes_div b 1,
    ← ofNat_natOfLeBytes_div b 2, ← ofNat_natOfLeBytes_div b 3]
  norm_num

/-- Decoding a u-coordinate reads the number of the bytes modulo `2 ^ 255`. -/
theorem decodeUCoord_eq_mod (pk : Spec.X25519Word) :
    Spec.decodeUCoord pk = ((natOfLeBytes pk % 2 ^ 255 : Nat) : Fp25519) := by
  unfold Spec.decodeUCoord
  dsimp only
  refine congrArg (fun n : ℕ => (n : Fp25519)) ?_
  rw [bytesToNat_eq_natOfLeBytes, natOfLeBytes_split, natOfLeBytes_split pk]
  simp only [Vector.getElem_ofFn, Fin.mk.injEq, show (0 : ℕ) ≠ 31 by omega, ↓reduceIte,
    UInt8.toNat_and]
  have hmid : ∀ i : Fin 30, (if i.val + 1 = 31 then pk[31] &&& 127 else pk[i.val + 1])
      = pk[i.val + 1] := fun i => by split <;> first | omega | rfl
  simp only [hmid]
  have ha : pk[0].toNat < 256 := UInt8.toNat_lt _
  have hc : pk[31].toNat < 256 := UInt8.toNat_lt _
  rw [show (127 : UInt8).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  generalize hMdef : (∑ i : Fin 30, pk[i.val + 1].toNat * 256 ^ i.val) = M
  have hM : M < 2 ^ 240 :=
    hMdef ▸ lt_of_lt_of_eq (Fin.sum_toNat_mul_256_pow_lt _) (by norm_num)
  generalize pk[0].toNat = a at ha ⊢
  generalize pk[31].toNat = c at hc ⊢
  omega

/-- The number of the bytes modulo `2 ^ 255` in limbs: limb `3` loses its bit `63`. -/
theorem natOfLeBytes_mod_two_pow_255 (pk : Spec.X25519Word) :
    natOfLeBytes pk % 2 ^ 255 = packLimb pk 0 + 2 ^ 64 * (packLimb pk 1
      + 2 ^ 64 * (packLimb pk 2 + 2 ^ 64 * (packLimb pk 3 % 2 ^ 63))) := by
  have h := natOfLeBytes_eq_packLimb pk
  have h0 := packLimb_lt pk 0
  have h1 := packLimb_lt pk 1
  have h2 := packLimb_lt pk 2
  omega

/-- **The canonical value of a decoded u-coordinate** is the masked number less `p` when it is
    at least `p` (one conditional subtraction, as the masked number is below `2 p`). -/
theorem decodeUCoord_val (pk : Spec.X25519Word) :
    (Spec.decodeUCoord pk).val
      = if natOfLeBytes pk % 2 ^ 255 < curve25519Prime then natOfLeBytes pk % 2 ^ 255
        else natOfLeBytes pk % 2 ^ 255 - curve25519Prime := by
  rw [decodeUCoord_eq_mod, ZMod.val_natCast]
  have hl : natOfLeBytes pk % 2 ^ 255 < 2 ^ 255 := Nat.mod_lt _ (by norm_num)
  have hp : curve25519Prime = 2 ^ 255 - 19 := rfl
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **The limbs of a decoded u-coordinate**: the canonical limbs `limbsN 4` of
    `decodeUCoord pk` are the limbs of the masked, conditionally reduced number. -/
theorem limbsN_decodeUCoord (pk : Spec.X25519Word) :
    (limbsN 4 (Spec.decodeUCoord pk).val : ListDenote (Rn 4))
      = limbsN 4 (if natOfLeBytes pk % 2 ^ 255 < curve25519Prime then natOfLeBytes pk % 2 ^ 255
          else natOfLeBytes pk % 2 ^ 255 - curve25519Prime) := by
  rw [decodeUCoord_val]

/-- **Byte `j` of an encoded u-coordinate** is byte `j % 8` of limb `j / 8` of its canonical
    value. -/
theorem encodeUCoord_getElem (u : Fp25519) (j : Nat) (hj : j < 32) :
    (Spec.encodeUCoord u)[j]
      = UInt8.ofNat
          ((BitVec.ofNat 64 (u.val / 2 ^ (64 * (j / 8)))).toNat / 2 ^ (8 * (j % 8))) := by
  simp only [Spec.encodeUCoord, Spec.natToBytes, Vector.getElem_ofFn, BitVec.toNat_ofNat]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', show (256 : Nat) = 2 ^ 8 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8
  · have h64 : i + 8 * (j % 8) < 64 := by omega
    simp only [hi, h64, decide_true, Bool.true_and]
    congr 1
    omega
  · simp [hi]

end CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Spec
