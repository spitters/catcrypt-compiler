/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.Primitives.AES
public meta import CatCrypt.Crypto.Primitives.AES
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Fin
public import Std.Tactic.BVDecide

/-!
# AES block decryption (FIPS 197, §5.3)

The inverse cipher of FIPS 197, §5.3, for every key length: the inverse round functions
`InvSubBytes`, `InvShiftRows` and `InvMixColumns` on the states of `Primitives.AES128`, and
decryption under a key of `nk` words in `nk + 6` rounds, with the round keys of
`Primitives.AES.keyExpansion` used in reverse order.

## Main definitions

* `AES128.invSbox`: the inverse S-box (FIPS 197, Table 6).
* `AES128.invSubBytes`, `AES128.invShiftRows`, `AES128.invMixColumns`: the inverse round
  functions; `AES128.aesInvRound`, `AES128.aesInvFinalRound`: the rounds of the inverse cipher.
* `AES.decryptVec nk key block`, `AES.decrypt nk key block`: AES decryption with an `nk`-word
  key; `AES.aes128_decrypt`, `AES.aes192_decrypt`, `AES.aes256_decrypt` at `nk = 4, 6, 8`.

## Main results

* `AES128.invSbox_sbox`, `AES128.invSubBytes_subBytes`, `AES128.invShiftRows_shiftRows`,
  `AES128.invMixColumns_mixColumns`: each inverse round function inverts its round function.
* `AES.decrypt_encrypt`: decryption inverts encryption under the same key.

Known-answer checks: FIPS 197 Appendix C.1, C.2 and C.3, ciphertext to plaintext.

## References

* FIPS 197 — Advanced Encryption Standard (AES), §5.3 and Appendix C
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.Primitives.AES128

/-! ## The inverse S-box (FIPS 197, §5.3.2) -/

/-- The inverse S-box table (FIPS 197, Table 6). -/
def invSboxData : List UInt8 := [
  0x52, 0x09, 0x6a, 0xd5, 0x30, 0x36, 0xa5, 0x38, 0xbf, 0x40, 0xa3, 0x9e, 0x81, 0xf3, 0xd7, 0xfb,
  0x7c, 0xe3, 0x39, 0x82, 0x9b, 0x2f, 0xff, 0x87, 0x34, 0x8e, 0x43, 0x44, 0xc4, 0xde, 0xe9, 0xcb,
  0x54, 0x7b, 0x94, 0x32, 0xa6, 0xc2, 0x23, 0x3d, 0xee, 0x4c, 0x95, 0x0b, 0x42, 0xfa, 0xc3, 0x4e,
  0x08, 0x2e, 0xa1, 0x66, 0x28, 0xd9, 0x24, 0xb2, 0x76, 0x5b, 0xa2, 0x49, 0x6d, 0x8b, 0xd1, 0x25,
  0x72, 0xf8, 0xf6, 0x64, 0x86, 0x68, 0x98, 0x16, 0xd4, 0xa4, 0x5c, 0xcc, 0x5d, 0x65, 0xb6, 0x92,
  0x6c, 0x70, 0x48, 0x50, 0xfd, 0xed, 0xb9, 0xda, 0x5e, 0x15, 0x46, 0x57, 0xa7, 0x8d, 0x9d, 0x84,
  0x90, 0xd8, 0xab, 0x00, 0x8c, 0xbc, 0xd3, 0x0a, 0xf7, 0xe4, 0x58, 0x05, 0xb8, 0xb3, 0x45, 0x06,
  0xd0, 0x2c, 0x1e, 0x8f, 0xca, 0x3f, 0x0f, 0x02, 0xc1, 0xaf, 0xbd, 0x03, 0x01, 0x13, 0x8a, 0x6b,
  0x3a, 0x91, 0x11, 0x41, 0x4f, 0x67, 0xdc, 0xea, 0x97, 0xf2, 0xcf, 0xce, 0xf0, 0xb4, 0xe6, 0x73,
  0x96, 0xac, 0x74, 0x22, 0xe7, 0xad, 0x35, 0x85, 0xe2, 0xf9, 0x37, 0xe8, 0x1c, 0x75, 0xdf, 0x6e,
  0x47, 0xf1, 0x1a, 0x71, 0x1d, 0x29, 0xc5, 0x89, 0x6f, 0xb7, 0x62, 0x0e, 0xaa, 0x18, 0xbe, 0x1b,
  0xfc, 0x56, 0x3e, 0x4b, 0xc6, 0xd2, 0x79, 0x20, 0x9a, 0xdb, 0xc0, 0xfe, 0x78, 0xcd, 0x5a, 0xf4,
  0x1f, 0xdd, 0xa8, 0x33, 0x88, 0x07, 0xc7, 0x31, 0xb1, 0x12, 0x10, 0x59, 0x27, 0x80, 0xec, 0x5f,
  0x60, 0x51, 0x7f, 0xa9, 0x19, 0xb5, 0x4a, 0x0d, 0x2d, 0xe5, 0x7a, 0x9f, 0x93, 0xc9, 0x9c, 0xef,
  0xa0, 0xe0, 0x3b, 0x4d, 0xae, 0x2a, 0xf5, 0xb0, 0xc8, 0xeb, 0xbb, 0x3c, 0x83, 0x53, 0x99, 0x61,
  0x17, 0x2b, 0x04, 0x7e, 0xba, 0x77, 0xd6, 0x26, 0xe1, 0x69, 0x14, 0x63, 0x55, 0x21, 0x0c, 0x7d
]

/-- The inverse S-box lookup (FIPS 197, Table 6). -/
def invSbox (b : UInt8) : UInt8 :=
  invSboxData.getD b.toNat 0

/-! ## The inverse round functions -/

/-- `InvSubBytes` (FIPS 197, §5.3.2): the inverse S-box on every byte of the state. -/
def invSubBytes (s : State) : State := fun i => invSbox (s i)

/-- `InvShiftRows` (FIPS 197, §5.3.1): row `r` shifted right by `r` positions. -/
def invShiftRows (s : State) : State := fun i =>
  let row := i.val % 4
  let col := i.val / 4
  let newCol := (col + 4 - row) % 4
  stateGet s ⟨row, by omega⟩ ⟨newCol, by omega⟩

/-- Multiplication by `{09}` in GF(2⁸). -/
def mul9 (b : UInt8) : UInt8 := xtime (xtime (xtime b)) ^^^ b

/-- Multiplication by `{0b}` in GF(2⁸). -/
def mulB (b : UInt8) : UInt8 := xtime (xtime (xtime b)) ^^^ xtime b ^^^ b

/-- Multiplication by `{0d}` in GF(2⁸). -/
def mulD (b : UInt8) : UInt8 := xtime (xtime (xtime b)) ^^^ xtime (xtime b) ^^^ b

/-- Multiplication by `{0e}` in GF(2⁸). -/
def mulE (b : UInt8) : UInt8 := xtime (xtime (xtime b)) ^^^ xtime (xtime b) ^^^ xtime b

/-- One column of `InvMixColumns`: the product by the matrix of `{0e}, {0b}, {0d}, {09}`. -/
def invMixColumn (b0 b1 b2 b3 : UInt8) : UInt8 × UInt8 × UInt8 × UInt8 :=
  ( mulE b0 ^^^ mulB b1 ^^^ mulD b2 ^^^ mul9 b3,
    mul9 b0 ^^^ mulE b1 ^^^ mulB b2 ^^^ mulD b3,
    mulD b0 ^^^ mul9 b1 ^^^ mulE b2 ^^^ mulB b3,
    mulB b0 ^^^ mulD b1 ^^^ mul9 b2 ^^^ mulE b3 )

/-- `InvMixColumns` (FIPS 197, §5.3.3) on the four columns. -/
def invMixColumns (s : State) : State := fun i =>
  let col := i.val / 4
  let row := i.val % 4
  let c0 := stateGet s 0 ⟨col, by omega⟩
  let c1 := stateGet s 1 ⟨col, by omega⟩
  let c2 := stateGet s 2 ⟨col, by omega⟩
  let c3 := stateGet s 3 ⟨col, by omega⟩
  let (r0, r1, r2, r3) := invMixColumn c0 c1 c2 c3
  match row with
  | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3

/-- A round of the inverse cipher: `InvShiftRows`, `InvSubBytes`, `AddRoundKey`,
    `InvMixColumns`. -/
def aesInvRound (s : State) (rk : Key128) : State :=
  invMixColumns (addRoundKey (invSubBytes (invShiftRows s)) rk)

/-- The final round of the inverse cipher: `InvShiftRows`, `InvSubBytes`, `AddRoundKey`. -/
def aesInvFinalRound (s : State) (rk : Key128) : State :=
  addRoundKey (invSubBytes (invShiftRows s)) rk

end CatCrypt.Crypto.Primitives.AES128

namespace CatCrypt.Crypto.Primitives.AES

open CatCrypt.Crypto.Primitives.AES128

/-! ## AES decryption (FIPS 197, §5.3) -/

/-- AES decryption (FIPS 197, §5.3, Figure 12) of a 16-byte block under a key of `nk` words:
the `AddRoundKey` of round key `nk + 6`, the `nk + 5` rounds of the inverse cipher at the round
keys `nk + 5, …, 1`, and the final round at round key `0`. -/
def decryptVec (nk : Nat) (key : Fin (4 * nk) → UInt8) (block : State) : Vector UInt8 16 :=
  let expanded := keyExpansionVec nk key
  let s0 : Vector UInt8 16 :=
    Vector.ofFn (addRoundKey block (roundKey expanded.get ⟨nk + 6, by omega⟩))
  let sLast := Fin.foldl (nk + 5) (fun (s : Vector UInt8 16) (r : Fin (nk + 5)) =>
    Vector.ofFn (aesInvRound s.get (roundKey expanded.get ⟨nk + 5 - r.val, by omega⟩))) s0
  Vector.ofFn (aesInvFinalRound sLast.get (roundKey expanded.get ⟨0, by omega⟩))

/-- AES decryption with an `nk`-word key, as a function on states: the bytes of
`decryptVec nk key block`. -/
def decrypt (nk : Nat) (key : Fin (4 * nk) → UInt8) (block : State) : State :=
  (decryptVec nk key block).get

/-- AES-128 decryption: a 16-byte key, 10 rounds. -/
def aes128_decrypt : (Fin (4 * 4) → UInt8) → State → State := decrypt 4

/-- AES-192 decryption: a 24-byte key, 12 rounds. -/
def aes192_decrypt : (Fin (4 * 6) → UInt8) → State → State := decrypt 6

/-- AES-256 decryption: a 32-byte key, 14 rounds. -/
def aes256_decrypt : (Fin (4 * 8) → UInt8) → State → State := decrypt 8

/-! ## Known-answer checks: FIPS 197, Appendix C, ciphertext to plaintext -/

/-! FIPS 197 C.1, AES-128. -/
set_option linter.hashCommand false in
set_option kat.ms 3000 in
#kat (decryptVec 4 (katKey 4) (ofList 16 [0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8,
    0xcd, 0xb7, 0x80, 0x70, 0xb4, 0xc5, 0x5a])).toList ==
  [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]

/-! FIPS 197 C.2, AES-192. -/
set_option linter.hashCommand false in
#kat (decryptVec 6 (katKey 6) (ofList 16 [0xdd, 0xa9, 0x7c, 0xa4, 0x86, 0x4c, 0xdf, 0xe0, 0x6e,
    0xaf, 0x70, 0xa0, 0xec, 0x0d, 0x71, 0x91])).toList ==
  [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]

/-! FIPS 197 C.3, AES-256. -/
set_option linter.hashCommand false in
#kat (decryptVec 8 (katKey 8) (ofList 16 [0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf, 0xea,
    0xfc, 0x49, 0x90, 0x4b, 0x49, 0x60, 0x89])).toList ==
  [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff]

end CatCrypt.Crypto.Primitives.AES

namespace CatCrypt.Crypto.Primitives.AES128

/-! ## Inverses of the round functions -/

/-- The inverse S-box inverts the S-box, checked on each of the 256 bytes. -/
theorem invSbox_sbox_table :
    ∀ x : Fin 256, invSbox (sbox (UInt8.ofNat x.val)) = UInt8.ofNat x.val := by
  decide +kernel

/-- **The inverse S-box inverts the S-box.** -/
theorem invSbox_sbox (x : UInt8) : invSbox (sbox x) = x := by
  simpa only [UInt8.ofNat_toNat] using invSbox_sbox_table ⟨x.toNat, x.toNat_lt⟩

/-- `InvSubBytes` inverts `SubBytes`. -/
theorem invSubBytes_subBytes (s : State) : invSubBytes (subBytes s) = s := by
  funext i
  simp only [invSubBytes, subBytes, invSbox_sbox]

/-- `InvShiftRows` inverts `ShiftRows`. -/
theorem invShiftRows_shiftRows (s : State) : invShiftRows (shiftRows s) = s := by
  funext i
  fin_cases i <;> simp [invShiftRows, shiftRows, stateGet]

/-- Multiplication by `x` in GF(2⁸) on bit vectors, checked on each of the 256 bytes. -/
theorem xtime_toBitVec_table : ∀ x : Fin 256, (xtime (UInt8.ofNat x.val)).toBitVec =
    ((UInt8.ofNat x.val).toBitVec <<< 1) ^^^
      (if (UInt8.ofNat x.val).toBitVec.getLsbD 7 then 0x1b#8 else 0#8) := by
  decide +kernel

/-- Multiplication by `x` in GF(2⁸) on bit vectors. -/
theorem xtime_toBitVec (u : UInt8) : (xtime u).toBitVec =
    (u.toBitVec <<< 1) ^^^ (if u.toBitVec.getLsbD 7 then 0x1b#8 else 0#8) := by
  simpa only [UInt8.ofNat_toNat] using xtime_toBitVec_table ⟨u.toNat, u.toNat_lt⟩

/-- Multiplication by `x` in GF(2⁸) distributes over the exclusive or. -/
theorem xtime_xor (a b : UInt8) : xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_xor, xtime_toBitVec]
  bv_decide

/-- One column of `InvMixColumns` inverts one column of `MixColumns`. -/
theorem invMixColumn_mixColumn (b0 b1 b2 b3 : UInt8) :
    invMixColumn (mixColumn b0 b1 b2 b3).1 (mixColumn b0 b1 b2 b3).2.1
      (mixColumn b0 b1 b2 b3).2.2.1 (mixColumn b0 b1 b2 b3).2.2.2 = (b0, b1, b2, b3) := by
  simp only [invMixColumn, mixColumn, mulE, mulB, mulD, mul9, mul3, xtime_xor, Prod.mk.injEq]
  bv_decide

/-- `InvMixColumns` inverts `MixColumns`. -/
theorem invMixColumns_mixColumns (s : State) : invMixColumns (mixColumns s) = s := by
  funext i
  fin_cases i <;> simp [invMixColumns, mixColumns, stateGet, invMixColumn_mixColumn]

/-- `AddRoundKey` with the same key twice is the identity. -/
theorem addRoundKey_addRoundKey (s : State) (k : Key128) :
    addRoundKey (addRoundKey s k) k = s := by
  funext i
  simp [addRoundKey, UInt8.xor_assoc]

end CatCrypt.Crypto.Primitives.AES128

namespace CatCrypt.Crypto.Primitives.AES

open CatCrypt.Crypto.Primitives.AES128

/-! ## Decryption inverts encryption -/

/-- The states of `m` steps `g 0, …, g (m - 1)` from `x`. -/
def iterSteps (g : Nat → State → State) (m : Nat) (x : State) : State :=
  (List.range m).foldl (fun s r => g r s) x

/-- The unfolding of the last step of `iterSteps`. -/
theorem iterSteps_succ (g : Nat → State → State) (m : Nat) (x : State) :
    iterSteps g (m + 1) x = g m (iterSteps g m x) := by
  simp [iterSteps, List.range_succ]

/-- Reading the vector of the values of `f` is `f`. -/
theorem vector_get_ofFn' (f : Fin 16 → UInt8) : (Vector.ofFn f).get = f := by
  funext i
  simp only [Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  rfl

/-- A fold of state steps on vectors is `iterSteps` on states. -/
theorem foldl_get_iterSteps (g : Nat → State → State) (v : Vector UInt8 16) :
    ∀ (n : Nat) (f : Vector UInt8 16 → Fin n → Vector UInt8 16),
      (∀ s r, f s r = Vector.ofFn (g r.val s.get)) → (Fin.foldl n f v).get = iterSteps g n v.get
  | 0, _, _ => by simp [iterSteps]
  | n + 1, f, hf => by
      rw [Fin.foldl_succ_last, hf, vector_get_ofFn', iterSteps_succ,
        foldl_get_iterSteps g v n _ fun s r => hf s r.castSucc]
      rfl

/-- **Decryption inverts encryption** under the same key of `nk` words. -/
theorem decrypt_encrypt (nk : Nat) (key : Fin (4 * nk) → UInt8) (block : State) :
    decrypt nk key (encrypt nk key block) = block := by
  let K : Nat → Key128 := fun i =>
    if h : i < nk + 7 then roundKey (keyExpansionVec nk key).get ⟨i, h⟩ else 0
  have hK : ∀ i (h : i < nk + 7), roundKey (keyExpansionVec nk key).get ⟨i, h⟩ = K i :=
    fun i h => by simp [K, h]
  let enc : Nat → State → State := fun r s => aesRound s (K (r + 1))
  let dec : Nat → State → State := fun r s => aesInvRound s (K (nk + 5 - r))
  let x0 := addRoundKey block (K 0)
  have henc : encrypt nk key block = aesFinalRound (iterSteps enc (nk + 5) x0) (K (nk + 6)) := by
    unfold encrypt encryptVec
    dsimp only
    rw [vector_get_ofFn', foldl_get_iterSteps enc _ _ _ fun s r => by rw [hK], vector_get_ofFn',
      hK, hK]
  have hdec : ∀ c, decrypt nk key c =
      aesInvFinalRound (iterSteps dec (nk + 5) (addRoundKey c (K (nk + 6)))) (K 0) := by
    intro c
    unfold decrypt decryptVec
    dsimp only
    rw [vector_get_ofFn', foldl_get_iterSteps dec _ _ _ fun s r => by rw [hK], vector_get_ofFn',
      hK, hK]
  have hinv : ∀ j ≤ nk + 5, iterSteps dec j (addRoundKey (encrypt nk key block) (K (nk + 6))) =
      shiftRows (subBytes (iterSteps enc (nk + 5 - j) x0)) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [henc, iterSteps]
        simp [aesFinalRound, addRoundKey_addRoundKey]
    | succ j ih =>
        intro hj
        obtain ⟨m, hm⟩ : ∃ m, nk + 5 - j = m + 1 := ⟨nk + 4 - j, by omega⟩
        rw [iterSteps_succ, ih (by omega), hm, iterSteps_succ, show nk + 5 - (j + 1) = m by omega]
        simp only [dec, enc, aesInvRound, aesRound, hm,
          invShiftRows_shiftRows, invSubBytes_subBytes, addRoundKey_addRoundKey,
          invMixColumns_mixColumns]
  rw [hdec, hinv _ le_rfl, Nat.sub_self]
  simp [iterSteps, x0, aesInvFinalRound, invShiftRows_shiftRows, invSubBytes_subBytes,
    addRoundKey_addRoundKey]

end CatCrypt.Crypto.Primitives.AES
