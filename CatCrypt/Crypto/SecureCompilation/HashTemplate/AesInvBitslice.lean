/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.HashTemplate.AesKeySchedule
public import CatCrypt.Crypto.Primitives.AES128Inv
public meta import CatCrypt.Crypto.SecureCompilation.HashTemplate.AesBitslice
public meta import CatCrypt.Crypto.Primitives.AES128Inv

/-!
# A bitsliced round of the AES inverse cipher as let-bound word expressions

The round `AES128.aesInvRound` and the final round `AES128.aesInvFinalRound` of the AES inverse
cipher (FIPS 197, §5.3) on bit planes, one word per bit, lane `l` of every word belonging to
block `l`, as let-lists of `HashTemplate.StraightLine` built with the builders of
`HashTemplate.AesKeySchedule`.

* The inverse S-box circuit is `f ∘ sbox ∘ f`, with `f x = M⁻¹ x ⊕ {05}` the inverse of the
  affine map of the S-box (FIPS 197, §5.3.2) and `sbox` the circuit of Boyar and Peralta of
  `HashTemplate.AesBitslice`: the S-box is `x ↦ M x⁻¹ ⊕ {63}`, so `x⁻¹ = f (sbox x)` and
  `invSbox x = (f x)⁻¹ = f (sbox (f x))`. Each output bit of `f` is two gates. The circuit has
  160 gates; its value is checked once over the 256 bytes against `AES128.invSbox`.
* `InvShiftRows` is a renaming of planes: the circuit of byte `(r, c)` reads the planes of
  byte `(r, c - r)`.
* `AddRoundKey` is one exclusive or per plane.
* `InvMixColumns` is one exclusive or per plane: bit `b` of the product of a byte by a
  constant of GF(2⁸) is the exclusive or of the bits `invMixSrc j b` of the byte.

## Main definitions

* `aesInvSboxGates`: the inverse S-box circuit.
* `aesInvSboxB`, `aesInvSboxesB`: inverse S-box circuits appended to a let-list.
* `invMixSrc`, `aesImcSrc`: the bits read by `InvMixColumns`.
* `aesInvRoundB`: a round of the inverse cipher on planes appended to a let-list.

## Main results

* `aesInvSboxGates_table`: the circuit computes `AES128.invSbox` on each of the 256 bytes.
* `aesInvSboxesB_spec`: in each lane, the output words of the appended circuits hold the
  inverse S-box of the bytes held by their input words.
* `invShiftRows_apply`: `InvShiftRows` as a renaming of bytes.
* `invMixColumns_getLsbD`: each bit of `InvMixColumns` is an exclusive or of bits of its
  argument.
* `aesInvRoundB_spec`: in each lane, the output words of an appended round hold the round (or
  the final round) of the inverse cipher of the state and the round key held by the input
  words.

## References

* FIPS 197 — Advanced Encryption Standard (AES), §5.3
* J. Boyar, R. Peralta, "A depth-16 circuit for the AES S-box", SEC 2012.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.Primitives

variable {w : Nat}

/-! ## 1. The inverse S-box circuit -/

/-- A gate with its wires renamed by `f`. -/
def AesGate.rename (f : Nat → Nat) : AesGate → AesGate
  | .xor a b => .xor (f a) (f b)
  | .and a b => .and (f a) (f b)
  | .xnor a b => .xnor (f a) (f b)

/-- The map `f x = M⁻¹ x ⊕ {05}` as gates whose first binds the wire `base`, its input bit `i`
    on the wire `src i`: bit `i` of `f x` is `x (i+2) ⊕ x (i+5) ⊕ x (i+7) ⊕ d i`, `d = {05}`,
    on the wire `base + 2 i + 1`. -/
def aesInvAffGates (src : Nat → Nat) (base : Nat) : List AesGate :=
  (List.range 8).flatMap fun i =>
    [.xor (src ((i + 2) % 8)) (src ((i + 5) % 8)),
      if i = 0 ∨ i = 2 then .xnor (base + 2 * i) (src ((i + 7) % 8))
      else .xor (base + 2 * i) (src ((i + 7) % 8))]

/-- The wire of bit `b` of the S-box value inside the inverse S-box circuit. -/
def aesInvMidOut (b : Nat) : Nat := 24 + (aesSboxOut b - 8)

/-- **The inverse S-box circuit** (160 gates): `f`, the S-box circuit of Boyar and Peralta on
    the outputs of `f`, and `f` on the outputs of the S-box circuit; gate `t` binds the wire
    `8 + t`. -/
def aesInvSboxGates : List AesGate :=
  aesInvAffGates id 8 ++
    aesSboxGates.map (AesGate.rename fun o => if o < 8 then 9 + 2 * o else 24 + (o - 8)) ++
    aesInvAffGates aesInvMidOut 152

/-- The wire of bit `b` of the inverse S-box value. -/
def aesInvSboxOut (b : Nat) : Nat := 153 + 2 * b

/-- Every gate of the inverse S-box circuit reads only the inputs and the gates before it. -/
theorem aesInvSboxGates_wf : gatesWF 8 aesInvSboxGates = true := by decide +kernel

/-- The inverse S-box circuit has 160 gates. -/
theorem aesInvSboxGates_length : aesInvSboxGates.length = 160 := by decide +kernel

set_option linter.style.native false in
/-- **The inverse S-box circuit computes the AES inverse S-box**, checked on each of the 256
    bytes. -/
theorem aesInvSboxGates_table : ∀ x : Fin 256, ∀ b : Fin 8,
    (runGates (List.ofFn fun i : Fin 8 => (UInt8.ofNat x.val).toBitVec.getLsbD i.val)
        aesInvSboxGates).getD (aesInvSboxOut b.val) false =
      (AES128.invSbox (UInt8.ofNat x.val)).toBitVec.getLsbD b.val := by
  native_decide

/-- The inverse S-box circuit on any byte. -/
theorem aesInvSboxGates_byte (x : UInt8) (b : Nat) (hb : b < 8) :
    (runGates (List.ofFn fun i : Fin 8 => x.toBitVec.getLsbD i.val) aesInvSboxGates).getD
        (aesInvSboxOut b) false = (AES128.invSbox x).toBitVec.getLsbD b := by
  have h := aesInvSboxGates_table ⟨x.toNat, x.toNat_lt⟩ ⟨b, hb⟩
  simpa only [UInt8.ofNat_toNat] using h

/-! ## 2. Inverse S-box circuits on a let-list -/

/-- The inverse S-box circuit on the byte of the words `ins 0, …, ins 7` appended to `s`: its
    gates bind the words numbered from `s.next`. -/
def aesInvSboxB (ins : Nat → Nat) (s : LetSt w) : LetSt w :=
  ⟨s.next + 160, (aesInvSboxGates.map (AesGate.toWExp w (relocWire ins s.next))).reverse ++ s.rev⟩

/-- The word of bit `b` of the inverse S-box value of a circuit whose gates bind the words
    from `base`. -/
def aesInvSboxOutW (base b : Nat) : Nat := base + (aesInvSboxOut b - 8)

/-- The inverse S-box circuit binds 160 words. -/
theorem aesInvSboxB_next (ins : Nat → Nat) (s : LetSt w) :
    (aesInvSboxB ins s).next = s.next + 160 := rfl

/-- An appended inverse S-box circuit extends the let-list. -/
theorem aesInvSboxB_ext (ins : Nat → Nat) (s : LetSt w) : s.Ext (aesInvSboxB ins s) := ⟨_, rfl⟩

/-- An appended inverse S-box circuit keeps the numbering of the let-list. -/
theorem aesInvSboxB_good {N : Nat} (ins : Nat → Nat) {s : LetSt w} (hs : s.Good N) :
    (aesInvSboxB ins s).Good N := by
  unfold LetSt.Good at *
  simp only [aesInvSboxB, List.length_append, List.length_reverse, List.length_map,
    aesInvSboxGates_length, hs]
  omega

/-- **The inverse S-box circuit in each lane**: where the words `ins i` hold at lane `l` the
    bits of the byte `x`, the output words of the appended circuit hold the bits of
    `invSbox x`. -/
theorem aesInvSboxB_spec {N : Nat} {ρ : Nat → BitVec w} {l : Nat} (hl : l < w) {s : LetSt w}
    (hs : s.Good N) (ins : Nat → Nat) (x : UInt8)
    (hx : ∀ i < 8, AesHolds N ρ l s (ins i) (x.toBitVec.getLsbD i)) (b : Nat) (hb : b < 8) :
    AesHolds N ρ l (aesInvSboxB ins s) (aesInvSboxOutW s.next b)
      ((AES128.invSbox x).toBitVec.getLsbD b) := by
  have hob : 8 ≤ aesInvSboxOut b ∧ aesInvSboxOut b < 168 := by
    simp only [aesInvSboxOut]
    omega
  refine ⟨by simp only [aesInvSboxB_next, aesInvSboxOutW]; omega, ?_⟩
  have hr : aesInvSboxOutW s.next b = relocWire ins s.next (aesInvSboxOut b) := by
    simp only [relocWire, aesInvSboxOutW, show ¬aesInvSboxOut b < 8 by omega, ite_false]
  unfold aesLane
  rw [show aesInvSboxB ins s = ⟨s.next + 160, _ ++ s.rev⟩ from rfl, LetSt.val_extend ρ hs,
    List.reverse_reverse, hr,
    evalLets_reloc_getLsbD w aesInvSboxGates aesInvSboxGates_wf ins s.next
      (fun i hi => (hx i hi).1) _ l hl _ (by rw [aesInvSboxGates_length]; omega),
    ← aesInvSboxGates_byte x b hb]
  have hf : (fun i : Fin 8 => (s.val N ρ (ins i.val)).getLsbD l) =
      fun i : Fin 8 => x.toBitVec.getLsbD i.val := funext fun i => (hx i.val i.isLt).2
  rw [hf]

/-- The inverse S-box circuits on the bytes of the words `F k 0, …, F k 7` for `k < n`,
    appended to `s` in order. -/
def aesInvSboxesB (F : Nat → Nat → Nat) : Nat → LetSt w → LetSt w
  | 0, s => s
  | n + 1, s => aesInvSboxB (F n) (aesInvSboxesB F n s)

/-- The `n` circuits of `aesInvSboxesB` bind `160 n` words. -/
theorem aesInvSboxesB_next (F : Nat → Nat → Nat) :
    ∀ (n : Nat) (s : LetSt w), (aesInvSboxesB F n s).next = s.next + 160 * n
  | 0, _ => rfl
  | n + 1, s => by
      simp only [aesInvSboxesB, aesInvSboxB_next, aesInvSboxesB_next F n s]
      ring

/-- Appended inverse S-box circuits extend the let-list. -/
theorem aesInvSboxesB_ext (F : Nat → Nat → Nat) :
    ∀ (n : Nat) (s : LetSt w), s.Ext (aesInvSboxesB F n s)
  | 0, s => LetSt.Ext.refl s
  | n + 1, s => (aesInvSboxesB_ext F n s).trans (aesInvSboxB_ext _ _)

/-- Appended inverse S-box circuits keep the numbering of the let-list. -/
theorem aesInvSboxesB_good {N : Nat} (F : Nat → Nat → Nat) :
    ∀ (n : Nat) {s : LetSt w}, s.Good N → (aesInvSboxesB F n s).Good N
  | 0, _, hs => hs
  | n + 1, _, hs => aesInvSboxB_good _ (aesInvSboxesB_good F n hs)

/-- **The inverse S-box circuits in each lane**: where the words `F k i` hold at lane `l` the
    bits of the bytes `X k`, the output words of circuit `k` hold the bits of
    `invSbox (X k)`. -/
theorem aesInvSboxesB_spec {N : Nat} {ρ : Nat → BitVec w} {l : Nat} (hl : l < w)
    (F : Nat → Nat → Nat) (X : Nat → UInt8) :
    ∀ (n : Nat) {s : LetSt w}, s.Good N →
      (∀ k < n, ∀ i < 8, AesHolds N ρ l s (F k i) ((X k).toBitVec.getLsbD i)) →
      ∀ k < n, ∀ b < 8,
        AesHolds N ρ l (aesInvSboxesB F n s) (aesInvSboxOutW (s.next + 160 * k) b)
          ((AES128.invSbox (X k)).toBitVec.getLsbD b)
  | 0, _, _, _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | n + 1, s, hs, hx, k, hk, b, hb => by
      have hsn := aesInvSboxesB_good F n hs
      have hext := aesInvSboxesB_ext F n s
      by_cases hkn : k < n
      · exact (aesInvSboxesB_spec hl F X n hs (fun k' hk' => hx k' (by omega)) k hkn b
          hb).ext hsn (aesInvSboxB_good _ hsn) (aesInvSboxB_ext _ _)
      · obtain rfl : k = n := by omega
        have h := aesInvSboxB_spec hl hsn (F k) (X k)
          (fun i hi => (hx k (by omega) i hi).ext hs hsn hext) b hb
        rwa [aesInvSboxesB_next] at h

/-! ## 3. The inverse round functions on bits -/

/-- The byte position read by byte `k` (row `k mod 4`, column `k / 4`) after `InvShiftRows`:
    row `r`, column `c - r` modulo 4. -/
def aesInvSrc (k : Nat) : Nat := 4 * ((k / 4 + 4 - k % 4) % 4) + k % 4

/-- The byte position after `InvShiftRows` is a byte position. -/
theorem aesInvSrc_lt (k : Nat) : aesInvSrc k < 16 := by
  unfold aesInvSrc
  omega

/-- `InvShiftRows` as a renaming of bytes. -/
theorem invShiftRows_apply (S : AES128.State) (k : Fin 16) :
    AES128.invShiftRows S k = S ⟨aesInvSrc k.val, aesInvSrc_lt _⟩ := rfl

/-- The constant of GF(2⁸) of column offset `j` of the matrix of `InvMixColumns`: `{0e}`,
    `{0b}`, `{0d}`, `{09}`. -/
def invMixMul : Nat → UInt8 → UInt8
  | 0 => AES128.mulE
  | 1 => AES128.mulB
  | 2 => AES128.mulD
  | _ => AES128.mul9

/-- The bits of a byte whose exclusive or is bit `b` of its product by the constant of column
    offset `j`. -/
def invMixSrc (j b : Nat) : List Nat :=
  (List.range 8).filter fun b' => ((invMixMul j) ((1 : UInt8) <<< b'.toUInt8)).toBitVec.getLsbD b

/-- The bits of the products by the constants of `InvMixColumns`, checked on each byte. -/
theorem invMixMul_getLsbD_table : ∀ j : Fin 4, ∀ x : Fin 256, ∀ b : Fin 8,
    ((invMixMul j.val) (UInt8.ofNat x.val)).toBitVec.getLsbD b.val =
      (invMixSrc j.val b.val).foldr
        (fun b' acc => (UInt8.ofNat x.val).toBitVec.getLsbD b' ^^ acc) false := by
  decide +kernel

/-- Bit `b` of the product of a byte by the constant of column offset `j < 4`. -/
theorem invMixMul_getLsbD (j : Nat) (hj : j < 4) (u : UInt8) (b : Nat) (hb : b < 8) :
    ((invMixMul j) u).toBitVec.getLsbD b =
      (invMixSrc j b).foldr (fun b' acc => u.toBitVec.getLsbD b' ^^ acc) false := by
  have h := invMixMul_getLsbD_table ⟨j, hj⟩ ⟨u.toNat, u.toNat_lt⟩ ⟨b, hb⟩
  simpa only [UInt8.ofNat_toNat] using h

/-- Byte `k` of `InvMixColumns`, at row `r = k mod 4` and column `c = k / 4`: the products of
    the bytes `(r + j, c)` by the constants of column offset `j`. -/
theorem invMixColumns_apply (T : AES128.State) (k : Fin 16) :
    AES128.invMixColumns T k =
      invMixMul 0 (aesSb T (4 * (k.val / 4) + k.val % 4)) ^^^
        invMixMul 1 (aesSb T (4 * (k.val / 4) + (k.val % 4 + 1) % 4)) ^^^
        invMixMul 2 (aesSb T (4 * (k.val / 4) + (k.val % 4 + 2) % 4)) ^^^
        invMixMul 3 (aesSb T (4 * (k.val / 4) + (k.val % 4 + 3) % 4)) := by
  rw [← UInt8.toBitVec_inj]
  fin_cases k <;>
    simp [AES128.invMixColumns, AES128.invMixColumn, AES128.stateGet, invMixMul, aesSb] <;>
    ac_rfl

/-- The planes whose exclusive or is the plane `p = 8 k + b` of `InvMixColumns`, byte `k` at
    row `r` and column `c`: bit `b'` of byte `(r + j, c)` for `b' ∈ invMixSrc j b`. -/
def aesImcSrc (p : Nat) : List Nat :=
  (List.range 4).flatMap fun j =>
    (invMixSrc j (p % 8)).map fun b' => 8 * (4 * (p / 8 / 4) + (p / 8 % 4 + j) % 4) + b'

/-- A fold of exclusive ors over an append. -/
theorem foldr_xor_append (f : Nat → Bool) (L₁ L₂ : List Nat) :
    (L₁ ++ L₂).foldr (fun i acc => f i ^^ acc) false =
      (L₁.foldr (fun i acc => f i ^^ acc) false ^^ L₂.foldr (fun i acc => f i ^^ acc) false) := by
  induction L₁ with
  | nil => simp
  | cons a L ih => simp [ih]

/-- **`InvMixColumns` on bits**: bit `p % 8` of byte `p / 8` of `InvMixColumns T` is the
    exclusive or of the bits of `T` at the planes `aesImcSrc p`. -/
theorem invMixColumns_getLsbD (T : AES128.State) (p : Nat) (hp : p < 128) :
    (aesSb (AES128.invMixColumns T) (p / 8)).toBitVec.getLsbD (p % 8) =
      (aesImcSrc p).foldr
        (fun q acc => (aesSb T (q / 8)).toBitVec.getLsbD (q % 8) ^^ acc) false := by
  obtain ⟨k, b, hk, hb, rfl⟩ : ∃ k b, k < 16 ∧ b < 8 ∧ p = 8 * k + b :=
    ⟨p / 8, p % 8, by omega, by omega, by omega⟩
  have hdiv : (8 * k + b) / 8 = k := by omega
  have hmod : (8 * k + b) % 8 = b := by omega
  have hpiece : ∀ j m, ((invMixSrc j b).map fun b' => 8 * m + b').foldr
      (fun q acc => (aesSb T (q / 8)).toBitVec.getLsbD (q % 8) ^^ acc) false =
      (invMixSrc j b).foldr (fun b' acc => (aesSb T m).toBitVec.getLsbD b' ^^ acc) false := by
    intro j m
    rw [List.foldr_map]
    apply aes_foldr_xor_congr
    intro b' hb'
    have h8 : b' < 8 := by
      simp only [invMixSrc, List.mem_filter, List.mem_range] at hb'
      exact hb'.1
    simp only [show (8 * m + b') / 8 = m by omega, show (8 * m + b') % 8 = b' by omega]
  have hS : aesSb (AES128.invMixColumns T) k = AES128.invMixColumns T ⟨k, hk⟩ := by
    simp [aesSb, hk]
  simp only [aesImcSrc, hdiv, hmod, show List.range 4 = [0, 1, 2, 3] from rfl,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, foldr_xor_append, hpiece, hS,
    invMixColumns_apply, UInt8.toBitVec_xor, BitVec.getLsbD_xor,
    invMixMul_getLsbD 0 (by decide) _ b hb, invMixMul_getLsbD 1 (by decide) _ b hb,
    invMixMul_getLsbD 2 (by decide) _ b hb, invMixMul_getLsbD 3 (by decide) _ b hb,
    Nat.add_zero, Nat.mod_mod, Bool.xor_assoc]

/-! ## 4. A round of the inverse cipher on planes -/

/-- The round of the inverse cipher, or its final round when `final` holds. -/
def aesInvRoundSpec (final : Bool) (s rk : AES128.State) : AES128.State :=
  if final then AES128.aesInvFinalRound s rk else AES128.aesInvRound s rk

/-- The number of words of a round of the inverse cipher before its output planes. -/
def aesInvRoundOff (final : Bool) : Nat := if final then 2560 else 2688

/-- **A round of the inverse cipher appended to a let-list**: the inverse S-box circuits on the
    bytes of the state words `sw` after `InvShiftRows`, the exclusive ors of `AddRoundKey` at the
    round-key words `kw`, and, unless `final` holds, the exclusive ors of `InvMixColumns`. Output
    plane `p` binds the word numbered `s.next + aesInvRoundOff final + p`. -/
def aesInvRoundB (final : Bool) (sw kw : Nat → Nat) (s : LetSt w) : LetSt w :=
  let s1 := aesInvSboxesB (fun k i => sw (8 * aesInvSrc k + i)) 16 s
  let s2 := aesXorsB (fun p => [aesInvSboxOutW (s.next + 160 * (p / 8)) (p % 8), kw p]) 128 s1
  if final then s2 else aesXorsB (fun p => (aesImcSrc p).map fun q => s1.next + q) 128 s2

/-- **A round of the inverse cipher on planes in each lane**: where the state words `sw` and
    the round-key words `kw` hold at lane `l` the bits of `S` and `K`, the output planes of the
    appended round hold the bits of the round. -/
theorem aesInvRoundB_spec {N : Nat} {ρ : Nat → BitVec w} {l : Nat} (hl : l < w) (final : Bool)
    (sw kw : Nat → Nat) (S K : AES128.State) {s : LetSt w} (hs : s.Good N)
    (hsw : ∀ p < 128, AesHolds N ρ l s (sw p) ((aesSb S (p / 8)).toBitVec.getLsbD (p % 8)))
    (hkw : ∀ p < 128, AesHolds N ρ l s (kw p) ((aesSb K (p / 8)).toBitVec.getLsbD (p % 8))) :
    (aesInvRoundB final sw kw s).Good N ∧ s.Ext (aesInvRoundB final sw kw s) ∧
      ∀ p < 128, AesHolds N ρ l (aesInvRoundB final sw kw s)
        (s.next + aesInvRoundOff final + p)
        ((aesSb (aesInvRoundSpec final S K) (p / 8)).toBitVec.getLsbD (p % 8)) := by
  set F : Nat → Nat → Nat := fun k i => sw (8 * aesInvSrc k + i) with hF
  set s1 := aesInvSboxesB F 16 s with hs1def
  have hs1 : s1.Good N := aesInvSboxesB_good F 16 hs
  have hext1 : s.Ext s1 := aesInvSboxesB_ext F 16 s
  have hn1 : s1.next = s.next + 2560 := by rw [hs1def, aesInvSboxesB_next]
  have hsb := aesInvSboxesB_spec hl F (fun k => aesSb S (aesInvSrc k)) 16 hs
    (fun k hk i hi => by
      have h := hsw (8 * aesInvSrc k + i) (by have := aesInvSrc_lt k; omega)
      rwa [show (8 * aesInvSrc k + i) / 8 = aesInvSrc k by omega,
        show (8 * aesInvSrc k + i) % 8 = i by omega] at h)
  rw [← hs1def] at hsb
  set T := AES128.addRoundKey (AES128.invSubBytes (AES128.invShiftRows S)) K with hTdef
  have hT : ∀ k < 16, aesSb T k = AES128.invSbox (aesSb S (aesInvSrc k)) ^^^ aesSb K k := by
    intro k hk
    simp [hTdef, aesSb, hk, aesInvSrc_lt, AES128.addRoundKey, AES128.invSubBytes,
      invShiftRows_apply]
  set G2 : Nat → List Nat := fun p => [aesInvSboxOutW (s.next + 160 * (p / 8)) (p % 8), kw p]
    with hG2
  set s2 := aesXorsB G2 128 s1 with hs2def
  have hs2 : s2.Good N := aesXorsB_good G2 128 hs1
  have hext2 : s1.Ext s2 := aesXorsB_ext G2 128 s1
  have hn2 : s2.next = s.next + 2688 := by rw [hs2def, aesXorsB_next, hn1]
  have hark : ∀ p < 128, AesHolds N ρ l s2 (s1.next + p)
      ((aesSb T (p / 8)).toBitVec.getLsbD (p % 8)) := by
    intro p hp
    have hmem : ∀ k < 128, ∀ i ∈ G2 k, AesHolds N ρ l s1 i (aesLane N ρ l s1 i) := by
      intro k hk i hi
      simp only [hG2, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact ⟨(hsb (k / 8) (by omega) (k % 8) (by omega)).1, rfl⟩
      · exact ⟨((hkw k hk).ext hs hs1 hext1).1, rfl⟩
    have h := aesXorsB_spec hl G2 (aesLane N ρ l s1) 128 hs1 hmem p hp
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [hG2, List.foldr_cons, List.foldr_nil, Bool.xor_false,
      (hsb (p / 8) (by omega) (p % 8) (by omega)).2, ((hkw p hp).ext hs hs1 hext1).2,
      hT (p / 8) (by omega), UInt8.toBitVec_xor, BitVec.getLsbD_xor]
  cases final
  · set G3 : Nat → List Nat := fun p => (aesImcSrc p).map fun q => s1.next + q with hG3
    have hlt : ∀ p < 128, ∀ q ∈ aesImcSrc p, q < 128 := by
      intro p hp q hq
      simp only [aesImcSrc, invMixSrc, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter] at hq
      omega
    have hmem : ∀ k < 128, ∀ i ∈ G3 k, AesHolds N ρ l s2 i (aesLane N ρ l s2 i) := by
      intro k hk i hi
      simp only [hG3, List.mem_map] at hi
      obtain ⟨q, hq, rfl⟩ := hi
      exact ⟨(hark q (hlt k hk q hq)).1, rfl⟩
    have h3g := aesXorsB_good G3 128 hs2
    have h3e := aesXorsB_ext G3 128 s2
    refine ⟨h3g, hext1.trans (hext2.trans h3e), fun p hp => ?_⟩
    have h := aesXorsB_spec hl G3 (aesLane N ρ l s2) 128 hs2 hmem p hp
    rw [hn2] at h
    refine ⟨h.1, h.2.trans ?_⟩
    rw [hG3, List.foldr_map]
    simp only [aesInvRoundSpec, Bool.false_eq_true, ite_false, AES128.aesInvRound, ← hTdef,
      invMixColumns_getLsbD T p hp]
    exact aes_foldr_xor_congr _ _ _ fun q hq => (hark q (hlt p hp q hq)).2
  · refine ⟨hs2, hext1.trans hext2, fun p hp => ?_⟩
    have h := hark p hp
    rw [hn1] at h
    exact h

end CatCrypt.Crypto.SecureCompilation.HashTemplate
