/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.CurveTemplate.MontLadder

/-!
# X25519 on bytes as a template kernel

The X25519 kernel of the curve template (`CurveTemplate.MontLadder`) with the byte interface of
the linked X25519 record: the secret key and the u-coordinate as two arrays of `32` words, one
byte per word, and the result as `32` byte words written over the secret-key array. A region
kernel has no local array, so the kernel works in the secret-key array: after the secret key
has been read, words `0 .. 3` hold the clamped scalar, words `4 .. 27` the ladder state (six
field elements of four limbs) and words `28 .. 31` the four limbs of the u-coordinate.

The kernel is a template program over a field record `lo : LimbBlocks 4`:

1. the four scalar words, each packed from eight bytes, then clamped (RFC 7748 §5: bits `0`,
   `1`, `2` and `255` cleared, bit `254` set);
2. the four limbs of the u-coordinate: the bytes with bit `255` masked, one comparison pass
   that computes bit `255` of `u + 19` (`u ≥ p` exactly when it is set), and one pass that adds
   `19` when it is set and drops bit `255`, packing the bytes into limbs;
3. the ladder loop and the chain `x25519Chain` of the template on the state;
4. the `32` bytes of slot `t` stored over the array.

The ladder and the chain are those of `MontLadder`, restated for a state held at an offset of a
longer array (`encAt`), with the scalar words read from the same array.

## Main definitions

* `encAt`: the array `A` with the limbs of a ladder state written from index `b`.
* `loadStAt`, `storeStAt`, `stepBodyAtP`, `bitStepAtP`, `initBodyAtP`, `ladderThenP`,
  `fopBodyAtP`, `chainThenP`: the template pieces at a state held from index `b` of an array
  of `N` words.
* `bytePassK`, `limbsPassK`, `flagPassK`, `clampK`, `bytesK`, `unpackLimbsK`: the byte code,
  with the word functions `bytePassW`, `limbsPassW`, `flagW`, `clampW`, `bytesW`.
* `skLimbsW`, `pkLimbsW`, `keyW`, `outW`: the clamped scalar words, the reduced limbs of the
  u-coordinate and the output bytes as word functions of the inputs.
* `x25519BytesBody`: the kernel.

## Main results

* `encAt_encAt`, `storeVal_encAt`: a state written over a state at the same offset, and a store
  of one slot.
* `ladderThenP_denote`, `chainThenP_denote`: the ladder loop and the chain on a state at an
  offset.
* `x25519BytesBody_value`, `x25519BytesBody_value_inv`: at every record with a block square,
  the kernel returns the bytes `outW` of slot `t` of `x25519Out a24 (keyW SK) u`, which is
  `x2 · z2⁻¹` of `ladderOut a24 (keyW SK) u` at the prime `2^255 - 19`, for every `u` whose
  limbs are `pkLimbsW PK`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Bytes

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt
open CatCrypt.Crypto.SecureCompilation.VIR.FieldDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.BlockLoweringCPS
open CatCrypt.Crypto.SecureCompilation.VIR.MultiBlockLowering
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Curve25519 (w64 MC lk bindK
  bindK_denote eBin eBin_denote Pres Pres.id Pres.comp)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Curve25519 renaming eConst → wConst
open CatCrypt.Crypto.SecureCompilation.VIR.FieldDialectBlockDescent (pullV)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont (Rn)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbs
open CatCrypt.Crypto.SecureCompilation.VIR.EllipticCurveDialect.JacLower (vAt eAdd eSub eMul eSq)
open CatCrypt.Crypto.SecureCompilation.CurveTemplate.MontLadder

variable {p : Nat}

/-! ## 1. A ladder state at an offset of an array -/

section Offset

variable {N n : Nat}

/-- **The state encoding at an offset**: the array `A` with the limbs `E` of
    `u, x2, z2, x3, z3, t` written from index `b`. -/
def encAt (E : ZMod p → ListDenote (Rn n)) (b : Nat) (s : LadderState p)
    (A : Fin N → BitVec 64) : Fin N → BitVec 64 :=
  storeChunks n A b [E s.u, E s.x2, E s.z2, E s.x3, E s.z3, E s.t]

/-- The words at and past the last written index keep their value. -/
theorem storeChunks_get_past (n i : Nat) :
    ∀ (Ls : List (ListDenote (Rn n))) (o : Fin N → BitVec 64) (j : Nat),
      j + n * Ls.length ≤ i → i < N → stackGet (storeChunks n o j Ls) i = stackGet o i
  | [], _, _, _, _ => rfl
  | L :: Ls, o, j, hji, hi => by
      have hl : n * (L :: Ls).length = n + n * Ls.length := by
        simp only [List.length_cons, Nat.mul_succ]; omega
      change stackGet (storeChunks n (storeVal o j L) (j + n) Ls) i = _
      rw [storeChunks_get_past n i Ls _ (j + n) (by omega) hi]
      exact storeVal_get_past o i j L (by omega) hi

/-- The chunk `k` of `encAt E b s A`. -/
theorem arrLimbs_encAt (E : ZMod p → ListDenote (Rn n)) (b : Nat) (s : LadderState p)
    (A : Fin N → BitVec 64) (k : Nat) (hk : k < 6) (hN : b + 6 * n ≤ N) :
    arrLimbs (encAt E b s A) n (b + k * n)
      = [E s.u, E s.x2, E s.z2, E s.x3, E s.z3, E s.t][k] :=
  arrLimbs_storeChunks n _ A b k _ (by simpa using hk) rfl (by simp; omega)

/-- The chunk at a slot of `encAt E b s A` holds the limbs of the element at that slot. -/
theorem arrLimbs_encAt_slot (E : ZMod p → ListDenote (Rn n)) (b : Nat) (hN : b + 6 * n ≤ N)
    (s : LadderState p) (A : Fin N → BitVec 64) (i : Slot) :
    arrLimbs (encAt E b s A) n (b + i.idx * n) = E (s.get i) := by
  cases i <;> exact arrLimbs_encAt E b s A _ (by decide) hN

/-- The words below the offset keep their value. -/
theorem stackGet_encAt_lt (E : ZMod p → ListDenote (Rn n)) (b : Nat) (s : LadderState p)
    (A : Fin N → BitVec 64) (i : Nat) (hi : i < b) (hN : b + 6 * n ≤ N) :
    stackGet (encAt E b s A) i = stackGet A i :=
  storeChunks_get_lt n i _ A b hi (by simp; omega)

/-- The words past the state keep their value. -/
theorem stackGet_encAt_past (E : ZMod p → ListDenote (Rn n)) (b : Nat) (s : LadderState p)
    (A : Fin N → BitVec 64) (i : Nat) (hi : b + 6 * n ≤ i) (hiN : i < N) :
    stackGet (encAt E b s A) i = stackGet A i :=
  storeChunks_get_past n i _ A b (by simp; omega) hiN

/-- Two arrays with the same six chunks from index `b` and the same words outside them are
    equal. -/
theorem arrAt_ext (b : Nat) (A B : Fin N → BitVec 64)
    (h6 : ∀ k, k < 6 → arrLimbs A n (b + k * n) = arrLimbs B n (b + k * n))
    (hout : ∀ i, i < N → (i < b ∨ b + 6 * n ≤ i) → stackGet A i = stackGet B i) : A = B := by
  funext i
  rw [← stackGet_id A i, ← stackGet_id B i]
  by_cases hi : i.val < b ∨ b + 6 * n ≤ i.val
  · exact hout _ i.isLt hi
  · have hn : 0 < n := by omega
    have hk : (i.val - b) / n < 6 := Nat.div_lt_of_lt_mul (by omega)
    have e : b + (i.val - b) / n * n + (i.val - b) % n = i.val := by
      have := Nat.div_add_mod' (i.val - b) n
      omega
    have := stackGet_eq_of_arrLimbs A B n _ (h6 _ hk) ((i.val - b) % n) (Nat.mod_lt _ hn)
    rwa [e] at this

/-- **A state written over a state at the same offset** replaces it. -/
theorem encAt_encAt (E : ZMod p → ListDenote (Rn n)) (b : Nat) (hN : b + 6 * n ≤ N)
    (s s' : LadderState p) (A : Fin N → BitVec 64) :
    encAt E b s (encAt E b s' A) = encAt E b s A := by
  refine arrAt_ext (n := n) b _ _ (fun k hk => ?_) (fun i hi hout => ?_)
  · rw [arrLimbs_encAt E b s _ k hk hN, arrLimbs_encAt E b s A k hk hN]
  · rcases hout with h | h
    · rw [stackGet_encAt_lt E b s _ i h hN, stackGet_encAt_lt E b s A i h hN,
        stackGet_encAt_lt E b s' A i h hN]
    · rw [stackGet_encAt_past E b s _ i h hi, stackGet_encAt_past E b s A i h hi,
        stackGet_encAt_past E b s' A i h hi]

/-- The chunk list of `s.set i v`: the limbs of `v` at the slot `i`, those of `s` elsewhere. -/
theorem chunks_set (E : ZMod p → ListDenote (Rn n)) (s : LadderState p) (i : Slot) (v : ZMod p)
    (k : Nat) (hk : k < 6) :
    [E (s.set i v).u, E (s.set i v).x2, E (s.set i v).z2, E (s.set i v).x3, E (s.set i v).z3,
        E (s.set i v).t][k]
      = if k = i.idx then E v else [E s.u, E s.x2, E s.z2, E s.x3, E s.z3, E s.t][k] := by
  interval_cases k <;> cases i <;> rfl

/-- **A store of the limbs of `v` at a slot** of `encAt E b s A` gives
    `encAt E b (s.set i v) A`. -/
theorem storeVal_encAt (E : ZMod p → ListDenote (Rn n)) (b : Nat) (hN : b + 6 * n ≤ N)
    (s : LadderState p) (A : Fin N → BitVec 64) (i : Slot) (v : ZMod p) :
    storeVal (encAt E b s A) (b + i.idx * n) (E v) = encAt E b (s.set i v) A := by
  have hi := i.idx_mul_add_le (n := n)
  refine arrAt_ext (n := n) b _ _ (fun k hk => ?_) (fun j hj hout => ?_)
  · rw [arrLimbs_encAt E b (s.set i v) A k hk hN, chunks_set E s i v k hk]
    have hk6 : (k + 1) * n ≤ 6 * n := Nat.mul_le_mul_right n hk
    rw [Nat.succ_mul] at hk6
    split_ifs with hki
    · subst hki
      exact arrLimbs_storeVal _ _ _ (by omega)
    · rw [← arrLimbs_encAt E b s A k hk hN]
      refine arrLimbs_congr _ _ n (b + k * n) fun j h₁ h₂ => ?_
      rcases Nat.lt_or_gt_of_ne hki with hlt | hlt
      · have hle : (k + 1) * n ≤ i.idx * n := Nat.mul_le_mul_right n hlt
        rw [Nat.succ_mul] at hle
        exact storeVal_get_lt _ j _ _ (by omega) (by omega)
      · have hle : (i.idx + 1) * n ≤ k * n := Nat.mul_le_mul_right n hlt
        rw [Nat.succ_mul] at hle
        exact storeVal_get_past _ j _ _ (by omega) (by omega)
  · rcases hout with h | h
    · rw [storeVal_get_lt _ j _ _ (by omega) (by omega), stackGet_encAt_lt E b s A j h hN,
        stackGet_encAt_lt E b _ A j h hN]
    · rw [storeVal_get_past _ j _ _ (by omega) hj, stackGet_encAt_past E b s A j h hj,
        stackGet_encAt_past E b _ A j h hj]

/-- The loads of the six elements of a state held from index `b` of the array `a`. -/
def loadStAt {bs : List JasminTy} {Δ : Ctxt jasminDialect} (b : Nat) (a : Var Δ (arrTy N))
    (k : ∀ {Δ' : Ctxt jasminDialect}, Ctxt.Hom Δ Δ' → LimbSt n Δ' → MC Δ' bs) : MC Δ bs :=
  loadLimbs n (b + 0 * n) a fun r₀ h₀ =>
  loadLimbs n (b + 1 * n) (r₀ a) fun r₁ h₁ =>
  loadLimbs n (b + 2 * n) (r₁ (r₀ a)) fun r₂ h₂ =>
  loadLimbs n (b + 3 * n) (r₂ (r₁ (r₀ a))) fun r₃ h₃ =>
  loadLimbs n (b + 4 * n) (r₃ (r₂ (r₁ (r₀ a)))) fun r₄ h₄ =>
  loadLimbs n (b + 5 * n) (r₄ (r₃ (r₂ (r₁ (r₀ a))))) fun r₅ h₅ =>
  k (fun v => r₅ (r₄ (r₃ (r₂ (r₁ (r₀ v))))))
    ⟨fun v => r₅ (r₄ (r₃ (r₂ (r₁ (h₀ v))))), fun v => r₅ (r₄ (r₃ (r₂ (h₁ v)))),
      fun v => r₅ (r₄ (r₃ (h₂ v))), fun v => r₅ (r₄ (h₃ v)), fun v => r₅ (h₄ v), h₅⟩

/-- The loads of `encAt E b s A` give a limb state that holds `s`. -/
theorem loadStAt_denote {bs : List JasminTy} (E : ZMod p → ListDenote (Rn n)) (b : Nat)
    (hN : b + 6 * n ≤ N) (hNlt : N < 2 ^ 64) {Δ : Ctxt jasminDialect} (a : Var Δ (arrTy N))
    (k : ∀ {Δ' : Ctxt jasminDialect}, Ctxt.Hom Δ Δ' → LimbSt n Δ' → MC Δ' bs)
    (W : Valuation Δ) (G : ListDenote bs) (s : LadderState p) (A : Fin N → BitVec 64)
    (ha : a.lookup W = encAt E b s A)
    (hk : ∀ {Δ' : Ctxt jasminDialect} (r : Ctxt.Hom Δ Δ') (h : LimbSt n Δ')
      (W' : Valuation Δ'), Pres r W W' → h.Holds E W' s → (k r h).denote W' = G) :
    (loadStAt b a k).denote W = G := by
  refine loadLimbs_denote n (b + 0 * n) a _ W G (by omega) fun r₀ h₀ W₀ p₀ e₀ => ?_
  refine loadLimbs_denote n (b + 1 * n) _ _ W₀ G (by omega) fun r₁ h₁ W₁ p₁ e₁ => ?_
  refine loadLimbs_denote n (b + 2 * n) _ _ W₁ G (by omega) fun r₂ h₂ W₂ p₂ e₂ => ?_
  refine loadLimbs_denote n (b + 3 * n) _ _ W₂ G (by omega) fun r₃ h₃ W₃ p₃ e₃ => ?_
  refine loadLimbs_denote n (b + 4 * n) _ _ W₃ G (by omega) fun r₄ h₄ W₄ p₄ e₄ => ?_
  refine loadLimbs_denote n (b + 5 * n) _ _ W₄ G (by omega) fun r₅ h₅ W₅ p₅ e₅ => ?_
  have q₅ : Pres r₅ W₄ W₅ := p₅
  have q₄ : Pres (fun v => r₅ (r₄ v)) W₃ W₅ := Pres.comp p₄ p₅
  have q₃ : Pres (fun v => r₅ (r₄ (r₃ v))) W₂ W₅ := Pres.comp p₃ q₄
  have q₂ : Pres (fun v => r₅ (r₄ (r₃ (r₂ v)))) W₁ W₅ := Pres.comp p₂ q₃
  have q₁ : Pres (fun v => r₅ (r₄ (r₃ (r₂ (r₁ v))))) W₀ W₅ := Pres.comp p₁ q₂
  refine hk _ _ W₅ (Pres.comp p₀ q₁) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (pullV_comp_pres q₁ h₀).trans (e₀.trans ?_)
    rw [ha]; exact arrLimbs_encAt E b s A 0 (by omega) hN
  · refine (pullV_comp_pres q₂ h₁).trans (e₁.trans ?_)
    rw [p₀ a, ha]; exact arrLimbs_encAt E b s A 1 (by omega) hN
  · refine (pullV_comp_pres q₃ h₂).trans (e₂.trans ?_)
    rw [p₁ _, p₀ a, ha]; exact arrLimbs_encAt E b s A 2 (by omega) hN
  · refine (pullV_comp_pres q₄ h₃).trans (e₃.trans ?_)
    rw [p₂ _, p₁ _, p₀ a, ha]; exact arrLimbs_encAt E b s A 3 (by omega) hN
  · refine (pullV_comp_pres q₅ h₄).trans (e₄.trans ?_)
    rw [p₃ _, p₂ _, p₁ _, p₀ a, ha]; exact arrLimbs_encAt E b s A 4 (by omega) hN
  · refine e₅.trans ?_
    rw [p₄ _, p₃ _, p₂ _, p₁ _, p₀ a, ha]; exact arrLimbs_encAt E b s A 5 (by omega) hN

/-- The stores of the six limb vectors into the array `o` from index `b`. -/
def storeStAt {Δ : Ctxt jasminDialect} (b : Nat) (o : Var Δ (arrTy N)) (h : LimbSt n Δ) :
    MC Δ [arrTy N] :=
  storeHoms b (fun v => v) o h.list

/-- The stores of a limb state that holds `s` write `s` from index `b` of the array. -/
theorem storeStAt_denote (E : ZMod p → ListDenote (Rn n)) (b : Nat) (hN : b + 6 * n ≤ N)
    (hNlt : N < 2 ^ 64) {Δ : Ctxt jasminDialect} (o : Var Δ (arrTy N)) (h : LimbSt n Δ)
    (W : Valuation Δ) (s : LadderState p) (hh : h.Holds E W s) :
    (storeStAt b o h).denote W = .cons (encAt E b s (o.lookup W)) .nil := by
  rw [storeStAt, storeHoms_denote hNlt h.list b _ o W (by simp [LimbSt.list]; omega)]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hh
  change (HVector.cons (storeChunks n (o.lookup W) b
    [pullV h.u W, pullV h.x2 W, pullV h.z2 W, pullV h.x3 W, pullV h.z3 W, pullV h.t W]) .nil :
      ListDenote [arrTy N]) = _
  rw [h1, h2, h3, h4, h5, h6, encAt]

/-- The scalar bit of iteration `i` depends only on the words `0 .. 3`. -/
theorem scalarBitAt_congr {M M' : Nat} (A : Fin M → BitVec 64) (B : Fin M' → BitVec 64)
    (h : ∀ j, j < 4 → stackGet A j = stackGet B j) (i : Nat) :
    scalarBitAt A i = scalarBitAt B i := by
  simp only [scalarBitAt, bitShW, bitSelW, h 0 (by omega), h 1 (by omega), h 2 (by omega),
    h 3 (by omega)]

/-- The ladder state `ladderOut` depends only on the words `0 .. 3` of the scalar array. -/
theorem ladderOut_congr (a24 : ZMod p) {M M' : Nat} (A : Fin M → BitVec 64)
    (B : Fin M' → BitVec 64) (h : ∀ j, j < 4 → stackGet A j = stackGet B j) (u : ZMod p) :
    ladderOut a24 A u = ladderOut a24 B u := by
  simp only [ladderOut, scalarBitAt_congr A B h]

/-- A fold in `Option` of a step that maps the encoding `e` of a state to the encoding of `F` at
    that state is `some` of the encoding of the pure fold of `F`. -/
theorem foldlM_enc {α : Type} (e : LadderState p → Fin N → BitVec 64)
    (f : ListDenote [arrTy N] → α → Option (ListDenote [arrTy N]))
    (F : LadderState p → α → LadderState p)
    (hf : ∀ s i, f (HVector.cons (e s) .nil) i
      = some (HVector.cons (e (F s i)) .nil : ListDenote [arrTy N])) :
    ∀ (l : List α) (s : LadderState p),
      List.foldlM (m := Option) f (HVector.cons (e s) .nil : ListDenote [arrTy N]) l
        = some (HVector.cons (e (l.foldl F s)) .nil : ListDenote [arrTy N])
  | [], _ => rfl
  | i :: l, s => by
      rw [List.foldlM_cons, hf]
      exact foldlM_enc e f F hf l (F s i)

end Offset

/-! ## 2. The ladder and the chain on a state at an offset -/

section Template

variable {N n : Nat} (lo : LimbBlocks n)

/-- **The ladder step in place** on the state held from index `b` of `w`, at the bit word
    `bit`: the loads, the mask `0 - bit`, the swap, the double-and-add of `lo` at `a24`, the swap
    back, and the stores into `w`. -/
def stepBodyAtP (a24 : ZMod p) (b : Nat) {Δ : Ctxt jasminDialect} (w : Var Δ (arrTy N))
    (bit : Var Δ w64) : MC Δ [arrTy N] :=
  loadStAt b w fun r₀ h₀ =>
  bindK (wConst 0) fun r₁ z =>
  bindK (eBin .sub z (r₁ (r₀ bit))) fun r₂ c =>
  cswapSt c ((h₀.map r₁).map r₂) fun r₃ h₁ =>
  daddSt lo a24 h₁ fun r₄ h₂ =>
  cswapSt (r₄ (r₃ c)) h₂ fun r₅ h₃ =>
  storeStAt b (r₅ (r₄ (r₃ (r₂ (r₁ (r₀ w)))))) h₃

/-- **One iteration of the loop** on the array `w`, which holds the scalar words at `0 .. 3`
    and the state from index `b`: the bit `scalarBitAt` of iteration `i` read from `w` by
    `scalarBitK`, then `stepBodyAtP` at that bit. -/
def bitStepAtP (a24 : ZMod p) (b : Nat) {Δ : Ctxt jasminDialect} (w : Var Δ (arrTy N))
    (i : Var Δ w64) : MC Δ [arrTy N] :=
  scalarBitK w i fun r bw => stepBodyAtP lo a24 b (r w) bw

/-- The initial state from the `n` words of `ua` at index `ju`, stored from index `b` of `o`. -/
def initBodyAtP {M : Nat} (ju b : Nat) {Δ : Ctxt jasminDialect} (ua : Var Δ (arrTy M))
    (o : Var Δ (arrTy N)) : MC Δ [arrTy N] :=
  loadLimbs n ju ua fun r₀ hu => initSt lo (p := p) hu fun r₁ h => storeStAt b (r₁ (r₀ o)) h

/-- **The ladder loop on one array with a continuation**: the array `w` holds the scalar words
    at `0 .. 3` and the `n` limbs of the base coordinate at `ju`; the initial state is stored
    from index `b`, then a counted loop of `255` iterations of `bitStepAtP` runs on the carried
    array; the continuation receives the renaming of the context and the final array. -/
def ladderThenP (a24 : ZMod p) (b ju : Nat) {us : List JasminTy} {Γ : Ctxt jasminDialect}
    (w : Var Γ (arrTy N))
    (K : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ (arrTy N) →
      NFProg jasminDialect Δ us) : NFProg jasminDialect Γ us :=
  nfThen (initBodyAtP lo (p := p) ju b w w) fun r vs =>
    .var (wConst 255) <|
    .forLoop .here (.cons vs.head.there .nil)
      (NFProg.ofCom (bitStepAtP lo a24 b .here (.there .here) |>.toComHead))
      (K (fun v => (r v).there.there) .here)

/-- A field operation between slots in place on the state held from index `b` of `w`. -/
def fopBodyAtP (b : Nat) (o : FOp) {Δ : Ctxt jasminDialect} (w : Var Δ (arrTy N)) :
    MC Δ [arrTy N] :=
  match o with
  | .sq a d =>
    loadLimbs n (b + a.idx * n) w fun r₀ ha =>
    (loweringOf lo).lowerRM (Γ := fctx p 1) (ts := fctx p 1) (appendHom ha nilHom) (sqProg p)
      fun r₁ vs => storeLimbs n (b + d.idx * n) (r₁ (r₀ w)) (hdHom (hvToHom vs))
  | .mul a c d =>
    loadLimbs n (b + a.idx * n) w fun r₀ ha =>
    loadLimbs n (b + c.idx * n) (r₀ w) fun r₁ hc =>
    (loweringOf lo).lowerRM (Γ := fctx p 2) (ts := fctx p 1)
      (appendHom (fun v => r₁ (ha v)) (appendHom hc nilHom)) (finProg p)
      fun r₂ vs => storeLimbs n (b + d.idx * n) (r₂ (r₁ (r₀ w))) (hdHom (hvToHom vs))

/-- **A chain on the state held from index `b` of `w`, with a continuation**: a field operation
    is `fopBodyAtP` in place; `sqn k` is a counted loop of `k` trips of `fopBodyAtP (.sq .t .t)`
    on the carried array. -/
def chainThenP (b : Nat) {us : List JasminTy} : (ops : List ChainOp) →
    {Γ : Ctxt jasminDialect} → Var Γ (arrTy N) →
    (∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ (arrTy N) →
      NFProg jasminDialect Δ us) → NFProg jasminDialect Γ us
  | [], _, w, K => K (fun v => v) w
  | .op o :: ops, _, w, K =>
    nfThen (fopBodyAtP lo (p := p) b o w) fun r vs =>
      chainThenP b ops vs.head fun r' w' => K (fun v => r' (r v)) w'
  | .sqn k :: ops, _, w, K =>
    .var (wConst k) <|
    .forLoop .here (.cons w.there .nil)
      (NFProg.ofCom (fopBodyAtP lo (p := p) b (.sq .t .t) .here |>.toComHead))
      (chainThenP b ops .here fun r' w' => K (fun v => r' v.there.there) w')

variable (enc : (loweringOf lo).Enc)
  (Good : ∀ {Γ : Ctxt fieldDialect} {t : FieldTy}, Expr fieldDialect Γ t → Prop)
  (hsq : (loweringOf lo).BlockSquare enc Good)
  (hA : ∀ {Γ : Ctxt fieldDialect} (a b : Var Γ (FieldTy.fp p)), Good (eAdd a b))
  (hS : ∀ {Γ : Ctxt fieldDialect} (a b : Var Γ (FieldTy.fp p)), Good (eSub a b))
  (hM : ∀ {Γ : Ctxt fieldDialect} (a b : Var Γ (FieldTy.fp p)), Good (eMul a b))
  (hQ : ∀ {Γ : Ctxt fieldDialect} (a : Var Γ (FieldTy.fp p)), Good (eSq a))
  (hC : ∀ {Γ : Ctxt fieldDialect} (c : ZMod p),
    Good (EllipticCurveDialect.JacLower.eConst (Γ := Γ) c))

include hsq hA hS hM hQ hC in
/-- The ladder step at a variable holding `encAt E b s A` and the bit word of `bit` returns
    `encAt E b (ladderStepF a24 bit s) A`. -/
theorem stepBodyAtP_value (a24 : ZMod p) (b : Nat) (hN : b + 6 * n ≤ N) (hNlt : N < 2 ^ 64)
    {Δ : Ctxt jasminDialect} (w : Var Δ (arrTy N)) (bv : Var Δ w64) (W : Valuation Δ)
    (s : LadderState p) (A : Fin N → BitVec 64) (bit : Bool)
    (hw : w.lookup W = encAt (encF lo enc p) b s A)
    (hb : bv.lookup W = BitVec.ofNat 64 bit.toNat) :
    (stepBodyAtP lo a24 b w bv).denote W
      = .cons (encAt (encF lo enc p) b (ladderStepF a24 bit s) A) .nil := by
  refine loadStAt_denote _ b hN hNlt w _ W _ s A hw fun r₀ h₀ W₀ p₀ hh₀ => ?_
  refine bindK_denote _ _ W₀ _ fun r₁ z W₁ p₁ hz => ?_
  refine bindK_denote _ _ W₁ _ fun r₂ c W₂ p₂ hc => ?_
  have hm : c.lookup W₂ = maskW bit :=
    hc.trans (congrArg₂ (fun x y : BitVec 64 => x - y) hz ((p₁ _).trans ((p₀ bv).trans hb)))
  refine cswapSt_denote _ bit c _ _ W₂ _ s hm ((hh₀.map p₁).map p₂)
    fun r₃ h₁ W₃ p₃ hh₁ => ?_
  refine daddSt_denote lo enc Good hsq a24 (daddProg_covered Good hA hS hM hQ hC a24) h₁ _ W₃ _
    _ hh₁ fun r₄ h₂ W₄ p₄ hh₂ => ?_
  refine cswapSt_denote _ bit _ h₂ _ W₄ _ _ ((p₄ _).trans ((p₃ c).trans hm)) hh₂
    fun r₅ h₃ W₅ p₅ hh₃ => ?_
  rw [storeStAt_denote _ b hN hNlt _ h₃ W₅ _ hh₃, p₅ _, p₄ _, p₃ _, p₂ _, p₁ _, p₀ w, hw,
    encAt_encAt _ b hN]
  rfl

include hsq hA hS hM hQ hC in
/-- One loop iteration on an array holding `encAt E b s T` (with `4 ≤ b`) at the index `iv`
    returns `encAt E b (ladderStepF a24 (scalarBitAt T iv) s) T`. -/
theorem bitStepAtP_value (a24 : ZMod p) (b : Nat) (hb4 : 4 ≤ b) (hN : b + 6 * n ≤ N)
    (hNlt : N < 2 ^ 64) {Δ : Ctxt jasminDialect} (w : Var Δ (arrTy N)) (i : Var Δ w64)
    (W : Valuation Δ) (T : Fin N → BitVec 64) (iv : Nat) (s : LadderState p)
    (hi : i.lookup W = BitVec.ofNat 64 iv) (hw : w.lookup W = encAt (encF lo enc p) b s T) :
    (bitStepAtP lo a24 b w i).denote W
      = .cons (encAt (encF lo enc p) b (ladderStepF a24 (scalarBitAt T iv) s) T) .nil := by
  refine scalarBitK_denote w i _ W _ (encAt (encF lo enc p) b s T) iv hw hi
    fun r bw W' pr hbw => ?_
  rw [scalarBitAt_congr _ T (fun j hj => stackGet_encAt_lt _ b s T j (by omega) hN)] at hbw
  exact stepBodyAtP_value lo enc Good hsq hA hS hM hQ hC a24 b hN hNlt _ _ W' s T _
    ((pr w).trans hw) hbw

include hsq hC in
/-- The initial kernel at an array holding the limbs of `u` from index `ju` stores
    `initF u` from index `b` of `o`. -/
theorem initBodyAtP_value {M : Nat} (ju b : Nat) (hju : ju + n < 2 ^ 64) (hN : b + 6 * n ≤ N)
    (hNlt : N < 2 ^ 64) {Δ : Ctxt jasminDialect} (ua : Var Δ (arrTy M)) (o : Var Δ (arrTy N))
    (W : Valuation Δ) (u : ZMod p) (hu : arrLimbs (ua.lookup W) n ju = encF lo enc p u) :
    (initBodyAtP lo (p := p) ju b ua o).denote W
      = .cons (encAt (encF lo enc p) b (initF u) (o.lookup W)) .nil := by
  refine loadLimbs_denote n ju ua _ W _ hju fun r₀ h₀ W₀ p₀ e₀ => ?_
  refine initSt_denote lo enc Good hsq (initProg_covered Good hC) h₀ _ W₀ _ u (e₀.trans hu)
    fun r₁ h₁ W₁ p₁ hh₁ => ?_
  rw [storeStAt_denote _ b hN hNlt _ h₁ W₁ _ hh₁, p₁ _, p₀ o]

include hsq hA hS hM hQ hC in
/-- **The ladder loop on one array**: at an array `T` whose words `0 .. 3` are the scalar
    words and whose `n` words from `ju` are the limbs of `u`, `ladderThenP` denotes its
    continuation at the array `encAt E b (ladderOut a24 T u) T`. -/
theorem ladderThenP_denote (a24 : ZMod p) (b ju : Nat) (hb4 : 4 ≤ b) (hN : b + 6 * n ≤ N)
    (hNlt : N < 2 ^ 64) (hju : ju + n < 2 ^ 64) (fuel : Nat) {us : List JasminTy}
    {Γ : Ctxt jasminDialect} (w : Var Γ (arrTy N))
    (Kc : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ (arrTy N) →
      NFProg jasminDialect Δ us)
    (W : Valuation Γ) (R : Option (ListDenote us)) (T : Fin N → BitVec 64) (u : ZMod p)
    (hw : w.lookup W = T) (hu : arrLimbs T n ju = encF lo enc p u)
    (hK : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (w' : Var Δ (arrTy N))
      (W' : Valuation Δ), Pres r W W' →
      w'.lookup W' = encAt (encF lo enc p) b (ladderOut a24 T u) T →
      (Kc r w').denote fuel W' = R) :
    (ladderThenP lo a24 b ju w Kc).denote fuel W = R := by
  refine nfThen_denote fuel _ _ _ _ fun r vs W' hr hv => ?_
  rw [initBodyAtP_value lo enc Good hsq hC ju b hju hN hNlt w w W u (by rw [hw]; exact hu), hw]
    at hv
  cases vs with
  | cons w₀ rest =>
    cases rest
    injection hv with _ _ hw₀ _
    change (NFProg.var (wConst 255) (NFProg.forLoop .here (.cons w₀.there .nil) _ _)).denote
      fuel W' = _
    rw [NFProg.denote_var, Expr.denoteM_option_eq_some]
    simp only [Option.bind_eq_bind, Option.bind_some, NFProg.denote_forLoop]
    have hcount : HasWord64.toNat (d := jasminDialect)
        (Var.here.lookup (W'.extend ((wConst 255).denote W' : BitVec 64))) = 255 := rfl
    have hinit : Expr.lookupArgs (HVector.cons w₀.there .nil)
        (W'.extend ((wConst 255).denote W' : BitVec 64))
        = (HVector.cons (encAt (encF lo enc p) b (initF u) T) .nil : ListDenote [arrTy N]) :=
      congrArg (fun a => (HVector.cons a .nil : ListDenote [arrTy N])) hw₀
    rw [hcount, hinit, foldlM_enc (fun s => encAt (encF lo enc p) b s T) _
      (fun s i => ladderStepF a24 (scalarBitAt T i) s) ?hf, Option.bind_some]
    · exact hK _ _ _ (fun v => hr v) rfl
    intro s i
    have hb := bitStepAtP_value lo enc Good hsq hA hS hM hQ hC a24 b hb4 hN hNlt
      Var.here (Var.there Var.here)
      (hvAppend (HVector.cons (encAt (encF lo enc p) b s T) .nil)
        (HVector.cons (HasWord64.ofNat (d := jasminDialect) i)
          (W'.extend ((wConst 255).denote W' : BitVec 64))))
      T i s rfl rfl
    rw [NFProg.denote_ofCom, MultiReturnCom.toComHead_denote, hb]
    rfl

include hsq hM hQ in
/-- A field operation at a variable holding `encAt E b s A` returns
    `encAt E b (o.apply s) A`. -/
theorem fopBodyAtP_value (b : Nat) (hN : b + 6 * n ≤ N) (hNlt : N < 2 ^ 64) (o : FOp)
    {Δ : Ctxt jasminDialect} (w : Var Δ (arrTy N)) (W : Valuation Δ) (s : LadderState p)
    (A : Fin N → BitVec 64) (hw : w.lookup W = encAt (encF lo enc p) b s A) :
    (fopBodyAtP lo (p := p) b o w).denote W
      = .cons (encAt (encF lo enc p) b (o.apply s) A) .nil := by
  cases o with
  | sq a d =>
    have ha := a.idx_mul_add_le (n := n)
    have hd := d.idx_mul_add_le (n := n)
    refine loadLimbs_denote n (b + a.idx * n) w _ W _ (by omega) fun r₀ h₀ W₀ p₀ e₀ => ?_
    refine (loweringOf lo).lowerRM_denote_on enc Good hsq _ (sqProg p) _ W₀
      (.cons (s.get a) .nil) _ (sqProg_covered Good hQ) ?_ fun r₁ vs W₁ p₁ hvs => ?_
    · rw [pullV_appendHom, e₀, hw, arrLimbs_encAt_slot _ b hN]
      rfl
    · rw [sqProg_denote] at hvs
      rw [storeLimbs_denote hNlt n (b + d.idx * n) _ _ W₁ (by omega), p₁ _, p₀ w, hw,
        pullV_hdHom _ W₁ _ _ ((pullV_hvToHom W₁ vs).trans hvs), storeVal_encAt _ b hN]
      rfl
  | mul a c d =>
    have ha := a.idx_mul_add_le (n := n)
    have hc := c.idx_mul_add_le (n := n)
    have hd := d.idx_mul_add_le (n := n)
    refine loadLimbs_denote n (b + a.idx * n) w _ W _ (by omega) fun r₀ h₀ W₀ p₀ e₀ => ?_
    refine loadLimbs_denote n (b + c.idx * n) _ _ W₀ _ (by omega) fun r₁ h₁ W₁ p₁ e₁ => ?_
    refine (loweringOf lo).lowerRM_denote_on enc Good hsq _ (finProg p) _ W₁
      (.cons (s.get a) (.cons (s.get c) .nil)) _ (finProg_covered Good hM) ?_
      fun r₂ vs W₂ p₂ hvs => ?_
    · rw [pullV_appendHom, pullV_appendHom, pullV_comp_pres p₁ h₀, e₀, e₁, p₀ w, hw,
        arrLimbs_encAt_slot _ b hN, arrLimbs_encAt_slot _ b hN]
      rfl
    · rw [finProg_denote] at hvs
      rw [storeLimbs_denote hNlt n (b + d.idx * n) _ _ W₂ (by omega), p₂ _, p₁ _, p₀ w, hw,
        pullV_hdHom _ W₂ _ _ ((pullV_hvToHom W₂ vs).trans hvs), storeVal_encAt _ b hN]
      rfl

include hsq hM hQ in
/-- **A chain on a state at an offset**: on an array holding `encAt E b s A`, `chainThenP`
    denotes its continuation at an array holding `encAt E b (chainF ops s) A`, when every loop
    count of the chain is below `2 ^ 64`. -/
theorem chainThenP_denote (b : Nat) (hN : b + 6 * n ≤ N) (hNlt : N < 2 ^ 64) (fuel : Nat)
    {us : List JasminTy} :
    ∀ (ops : List ChainOp) {Γ : Ctxt jasminDialect} (w : Var Γ (arrTy N))
      (Kc : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ (arrTy N) →
        NFProg jasminDialect Δ us)
      (W : Valuation Γ) (R : Option (ListDenote us)) (s : LadderState p)
      (A : Fin N → BitVec 64),
      (∀ k, ChainOp.sqn k ∈ ops → k < 2 ^ 64) →
      w.lookup W = encAt (encF lo enc p) b s A →
      (∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (w' : Var Δ (arrTy N))
        (W' : Valuation Δ), Pres r W W' →
        w'.lookup W' = encAt (encF lo enc p) b (chainF ops s) A →
        (Kc r w').denote fuel W' = R) →
      (chainThenP lo (p := p) b ops w Kc).denote fuel W = R
  | [], _, w, _, W, _, _, _, _, hw, hK => hK (fun v => v) w W (Pres.id W) hw
  | .op o :: ops, _, w, Kc, W, R, s, A, hops, hw, hK => by
    refine nfThen_denote fuel _ _ _ _ fun r vs W' hr hv => ?_
    rw [fopBodyAtP_value lo enc Good hsq hM hQ b hN hNlt o w W s A hw] at hv
    cases vs with
    | cons w' rest =>
      cases rest
      injection hv with _ _ hw' _
      exact chainThenP_denote b hN hNlt fuel ops w' _ W' R (o.apply s) A
        (fun k hk => hops k (List.mem_cons_of_mem _ hk)) hw'
        fun r' w'' W'' hr' hw'' => hK _ w'' W'' (Pres.comp hr hr') hw''
  | .sqn k :: ops, _, w, Kc, W, R, s, A, hops, hw, hK => by
    have hk : k < 2 ^ 64 := hops k List.mem_cons_self
    change (NFProg.var (wConst k) (NFProg.forLoop .here (.cons w.there .nil) _ _)).denote fuel W
      = R
    rw [NFProg.denote_var, Expr.denoteM_option_eq_some]
    simp only [Option.bind_eq_bind, Option.bind_some, NFProg.denote_forLoop]
    have hcount : HasWord64.toNat (d := jasminDialect)
        (Var.here.lookup (W.extend ((wConst k).denote W : BitVec 64))) = k := by
      change (BitVec.ofNat 64 k).toNat = k
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hk
    have hinit : Expr.lookupArgs (HVector.cons w.there .nil)
        (W.extend ((wConst k).denote W : BitVec 64))
        = (HVector.cons (encAt (encF lo enc p) b s A) .nil : ListDenote [arrTy N]) :=
      congrArg (fun a => (HVector.cons a .nil : ListDenote [arrTy N])) hw
    rw [hcount, hinit, foldlM_enc (fun s => encAt (encF lo enc p) b s A) _ (fun s _ => sqF s) ?hf,
      foldl_sqF, Option.bind_some]
    · exact chainThenP_denote b hN hNlt fuel ops .here _ _ R _ A
        (fun k' hk' => hops k' (List.mem_cons_of_mem _ hk')) rfl
        fun r' w'' W'' hr' hw'' => hK _ w'' W'' (fun v => hr' v.there.there) hw''
    intro s' i
    have hb := fopBodyAtP_value lo enc Good hsq hM hQ b hN hNlt (.sq .t .t) Var.here
      (hvAppend (HVector.cons (encAt (encF lo enc p) b s' A) .nil)
        (HVector.cons (HasWord64.ofNat (d := jasminDialect) i)
          (W.extend ((wConst k).denote W : BitVec 64)))) s' A rfl
    rw [NFProg.denote_ofCom, MultiReturnCom.toComHead_denote, hb]
    rfl

end Template

/-! ## 3. The byte code -/

section Bytes

variable {ts : List JasminTy}

/-- The expression `shlImm 64 s` on `v`: the left shift of `v` by the immediate count `s`. -/
def eShlImm {Γ : Ctxt jasminDialect} (s : Nat) (v : Var Γ w64) : Expr jasminDialect Γ w64 :=
  { op := .shlImm 64 s, retTy_eq := rfl, args := .cons v .nil }

/-- The left shift of `v` by the constant `s`: no instruction at `s = 0`, the immediate shift
    `shlImm 64 s` otherwise; the continuation receives the renaming and the shifted word. -/
def shlConstK {Γ : Ctxt jasminDialect} (v : Var Γ w64) (s : Nat)
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ w64 → MC Δ ts) : MC Γ ts :=
  match s with
  | 0 => k (fun x => x) v
  | s + 1 => bindK (eShlImm (s + 1) v) k

/-- `shlConstK v s k` passes the value `v << s` to its continuation. -/
theorem shlConstK_denote {Γ : Ctxt jasminDialect} (v : Var Γ w64) (s : Nat)
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ w64 → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts)
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (z : Var Δ w64) (W' : Valuation Δ),
      Pres r W W' → lk z W' = JasminBinOp.apply .shl (lk v W) (BitVec.ofNat 64 s) →
        (k r z).denote W' = G) :
    (shlConstK v s k).denote W = G := by
  cases s with
  | zero => exact hk _ v W (Pres.id W) (by simp [JasminBinOp.apply])
  | succ s =>
    refine bindK_denote _ _ W _ fun r z W' p h => hk r z W' p (h.trans ?_)
    change lk v W <<< shiftMask 64 (s + 1) = _
    simp [JasminBinOp.apply, Nat.mod_mod_of_dvd]

/-- The shift of the carry out of byte `i`: `7` at the last byte (bit `255`), `8` elsewhere. -/
def flagShift (i : Nat) : Nat := if i = 31 then 7 else 8

/-- The byte masks of the scalar (RFC 7748 §5): bits `0, 1, 2` of byte `0` and bits `6, 7` of
    byte `31` cleared. -/
def skMask (i : Nat) : Nat := if i = 0 then 248 else if i = 31 then 63 else 255

/-- The initial accumulator of scalar word `q`: bit `254` (bit `62` of word `3`) set. -/
def skInit (q : Nat) : Nat := if q = 3 then 2 ^ 62 else 0

/-- The byte masks of the u-coordinate: bit `255` (bit `7` of byte `31`) cleared. -/
def uMask (i : Nat) : Nat := if i = 31 then 127 else 255

/-- The word function of one byte step at byte `i` of `A`, on the carry and the accumulator:
    `s = (A[i] & mk i) + c`, the carry `s >> flagShift i` and the accumulator
    `acc + ((s & mk i) << 8 (i % 8))`. -/
def byteW {M : Nat} (mk : Nat → Nat) (A : Fin M → BitVec 64) (i : Nat)
    (ca : BitVec 64 × BitVec 64) : BitVec 64 × BitVec 64 :=
  (JasminBinOp.apply .shr
      ((stackGet A (BitVec.ofNat 64 i).toNat &&& BitVec.ofNat 64 (mk i)) + ca.1)
      (BitVec.ofNat 64 (flagShift i)),
    ca.2 + JasminBinOp.apply .shl
      (((stackGet A (BitVec.ofNat 64 i).toNat &&& BitVec.ofNat 64 (mk i)) + ca.1)
        &&& BitVec.ofNat 64 (mk i))
      (BitVec.ofNat 64 (8 * (i % 8))))

/-- **One byte step** at byte `i` of the array `a`, on the carry `c` and the accumulator `acc`
    (`byteW`); the continuation receives the renaming, the carry and the accumulator. -/
def byteK {M : Nat} {Γ : Ctxt jasminDialect} (a : Var Γ (arrTy M)) (mk : Nat → Nat) (i : Nat)
    (c acc : Var Γ w64)
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ w64 → Var Δ w64 → MC Δ ts) :
    MC Γ ts :=
  ldK a i fun r₁ x =>
  bindK (wConst (mk i)) fun r₂ m =>
  bindK (eBin .and (r₂ x) m) fun r₃ d =>
  bindK (eBin .add d (r₃ (r₂ (r₁ c)))) fun r₄ s =>
  bindK (eBin .and s (r₄ (r₃ m))) fun r₅ y =>
  shrConstK (r₅ s) (flagShift i) fun r₆ c' =>
  shlConstK (r₆ y) (8 * (i % 8)) fun r₇ t =>
  bindK (eBin .add (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (r₁ acc))))))) t) fun r₈ acc' =>
  k (fun v => r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (r₁ v)))))))) (r₈ (r₇ c')) acc'

/-- `byteK` passes the carry and the accumulator `byteW` to its continuation. -/
theorem byteK_denote {M : Nat} {Γ : Ctxt jasminDialect} (a : Var Γ (arrTy M))
    (mk : Nat → Nat) (i : Nat) (c acc : Var Γ w64)
    (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ w64 → Var Δ w64 → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts)
    (hk : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (c' acc' : Var Δ w64)
      (W' : Valuation Δ), Pres r W W' →
      (lk c' W', lk acc' W') = byteW mk (a.lookup W) i (lk c W, lk acc W) →
      (k r c' acc').denote W' = G) :
    (byteK a mk i c acc k).denote W = G := by
  refine ldK_denote _ _ _ W _ fun r₁ x W₁ p₁ h₁ => ?_
  refine bindK_denote _ _ W₁ _ fun r₂ m W₂ p₂ h₂ => ?_
  refine bindK_denote _ _ W₂ _ fun r₃ d W₃ p₃ h₃ => ?_
  refine bindK_denote _ _ W₃ _ fun r₄ s W₄ p₄ h₄ => ?_
  refine bindK_denote _ _ W₄ _ fun r₅ y W₅ p₅ h₅ => ?_
  refine shrConstK_denote _ _ _ W₅ _ fun r₆ c' W₆ p₆ h₆ => ?_
  refine shlConstK_denote _ _ _ W₆ _ fun r₇ t W₇ p₇ h₇ => ?_
  refine bindK_denote _ _ W₇ _ fun r₈ acc' W₈ p₈ h₈ => ?_
  refine hk _ _ _ W₈ (Pres.comp (Pres.comp (Pres.comp (Pres.comp (Pres.comp (Pres.comp
    (Pres.comp p₁ p₂) p₃) p₄) p₅) p₆) p₇) p₈) ?_
  have em : lk m W₂ = BitVec.ofNat 64 (mk i) := h₂
  have ed : lk d W₃ = stackGet (a.lookup W) (BitVec.ofNat 64 i).toNat
      &&& BitVec.ofNat 64 (mk i) :=
    h₃.trans (congrArg₂ (fun u v : BitVec 64 => u &&& v) ((p₂ x).trans h₁) em)
  have es : lk s W₄ = (stackGet (a.lookup W) (BitVec.ofNat 64 i).toNat
      &&& BitVec.ofNat 64 (mk i)) + lk c W :=
    h₄.trans (congrArg₂ (fun u v : BitVec 64 => u + v) ed
      ((p₃ _).trans ((p₂ _).trans (p₁ c))))
  have ey : lk y W₅ = lk s W₄ &&& BitVec.ofNat 64 (mk i) :=
    h₅.trans (congrArg (fun v : BitVec 64 => lk s W₄ &&& v) ((p₄ _).trans ((p₃ m).trans em)))
  have ec : lk (r₈ (r₇ c')) W₈ = JasminBinOp.apply .shr (lk s W₄)
      (BitVec.ofNat 64 (flagShift i)) :=
    (p₈ _).trans ((p₇ _).trans (h₆.trans (congrArg (fun v : BitVec 64 =>
      JasminBinOp.apply .shr v (BitVec.ofNat 64 (flagShift i))) (p₅ s))))
  have eacc : lk (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (r₁ acc))))))) W₇ = lk acc W :=
    (p₇ _).trans ((p₆ _).trans ((p₅ _).trans ((p₄ _).trans ((p₃ _).trans
      ((p₂ _).trans (p₁ acc))))))
  have ea : lk acc' W₈ = lk acc W + JasminBinOp.apply .shl (lk y W₅)
      (BitVec.ofNat 64 (8 * (i % 8))) :=
    h₈.trans (congrArg₂ (fun u v : BitVec 64 => u + v) eacc (h₇.trans (congrArg
      (fun v : BitVec 64 => JasminBinOp.apply .shl v (BitVec.ofNat 64 (8 * (i % 8)))) (p₆ y))))
  rw [ec, ea, ey, es]
  rfl

/-- The word function of `cnt` byte steps from byte `i`. -/
def limbW {M : Nat} (mk : Nat → Nat) (A : Fin M → BitVec 64) :
    (cnt i : Nat) → BitVec 64 × BitVec 64 → BitVec 64 × BitVec 64
  | 0, _, ca => ca
  | cnt + 1, i, ca => limbW mk A cnt (i + 1) (byteW mk A i ca)

/-- `cnt` byte steps from byte `i` of `a`. -/
def limbK {M : Nat} (mk : Nat → Nat) : {Γ : Ctxt jasminDialect} → (cnt i : Nat) →
    Var Γ (arrTy M) → Var Γ w64 → Var Γ w64 →
    (∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ w64 → Var Δ w64 → MC Δ ts) → MC Γ ts
  | _, 0, _, _, c, acc, k => k (fun v => v) c acc
  | _, cnt + 1, i, a, c, acc, k =>
    byteK a mk i c acc fun r₁ c₁ acc₁ =>
    limbK mk cnt (i + 1) (r₁ a) c₁ acc₁ fun r₂ c₂ acc₂ => k (fun v => r₂ (r₁ v)) c₂ acc₂

/-- `limbK` passes the carry and the accumulator `limbW` to its continuation. -/
theorem limbK_denote {M : Nat} (mk : Nat → Nat) :
    ∀ {Γ : Ctxt jasminDialect} (cnt i : Nat) (a : Var Γ (arrTy M)) (c acc : Var Γ w64)
      (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ w64 → Var Δ w64 → MC Δ ts)
      (W : Valuation Γ) (G : ListDenote ts),
      (∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (c' acc' : Var Δ w64)
        (W' : Valuation Δ), Pres r W W' →
        (lk c' W', lk acc' W') = limbW mk (a.lookup W) cnt i (lk c W, lk acc W) →
        (k r c' acc').denote W' = G) →
      (limbK mk cnt i a c acc k).denote W = G
  | _, 0, _, _, c, acc, _, W, _, hk => hk _ c acc W (Pres.id W) rfl
  | _, cnt + 1, i, a, c, acc, k, W, G, hk => by
    refine byteK_denote a mk i c acc _ W G fun r₁ c₁ acc₁ W₁ p₁ e₁ => ?_
    refine limbK_denote mk cnt (i + 1) (r₁ a) c₁ acc₁ _ W₁ G fun r₂ c₂ acc₂ W₂ p₂ e₂ => ?_
    refine hk _ c₂ acc₂ W₂ (Pres.comp p₁ p₂) (e₂.trans ?_)
    rw [p₁ a, e₁]
    rfl

/-- The word function of `m` limbs of eight bytes from limb `j`, from the carry `c`: the final
    carry and the limbs, limb `q` started at the accumulator `ai q`. -/
def limbsW {M : Nat} (mk ai : Nat → Nat) (A : Fin M → BitVec 64) :
    (m j : Nat) → BitVec 64 → BitVec 64 × ListDenote (Rn m)
  | 0, _, c => (c, .nil)
  | m + 1, j, c =>
    ((limbsW mk ai A m (j + 1) (limbW mk A 8 (8 * j) (c, BitVec.ofNat 64 (ai j))).1).1,
      .cons (limbW mk A 8 (8 * j) (c, BitVec.ofNat 64 (ai j))).2
        (limbsW mk ai A m (j + 1) (limbW mk A 8 (8 * j) (c, BitVec.ofNat 64 (ai j))).1).2)

/-- **The packing pass**: `m` limbs of eight bytes from limb `j` of `a`, from the carry `c`,
    limb `q` started at the accumulator `ai q`; the continuation receives the renaming, the
    final carry and the limbs. -/
def limbsK {M : Nat} (mk ai : Nat → Nat) : {Γ : Ctxt jasminDialect} → (m j : Nat) →
    Var Γ (arrTy M) → Var Γ w64 →
    (∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ w64 → Ctxt.Hom (Rn m) Δ → MC Δ ts) →
    MC Γ ts
  | _, 0, _, _, c, k => k (fun v => v) c nilHom
  | _, m + 1, j, a, c, k =>
    bindK (wConst (ai j)) fun r₀ z =>
    limbK mk 8 (8 * j) (r₀ a) (r₀ c) z fun r₁ c₁ l =>
    limbsK mk ai m (j + 1) (r₁ (r₀ a)) c₁ fun r₂ c₂ h =>
    k (fun v => r₂ (r₁ (r₀ v))) c₂ (Algebraic.FieldToJasminLimbs.consHom (r₂ l) h)

/-- `limbsK` passes the carry and the limbs `limbsW` to its continuation. -/
theorem limbsK_denote {M : Nat} (mk ai : Nat → Nat) :
    ∀ {Γ : Ctxt jasminDialect} (m j : Nat) (a : Var Γ (arrTy M)) (c : Var Γ w64)
      (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ w64 → Ctxt.Hom (Rn m) Δ →
        MC Δ ts)
      (W : Valuation Γ) (G : ListDenote ts),
      (∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (c' : Var Δ w64) (h : Ctxt.Hom (Rn m) Δ)
        (W' : Valuation Δ), Pres r W W' →
        (lk c' W', pullV h W') = limbsW mk ai (a.lookup W) m j (lk c W) →
        (k r c' h).denote W' = G) →
      (limbsK mk ai m j a c k).denote W = G
  | _, 0, _, _, c, _, W, _, hk => hk _ c nilHom W (Pres.id W) rfl
  | _, m + 1, j, a, c, k, W, G, hk => by
    refine bindK_denote _ _ W G fun r₀ z W₀ p₀ hz => ?_
    refine limbK_denote mk 8 (8 * j) (r₀ a) (r₀ c) z _ W₀ G fun r₁ c₁ l W₁ p₁ e₁ => ?_
    refine limbsK_denote mk ai m (j + 1) (r₁ (r₀ a)) c₁ _ W₁ G
      fun r₂ c₂ h W₂ p₂ e₂ => ?_
    refine hk _ c₂ _ W₂ (Pres.comp (Pres.comp p₀ p₁) p₂) ?_
    have e₁' : (lk c₁ W₁, lk l W₁)
        = limbW mk (a.lookup W) 8 (8 * j) (lk c W, BitVec.ofNat 64 (ai j)) := by
      rw [e₁, p₀ a]
      exact congrArg (limbW mk (a.lookup W) 8 (8 * j))
        (Prod.ext (p₀ c) hz : (lk (r₀ c) W₀, lk z W₀) = (lk c W, BitVec.ofNat 64 (ai j)))
    have e₂' : (lk c₂ W₂, pullV h W₂)
        = limbsW mk ai (a.lookup W) m (j + 1) (lk c₁ W₁) := by
      rw [e₂, p₁, p₀ a]
    simp only [limbsW]
    rw [← e₁']
    dsimp only
    rw [← e₂']
    exact congrArg (fun v => (lk c₂ W₂, HVector.cons v (pullV h W₂))) (p₂ l)

/-- The bytes `r, r + 1, ..` of the word `x`, `cnt` of them. -/
def bytesW (x : BitVec 64) : (cnt r : Nat) → ListDenote (Rn cnt)
  | 0, _ => .nil
  | cnt + 1, r =>
    .cons (JasminBinOp.apply .shr x (BitVec.ofNat 64 (8 * r)) &&& BitVec.ofNat 64 255)
      (bytesW x cnt (r + 1))

/-- **The byte split** of the word `x`: `cnt` bytes from byte `r`, each a shift and a mask; the
    continuation receives the renaming and the bytes. -/
def bytesK : {Γ : Ctxt jasminDialect} → (cnt r : Nat) → Var Γ w64 →
    (∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Ctxt.Hom (Rn cnt) Δ → MC Δ ts) → MC Γ ts
  | _, 0, _, _, k => k (fun v => v) nilHom
  | _, cnt + 1, r, x, k =>
    shrConstK x (8 * r) fun r₁ t =>
    bindK (wConst 255) fun r₂ ff =>
    bindK (eBin .and (r₂ t) ff) fun r₃ y =>
    bytesK cnt (r + 1) (r₃ (r₂ (r₁ x))) fun r₄ h =>
    k (fun v => r₄ (r₃ (r₂ (r₁ v)))) (Algebraic.FieldToJasminLimbs.consHom (r₄ y) h)

/-- `bytesK` passes the bytes `bytesW` to its continuation. -/
theorem bytesK_denote :
    ∀ {Γ : Ctxt jasminDialect} (cnt r : Nat) (x : Var Γ w64)
      (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Ctxt.Hom (Rn cnt) Δ → MC Δ ts)
      (W : Valuation Γ) (G : ListDenote ts),
      (∀ {Δ : Ctxt jasminDialect} (ρ : Ctxt.Hom Γ Δ) (h : Ctxt.Hom (Rn cnt) Δ)
        (W' : Valuation Δ), Pres ρ W W' → pullV h W' = bytesW (lk x W) cnt r →
        (k ρ h).denote W' = G) →
      (bytesK cnt r x k).denote W = G
  | _, 0, _, _, _, W, _, hk => hk _ nilHom W (Pres.id W) rfl
  | _, cnt + 1, r, x, k, W, G, hk => by
    refine shrConstK_denote _ _ _ W _ fun r₁ t W₁ p₁ h₁ => ?_
    refine bindK_denote _ _ W₁ _ fun r₂ ff W₂ p₂ h₂ => ?_
    refine bindK_denote _ _ W₂ _ fun r₃ y W₃ p₃ h₃ => ?_
    refine bytesK_denote cnt (r + 1) _ _ W₃ G fun r₄ h W₄ p₄ e₄ => ?_
    refine hk _ _ W₄ (Pres.comp (Pres.comp (Pres.comp p₁ p₂) p₃) p₄) ?_
    have ey : lk y W₃
        = JasminBinOp.apply .shr (lk x W) (BitVec.ofNat 64 (8 * r)) &&& BitVec.ofNat 64 255 :=
      h₃.trans (congrArg₂ (fun u v : BitVec 64 => u &&& v) ((p₂ t).trans h₁) h₂)
    have ex : lk (r₃ (r₂ (r₁ x))) W₃ = lk x W := (p₃ _).trans ((p₂ _).trans (p₁ x))
    rw [ex] at e₄
    change HVector.cons ((r₄ y).lookup W₄) (pullV h W₄) = _
    rw [e₄, p₄ y]
    exact congrArg (fun a => HVector.cons a (bytesW (lk x W) cnt (r + 1))) ey

/-- The byte chunks of `m` limbs, eight bytes per limb. -/
def outChunks : (m : Nat) → ListDenote (Rn m) → List (ListDenote (Rn 8))
  | 0, _ => []
  | m + 1, .cons x L => bytesW x 8 0 :: outChunks m L

/-- There is one byte chunk per limb. -/
theorem outChunks_length : ∀ (m : Nat) (L : ListDenote (Rn m)), (outChunks m L).length = m
  | 0, _ => rfl
  | m + 1, .cons _ L => by simp only [outChunks, List.length_cons, outChunks_length m L]

/-- **The unpacking pass**: the bytes of the `m` limbs `h`, stored eight per limb into `o` from
    index `8 j`; the continuation receives the renaming and the stored array. -/
def unpackLimbsK : {Γ : Ctxt jasminDialect} → (m j : Nat) → Var Γ (arrTy 32) →
    Ctxt.Hom (Rn m) Γ →
    (∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ (arrTy 32) → MC Δ ts) → MC Γ ts
  | _, 0, _, o, _, k => k (fun v => v) o
  | _, m + 1, j, o, h, k =>
    bytesK 8 0 (h .here) fun r₁ hb =>
    storeLimbsK 8 (8 * j) (r₁ o) hb fun r₂ o' =>
    unpackLimbsK m (j + 1) o' (fun w => r₂ (r₁ (h (.there w)))) fun r₃ o'' =>
    k (fun v => r₃ (r₂ (r₁ v))) o''

/-- `unpackLimbsK` stores the byte chunks `outChunks` of the limbs from index `8 j`. -/
theorem unpackLimbsK_denote :
    ∀ {Γ : Ctxt jasminDialect} (m j : Nat) (o : Var Γ (arrTy 32)) (h : Ctxt.Hom (Rn m) Γ)
      (k : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → Var Δ (arrTy 32) → MC Δ ts)
      (W : Valuation Γ) (G : ListDenote ts), 8 * j + 8 * m ≤ 32 →
      (∀ {Δ : Ctxt jasminDialect} (ρ : Ctxt.Hom Γ Δ) (o' : Var Δ (arrTy 32))
        (W' : Valuation Δ), Pres ρ W W' →
        o'.lookup W' = storeChunks 8 (o.lookup W) (8 * j) (outChunks m (pullV h W)) →
        (k ρ o').denote W' = G) →
      (unpackLimbsK m j o h k).denote W = G
  | _, 0, _, o, _, _, W, _, _, hk => hk _ o W (Pres.id W) rfl
  | _, m + 1, j, o, h, k, W, G, hjm, hk => by
    refine bytesK_denote 8 0 (h .here) _ W G fun r₁ hb W₁ p₁ eb => ?_
    refine storeLimbsK_denote (by norm_num) 8 (8 * j) (r₁ o) hb _ W₁ G (by omega)
      fun r₂ o' W₂ p₂ ho' => ?_
    refine unpackLimbsK_denote m (j + 1) o' _ _ W₂ G (by omega) fun r₃ o'' W₃ p₃ ho'' => ?_
    refine hk _ o'' W₃ (Pres.comp (Pres.comp p₁ p₂) p₃) ?_
    rw [ho'', ho', p₁ o, eb, pullV_comp_pres (Pres.comp p₁ p₂) (fun w => h (.there w))]
    rfl

/-- The output bytes of the four limbs `L`: eight bytes per limb, least significant first. -/
def outW (L : ListDenote (Rn 4)) : Fin 32 → BitVec 64 :=
  storeChunks 8 (fun _ => 0) 0 (outChunks 4 L)

/-- **The unpacking kernel**: the loads of the four limbs at index `24` of `w` (slot `t` of the
    state at offset `4`), then their `32` bytes stored over `w`. -/
def unpackK {Γ : Ctxt jasminDialect} (w : Var Γ (arrTy 32)) : MC Γ [arrTy 32] :=
  loadLimbs 4 24 w fun r h => unpackLimbsK 4 0 (r w) h fun _ o => .ret (.cons o .nil)

/-- The unpacking kernel returns the bytes `outW` of the four limbs at index `24`. -/
theorem unpackK_denote {Γ : Ctxt jasminDialect} (w : Var Γ (arrTy 32)) (W : Valuation Γ)
    (L : ListDenote (Rn 4)) (hL : arrLimbs (w.lookup W) 4 24 = L) :
    (unpackK w).denote W = .cons (outW L) .nil := by
  refine loadLimbs_denote 4 24 w _ W _ (by norm_num) fun r h W' _ e => ?_
  refine unpackLimbsK_denote 4 0 (r w) h _ W' _ (by norm_num) fun _ o W'' _ ho => ?_
  change HVector.cons (o.lookup W'') .nil = _
  rw [ho, e, hL]
  exact congrArg (fun a => (HVector.cons a .nil : ListDenote [arrTy 32]))
    (storeChunks_full 8 _ _ _ (by rw [outChunks_length]))

/-- The input context of the kernel: the u-coordinate array, then the secret-key array. A
    layout reads the context in reverse, so the secret key is the first parameter. -/
abbrev inCtx : Ctxt jasminDialect := [arrTy 32, arrTy 32]

/-- The four words of the clamped scalar packed from the secret-key bytes `SK`. -/
def skLimbsW (SK : Fin 32 → BitVec 64) : ListDenote (Rn 4) :=
  (limbsW skMask skInit SK 4 0 (BitVec.ofNat 64 0)).2

/-- The carry out of the comparison pass on the u-coordinate bytes `PK`: bit `255` of
    `u + 19`, for `u` the bytes with bit `255` masked. -/
def flagW (PK : Fin 32 → BitVec 64) : BitVec 64 :=
  (limbsW uMask (fun _ => 0) PK 4 0 (BitVec.ofNat 64 19)).1

/-- The four limbs of the u-coordinate packed from the bytes `PK`: bit `255` masked, `19` added
    when the comparison flag is set, bit `255` dropped. -/
def pkLimbsW (PK : Fin 32 → BitVec 64) : ListDenote (Rn 4) :=
  (limbsW uMask (fun _ => 0) PK 4 0
    ((BitVec.ofNat 64 0 - flagW PK) &&& BitVec.ofNat 64 19)).2

/-- The clamped scalar as an array of four words. -/
def keyW (SK : Fin 32 → BitVec 64) : Fin 4 → BitVec 64 :=
  storeVal (fun _ => 0) 0 (skLimbsW SK)

/-- The array after the preparation kernel: the scalar words at `0 .. 3` and the u-coordinate
    limbs at `28 .. 31` written over the secret-key bytes. -/
def prepW (SK PK : Fin 32 → BitVec 64) : Fin 32 → BitVec 64 :=
  storeVal (storeVal SK 0 (skLimbsW SK)) 28 (pkLimbsW PK)

/-- **The preparation kernel**: the scalar pass over the secret-key bytes, the comparison pass
    and the packing pass over the u-coordinate bytes, and the stores of the scalar words at
    index `0` and of the u-coordinate limbs at index `28` of the secret-key array. -/
def prepK : MC inCtx [arrTy 32] :=
  bindK (wConst 0) fun r₀ z =>
  limbsK skMask skInit 4 0 (r₀ (.there .here)) z fun r₁ _ hK =>
  bindK (wConst 19) fun r₂ c₁₉ =>
  limbsK uMask (fun _ => 0) 4 0 (r₂ (r₁ (r₀ .here))) c₁₉ fun r₃ f _ =>
  bindK (wConst 0) fun r₄ z' =>
  bindK (eBin .sub z' (r₄ f)) fun r₅ nf =>
  bindK (wConst 19) fun r₆ n₁₉ =>
  bindK (eBin .and (r₆ nf) n₁₉) fun r₇ c₂ =>
  limbsK uMask (fun _ => 0) 4 0 (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (r₁ (r₀ .here)))))))) c₂
    fun r₈ _ hU =>
  storeLimbsK 4 0 (r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (r₁ (r₀ (.there .here))))))))))
    (fun w => r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (hK w)))))))) fun r₉ o₁ =>
  storeLimbsK 4 28 o₁ (fun w => r₉ (hU w)) fun _ o₂ => .ret (.cons o₂ .nil)

/-- The preparation kernel returns `prepW SK PK`. -/
theorem prepK_denote (SK PK : Fin 32 → BitVec 64) :
    prepK.denote (.cons PK (.cons SK .nil)) = .cons (prepW SK PK) .nil := by
  refine bindK_denote _ _ _ _ fun r₀ z W₀ p₀ hz => ?_
  refine limbsK_denote skMask skInit 4 0 _ z _ W₀ _ fun r₁ c₁ hK W₁ p₁ eK => ?_
  refine bindK_denote _ _ W₁ _ fun r₂ c₁₉ W₂ p₂ h19 => ?_
  refine limbsK_denote uMask (fun _ => 0) 4 0 _ c₁₉ _ W₂ _ fun r₃ f hF W₃ p₃ eF => ?_
  refine bindK_denote _ _ W₃ _ fun r₄ z' W₄ p₄ hz' => ?_
  refine bindK_denote _ _ W₄ _ fun r₅ nf W₅ p₅ hnf => ?_
  refine bindK_denote _ _ W₅ _ fun r₆ n₁₉ W₆ p₆ hn19 => ?_
  refine bindK_denote _ _ W₆ _ fun r₇ c₂ W₇ p₇ hc₂ => ?_
  refine limbsK_denote uMask (fun _ => 0) 4 0 _ c₂ _ W₇ _ fun r₈ c₃ hU W₈ p₈ eU => ?_
  refine storeLimbsK_denote (N := 32) (by norm_num) 4 0 _ _ _ W₈ _ (by omega)
    fun r₉ o₁ W₉ p₉ ho₁ => ?_
  refine storeLimbsK_denote (N := 32) (by norm_num) 4 28 o₁ _ _ W₉ _ (by omega)
    fun r₁₀ o₂ W₁₀ p₁₀ ho₂ => ?_
  have q₂₈ : Pres (fun v => r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ v))))))) W₁ W₈ :=
    Pres.comp (Pres.comp (Pres.comp (Pres.comp (Pres.comp (Pres.comp p₂ p₃) p₄) p₅) p₆) p₇) p₈
  have hsk : (r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (r₁ (r₀ (Var.there Var.here)))))))))).lookup W₈
      = SK := by
    rw [p₈, p₇, p₆, p₅, p₄, p₃, p₂, p₁, p₀]
    rfl
  have hK' : pullV (fun w => r₈ (r₇ (r₆ (r₅ (r₄ (r₃ (r₂ (hK w)))))))) W₈ = skLimbsW SK := by
    rw [pullV_comp_pres q₂₈ hK]
    refine (congrArg Prod.snd eK).trans ?_
    rw [p₀]
    exact congrArg (fun v => (limbsW skMask skInit SK 4 0 v).2) hz
  have hf : lk f W₃ = flagW PK := by
    refine (congrArg Prod.fst eF).trans ?_
    rw [p₂, p₁, p₀]
    exact congrArg (fun v => (limbsW uMask (fun _ => 0) PK 4 0 v).1) h19
  have hc2 : lk c₂ W₇ = (BitVec.ofNat 64 0 - flagW PK) &&& BitVec.ofNat 64 19 :=
    hc₂.trans (congrArg₂ (fun u v : BitVec 64 => u &&& v)
      ((p₆ nf).trans (hnf.trans (congrArg₂ (fun u v : BitVec 64 => u - v) hz'
        ((p₄ f).trans hf)))) hn19)
  have hU' : pullV (fun w => r₉ (hU w)) W₉ = pkLimbsW PK := by
    rw [pullV_comp_pres p₉ hU]
    refine (congrArg Prod.snd eU).trans ?_
    rw [p₇, p₆, p₅, p₄, p₃, p₂, p₁, p₀]
    exact congrArg (fun v => (limbsW uMask (fun _ => 0) PK 4 0 v).2) hc2
  change HVector.cons (o₂.lookup W₁₀) .nil = _
  rw [ho₂, ho₁, hsk, hK', hU']
  rfl

end Bytes

/-! ## 4. The kernel -/

section Kernel

variable (lo : LimbBlocks 4)

/-- **The X25519 kernel on bytes** over the record `lo` at the constant `a24`: the preparation
    kernel `prepK`, the ladder loop `ladderThenP` on the state at offset `4` from the base
    coordinate at index `28`, the chain `x25519Chain` in place, and the unpacking kernel
    `unpackK` of slot `t`. -/
def x25519BytesBody (a24 : ZMod p) : NFProg jasminDialect inCtx [arrTy 32] :=
  nfThen prepK fun _ vs =>
  ladderThenP lo a24 4 28 vs.head fun _ w =>
  chainThenP lo (p := p) 4 x25519Chain w fun _ w' =>
  nfThen (unpackK w') fun _ vs' => .ret vs'

/-- Arrays of possibly different lengths with the same `m` words from index `j` agree at each
    index `j + r` with `r < m`. -/
theorem stackGet_eq_of_arrLimbs_het {N N' : Nat} (A : Fin N → BitVec 64)
    (B : Fin N' → BitVec 64) :
    ∀ (m j : Nat), arrLimbs A m j = arrLimbs B m j → ∀ r, r < m →
      stackGet A (j + r) = stackGet B (j + r)
  | 0, _, _, _, hr => absurd hr (Nat.not_lt_zero _)
  | m + 1, j, h, r, hr => by
    change (HVector.cons (stackGet A j) (arrLimbs A m (j + 1)) : ListDenote (Rn (m + 1)))
      = (HVector.cons (stackGet B j) (arrLimbs B m (j + 1)) : ListDenote (Rn (m + 1))) at h
    injection h with _ _ h₁ h₂
    rcases r with _ | r
    · exact h₁
    · rw [show j + (r + 1) = j + 1 + r by omega]
      exact stackGet_eq_of_arrLimbs_het A B m (j + 1) h₂ r (by omega)

/-- The words `0 .. 3` of the prepared array are the clamped scalar words. -/
theorem prepW_key (SK PK : Fin 32 → BitVec 64) (j : Nat) (hj : j < 4) :
    stackGet (prepW SK PK) j = stackGet (keyW SK) j := by
  rw [prepW, keyW,
    storeVal_get_lt (storeVal SK 0 (skLimbsW SK)) j 28 (pkLimbsW PK) (by omega) (by omega)]
  have h := stackGet_eq_of_arrLimbs_het (storeVal SK 0 (skLimbsW SK))
    (storeVal (fun _ => 0) 0 (skLimbsW SK)) 4 0
    ((arrLimbs_storeVal SK 0 (skLimbsW SK) (by omega)).trans
      (arrLimbs_storeVal (fun _ : Fin 4 => (0 : BitVec 64)) 0 (skLimbsW SK) (by omega)).symm) j hj
  rwa [Nat.zero_add] at h

/-- The limbs at index `28` of the prepared array are the u-coordinate limbs. -/
theorem arrLimbs_prepW (SK PK : Fin 32 → BitVec 64) :
    arrLimbs (prepW SK PK) 4 28 = pkLimbsW PK :=
  arrLimbs_storeVal _ 28 _ (by omega)

variable (enc : (loweringOf lo).Enc)
  (Good : ∀ {Γ : Ctxt fieldDialect} {t : FieldTy}, Expr fieldDialect Γ t → Prop)
  (hsq : (loweringOf lo).BlockSquare enc Good)
  (hA : ∀ {Γ : Ctxt fieldDialect} (a b : Var Γ (FieldTy.fp p)), Good (eAdd a b))
  (hS : ∀ {Γ : Ctxt fieldDialect} (a b : Var Γ (FieldTy.fp p)), Good (eSub a b))
  (hM : ∀ {Γ : Ctxt fieldDialect} (a b : Var Γ (FieldTy.fp p)), Good (eMul a b))
  (hQ : ∀ {Γ : Ctxt fieldDialect} (a : Var Γ (FieldTy.fp p)), Good (eSq a))
  (hC : ∀ {Γ : Ctxt fieldDialect} (c : ZMod p),
    Good (EllipticCurveDialect.JacLower.eConst (Γ := Γ) c))

include hsq hA hS hM hQ hC in
/-- **Value of the X25519 kernel on bytes**: at the secret-key bytes `SK` and u-coordinate bytes
    `PK` whose packed limbs `pkLimbsW PK` are the limbs of `u`, the kernel returns the bytes
    `outW` of slot `t` of `x25519Out a24 (keyW SK) u`, for the clamped scalar `keyW SK`. -/
theorem x25519BytesBody_value (a24 : ZMod p) (fuel : Nat) (SK PK : Fin 32 → BitVec 64)
    (u : ZMod p) (hu : pkLimbsW PK = encF lo enc p u) :
    (x25519BytesBody lo a24).denote fuel (.cons PK (.cons SK .nil))
      = some (.cons (outW (encF lo enc p ((x25519Out a24 (keyW SK) u).get .t))) .nil) := by
  refine nfThen_denote fuel _ _ _ _ fun r vs W' hr hv => ?_
  rw [prepK_denote] at hv
  cases vs with
  | cons w₀ rest =>
    cases rest
    injection hv with _ _ hw₀ _
    refine ladderThenP_denote lo enc Good hsq hA hS hM hQ hC a24 4 28 le_rfl (by norm_num)
      (by norm_num) (by norm_num) fuel w₀ _ W' _ (prepW SK PK) u hw₀
      ((arrLimbs_prepW SK PK).trans hu) fun _ w W'' _ hw => ?_
    refine chainThenP_denote lo enc Good hsq hM hQ 4 (by norm_num) (by norm_num) fuel
      x25519Chain w _ W'' _ _ _ x25519Chain_counts hw fun _ w' W₃ _ hw' => ?_
    refine nfThen_denote fuel _ _ _ _ fun _ vs' W₄ _ hv' => ?_
    have hL : arrLimbs (w'.lookup W₃) 4 24
        = encF lo enc p ((x25519Out a24 (keyW SK) u).get .t) := by
      rw [hw', x25519Out, ← ladderOut_congr a24 (prepW SK PK) (keyW SK) (prepW_key SK PK) u]
      exact arrLimbs_encAt_slot _ 4 (by norm_num) _ _ .t
    rw [unpackK_denote w' W₃ _ hL] at hv'
    rw [NFProg.denote_ret]
    cases vs' with
    | cons o rest' =>
      cases rest'
      exact congrArg some hv'

include hsq hA hS hM hQ hC in
/-- **Value of the X25519 kernel on bytes at `p = 2^255 - 19`**: the kernel returns the bytes
    `outW` of `x2 · z2⁻¹` of the ladder state `ladderOut a24 (keyW SK) u` (`0` at `z2 = 0`, as
    RFC 7748), for every `u` whose limbs are the packed limbs `pkLimbsW PK`. -/
theorem x25519BytesBody_value_inv (hp : p = 2 ^ 255 - 19) [Fact p.Prime] (a24 : ZMod p)
    (fuel : Nat) (SK PK : Fin 32 → BitVec 64) (u : ZMod p)
    (hu : pkLimbsW PK = encF lo enc p u) :
    (x25519BytesBody lo a24).denote fuel (.cons PK (.cons SK .nil))
      = some (.cons (outW (encF lo enc p
          ((ladderOut a24 (keyW SK) u).x2 * (ladderOut a24 (keyW SK) u).z2⁻¹))) .nil) := by
  rw [x25519BytesBody_value lo enc Good hsq hA hS hM hQ hC a24 fuel SK PK u hu,
    x25519Out_get_t, pow_invExp_eq_inv hp]

end Kernel

end CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Bytes
