/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import HaxLean.Runtime

/-!
# Index arithmetic at the platform word width

Extracted code computes a word index by shifting a `usize` at width `Hax.usizeBits`, which is
32 or 64. For an index below `2 ^ 32` the shift is division by a power of two on either
platform, so the statements here need no case split on the width.

## Main definitions

None.

## Main results

* `usizeBits_ge` — the platform word has at least 32 bits.
* `shr_w_usize` — a right shift at width `usizeBits` of an index below `2 ^ 32` is division by
  a power of two.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Hax.UsizeIndex

/-- The platform word is 32 or 64 bits wide, so at least 32. -/
theorem usizeBits_ge : 32 ≤ Hax.usizeBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Hax.usizeBits, h]

/-- A right shift by `k` at the platform width of a natural `a < 2 ^ 32` is `a / 2 ^ k`. -/
@[simp, grind =]
theorem shr_w_usize (a k : Nat) (ha : a < 2 ^ 32) :
    Hax.shr_w Hax.usizeBits (a : Int) (k : Int) = ((a / 2 ^ k : Nat) : Int) := by
  have hlt : (a : Int) < 2 ^ Hax.usizeBits := by
    have h : a < 2 ^ Hax.usizeBits :=
      Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) usizeBits_ge)
    exact_mod_cast h
  rw [Hax.shr_w_natCast_of_lt k (Int.natCast_nonneg a) hlt]
  simp

end CatCrypt.Hax.UsizeIndex
