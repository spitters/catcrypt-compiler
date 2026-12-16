/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import HaxAscent.Ascent.RuntimeOps

/-!
# Leaf lemmas of the checked integer families

The checked families `Add#w`, `Sub#w`, `Mul#w` of `runtimeBuiltins` are partial: their leaf
`checkedLeaf` has no value where Rust panics. Each lemma here is the `corres_app` equation of one
tagged name on integer arguments, under the hypothesis that the operation does not overflow;
the value is the unbounded operation `Hax.add`, `Hax.sub` or `Hax.mul` of the printed surface.
The hypothesis is one conjunction, so that the generator decides it by evaluation at a call
on constant arguments.

The width `size` of `usize` is `Hax.usizeBits`, the platform word size, which does not
reduce. Its lemmas take the bounds of `u32`, the range of `usize` on every platform
(`pow32_le_usize`), so that the hypothesis is decidable.

## Main results

* `addAt_some`, `subAt_some`, `mulAt_some` — a checked family at width `w` on arguments in range
* `add8`, …, `add128`, `add_size`, and likewise `sub` and `mul` — the leaf lemmas, one per
  tagged name, indexed by `#hax_coverage` and `hax_ascend`
-/

@[expose] public section

set_option autoImplicit false

namespace Hax.Ascent.CheckedLeaves

/-- `2 ^ 32` is at most `2 ^ Hax.usizeBits`: a value below `2 ^ 32` lies in the range of
    `usize` on every platform. -/
theorem pow32_le_usize : (2 : Int) ^ 32 ≤ 2 ^ Hax.usizeBits := by
  rcases System.Platform.numBits_eq with h | h <;> simp [Hax.usizeBits, h]

/-- A value below `2 ^ 32` is below `2 ^ Hax.usizeBits`. -/
theorem lt32 {x : Int} (h : x < 2 ^ 32) : x < 2 ^ Hax.usizeBits :=
  Int.lt_of_lt_of_le h pow32_le_usize

variable {base : Builtins} {f : String} {w : Nat}

/-- The checked addition at width `w` on two integers whose sum is in range is their sum. -/
theorem addAt_some (h : parseTag f = some ("Add", w)) {x y : Int}
    (hs : 0 ≤ x ∧ 0 ≤ y ∧ x + y < 2 ^ w) :
    runtimeBuiltins base f [.int x, .int y] = some (.int (Hax.add x y)) := by
  rw [runtimeBuiltins_addAt base h, Hax.uintAddOp, ite_eq_left hs]; rfl

/-- The checked subtraction at width `w` on two integers in range is their difference. -/
theorem subAt_some (h : parseTag f = some ("Sub", w)) {x y : Int}
    (hs : 0 ≤ y ∧ y ≤ x ∧ x < 2 ^ w) :
    runtimeBuiltins base f [.int x, .int y] = some (.int (Hax.sub x y)) := by
  rw [runtimeBuiltins_subAt base h, Hax.uintSubOp, ite_eq_left hs]; rfl

/-- The checked multiplication at width `w` on two integers in range whose product is in
    range is their product. -/
theorem mulAt_some (h : parseTag f = some ("Mul", w)) {x y : Int}
    (hs : 0 ≤ x ∧ x < 2 ^ w ∧ 0 ≤ y ∧ y < 2 ^ w ∧ x * y < 2 ^ w) :
    runtimeBuiltins base f [.int x, .int y] = some (.int (Hax.mul x y)) := by
  rw [runtimeBuiltins_mulAt base h, Hax.uintMulOp, ite_eq_left hs]; rfl

/-- `Add#8` on two integers in range is their sum. -/
theorem add8 (x y : Int) (h : 0 ≤ x ∧ 0 ≤ y ∧ x + y < 2 ^ 8) :
    runtimeBuiltins base "Add#8" [.int x, .int y] = some (.int (Hax.add x y)) :=
  addAt_some (by decide) h

/-- `Add#16` on two integers in range is their sum. -/
theorem add16 (x y : Int) (h : 0 ≤ x ∧ 0 ≤ y ∧ x + y < 2 ^ 16) :
    runtimeBuiltins base "Add#16" [.int x, .int y] = some (.int (Hax.add x y)) :=
  addAt_some (by decide) h

/-- `Add#32` on two integers in range is their sum. -/
theorem add32 (x y : Int) (h : 0 ≤ x ∧ 0 ≤ y ∧ x + y < 2 ^ 32) :
    runtimeBuiltins base "Add#32" [.int x, .int y] = some (.int (Hax.add x y)) :=
  addAt_some (by decide) h

/-- `Add#64` on two integers in range is their sum. -/
theorem add64 (x y : Int) (h : 0 ≤ x ∧ 0 ≤ y ∧ x + y < 2 ^ 64) :
    runtimeBuiltins base "Add#64" [.int x, .int y] = some (.int (Hax.add x y)) :=
  addAt_some (by decide) h

/-- `Add#128` on two integers in range is their sum. -/
theorem add128 (x y : Int) (h : 0 ≤ x ∧ 0 ≤ y ∧ x + y < 2 ^ 128) :
    runtimeBuiltins base "Add#128" [.int x, .int y] = some (.int (Hax.add x y)) :=
  addAt_some (by decide) h

/-- `Add#size` on two integers in the range of `u32` is their sum, on every
    platform. -/
theorem add_size (x y : Int) (h : 0 ≤ x ∧ 0 ≤ y ∧ x + y < 2 ^ 32) :
    runtimeBuiltins base "Add#size" [.int x, .int y] = some (.int (Hax.add x y)) :=
  addAt_some rfl ⟨h.1, h.2.1, Int.lt_of_lt_of_le h.2.2 pow32_le_usize⟩

/-- `Sub#8` on two integers in range is their difference. -/
theorem sub8 (x y : Int) (h : 0 ≤ y ∧ y ≤ x ∧ x < 2 ^ 8) :
    runtimeBuiltins base "Sub#8" [.int x, .int y] = some (.int (Hax.sub x y)) :=
  subAt_some (by decide) h

/-- `Sub#16` on two integers in range is their difference. -/
theorem sub16 (x y : Int) (h : 0 ≤ y ∧ y ≤ x ∧ x < 2 ^ 16) :
    runtimeBuiltins base "Sub#16" [.int x, .int y] = some (.int (Hax.sub x y)) :=
  subAt_some (by decide) h

/-- `Sub#32` on two integers in range is their difference. -/
theorem sub32 (x y : Int) (h : 0 ≤ y ∧ y ≤ x ∧ x < 2 ^ 32) :
    runtimeBuiltins base "Sub#32" [.int x, .int y] = some (.int (Hax.sub x y)) :=
  subAt_some (by decide) h

/-- `Sub#64` on two integers in range is their difference. -/
theorem sub64 (x y : Int) (h : 0 ≤ y ∧ y ≤ x ∧ x < 2 ^ 64) :
    runtimeBuiltins base "Sub#64" [.int x, .int y] = some (.int (Hax.sub x y)) :=
  subAt_some (by decide) h

/-- `Sub#128` on two integers in range is their difference. -/
theorem sub128 (x y : Int) (h : 0 ≤ y ∧ y ≤ x ∧ x < 2 ^ 128) :
    runtimeBuiltins base "Sub#128" [.int x, .int y] = some (.int (Hax.sub x y)) :=
  subAt_some (by decide) h

/-- `Sub#size` on two integers in the range of `u32` is their difference, on every
    platform. -/
theorem sub_size (x y : Int) (h : 0 ≤ y ∧ y ≤ x ∧ x < 2 ^ 32) :
    runtimeBuiltins base "Sub#size" [.int x, .int y] = some (.int (Hax.sub x y)) :=
  subAt_some rfl ⟨h.1, h.2.1, Int.lt_of_lt_of_le h.2.2 pow32_le_usize⟩

/-- `Mul#8` on two integers in range is their product. -/
theorem mul8 (x y : Int) (h : 0 ≤ x ∧ x < 2 ^ 8 ∧ 0 ≤ y ∧ y < 2 ^ 8 ∧ x * y < 2 ^ 8) :
    runtimeBuiltins base "Mul#8" [.int x, .int y] = some (.int (Hax.mul x y)) :=
  mulAt_some (by decide) h

/-- `Mul#16` on two integers in range is their product. -/
theorem mul16 (x y : Int) (h : 0 ≤ x ∧ x < 2 ^ 16 ∧ 0 ≤ y ∧ y < 2 ^ 16 ∧ x * y < 2 ^ 16) :
    runtimeBuiltins base "Mul#16" [.int x, .int y] = some (.int (Hax.mul x y)) :=
  mulAt_some (by decide) h

/-- `Mul#32` on two integers in range is their product. -/
theorem mul32 (x y : Int) (h : 0 ≤ x ∧ x < 2 ^ 32 ∧ 0 ≤ y ∧ y < 2 ^ 32 ∧ x * y < 2 ^ 32) :
    runtimeBuiltins base "Mul#32" [.int x, .int y] = some (.int (Hax.mul x y)) :=
  mulAt_some (by decide) h

/-- `Mul#64` on two integers in range is their product. -/
theorem mul64 (x y : Int) (h : 0 ≤ x ∧ x < 2 ^ 64 ∧ 0 ≤ y ∧ y < 2 ^ 64 ∧ x * y < 2 ^ 64) :
    runtimeBuiltins base "Mul#64" [.int x, .int y] = some (.int (Hax.mul x y)) :=
  mulAt_some (by decide) h

/-- `Mul#128` on two integers in range is their product. -/
theorem mul128 (x y : Int) (h : 0 ≤ x ∧ x < 2 ^ 128 ∧ 0 ≤ y ∧ y < 2 ^ 128 ∧ x * y < 2 ^ 128) :
    runtimeBuiltins base "Mul#128" [.int x, .int y] = some (.int (Hax.mul x y)) :=
  mulAt_some (by decide) h

/-- `Mul#size` on two integers in the range of `u32` is their product, on every
    platform. -/
theorem mul_size (x y : Int) (h : 0 ≤ x ∧ x < 2 ^ 32 ∧ 0 ≤ y ∧ y < 2 ^ 32 ∧ x * y < 2 ^ 32) :
    runtimeBuiltins base "Mul#size" [.int x, .int y] = some (.int (Hax.mul x y)) :=
  mulAt_some rfl ⟨h.1, lt32 h.2.1, h.2.2.1, lt32 h.2.2.2.1, lt32 h.2.2.2.2⟩

end Hax.Ascent.CheckedLeaves
