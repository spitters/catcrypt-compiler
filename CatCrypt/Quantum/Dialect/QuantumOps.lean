/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Dialect.Region
public import CatCrypt.Quantum.OpenQASMImport
public import CatCrypt.Quantum.Optimization.CommuteCancel

/-!
# Quantum, classical and angle alphabets of the value level

The operation alphabets of the value level, each a separate type with a signature for the
control-flow layer `Prog` of `CatCrypt.Quantum.Dialect.Region`: quantum operations in value form
(`QOp`), bit operations (`BitOp`) and angle operations on exact angles (`AngOp`). The value-level
programs are `VProg = Prog (QOp ⊕ BitOp)`. A gate is a statement of `qelib1.inc` (`QGate`) on
its operand positions; its traits (`GateTrait`) are read by the passes.

## Main definitions

* `positions`, `GateTrait`, `trait`: operand positions and traits of a statement.
* `QOp`, `BitOp`, `AngOp`: the alphabets, with signatures and the pure meanings of the
  classical ones.
* `VOp`, `VProg`: the operations and programs of the value level.
* `xz`: the XZ gadget of two conditional Pauli operations.
* `renameQ`: a statement with its operands renamed.

## Main results

* `positions_renameQ`: renaming commutes with the operand positions.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.OpenQASMImport (QGate)

namespace CatCrypt.Quantum.Dialect

/-- The operand positions of a statement, in the order of its constructor. -/
def positions {a : ℕ} : QGate a → List (Fin a)
  | .h q | .x q | .y q | .z q | .s q | .sdg q | .t q | .tdg q | .sx q | .sxdg q => [q]
  | .rx q _ | .ry q _ | .rz q _ | .p q _ | .u q _ _ _ | .u2 q _ _ => [q]
  | .cx c t | .cz c t | .swap c t | .cp c t _ => [c, t]
  | .ccx c d t | .ccz c d t => [c, d, t]

/-- The traits of a gate, read by the passes in place of a case analysis on the gate. -/
structure GateTrait (a : ℕ) where
  /-- The commutation kind of the gate at each operand position. -/
  atoms : List (Fin a × Optimization.CommuteCancel.Kind)
  /-- The gate is its own inverse. -/
  selfInv : Bool
  /-- The operand positions are pairwise distinct. -/
  distinct : Bool

/-- The traits of a statement of `qelib1.inc`. -/
def trait {a : ℕ} (g : QGate a) : GateTrait a where
  atoms := match g with
    | .x q | .sx q | .sxdg q | .rx q _ => [(q, .xl)]
    | .z q | .s q | .sdg q | .t q | .tdg q | .rz q _ | .p q _ => [(q, .diag)]
    | .cx c t => [(c, .diag), (t, .xl)]
    | .cz c t | .cp c t _ => [(c, .diag), (t, .diag)]
    | .ccx c d t => [(c, .diag), (d, .diag), (t, .xl)]
    | .ccz c d t => [(c, .diag), (d, .diag), (t, .diag)]
    | g => (positions g).map (·, .other)
  selfInv := match g with
    | .h _ | .x _ | .y _ | .z _ | .cx _ _ | .cz _ _ | .swap _ _ | .ccx _ _ _ | .ccz _ _ _ => true
    | _ => false
  distinct := (positions g).Nodup

/-- The quantum operations in value form. The gate and its arity are attributes; the operands
    are the qubit values, in the order of the operand positions. -/
inductive QOp where
  /-- A qubit in the state zero: no operand, one result. -/
  | alloc
  /-- The qubit is discarded: one operand, no result. -/
  | release
  /-- The statement `g` on `a` qubits. -/
  | gate (a : ℕ) (g : QGate a)
  /-- The statement `g` when the bit operand, given first, is set. -/
  | cgate (a : ℕ) (g : QGate a)
  /-- Measurement in the computational basis: the results are the qubit and the bit. -/
  | measure
  /-- Reset to the state zero. -/
  | reset
  deriving DecidableEq

instance : OpSig QOp where
  ins
    | .alloc => []
    | .release | .measure | .reset => [.qubit]
    | .gate a _ => List.replicate a .qubit
    | .cgate a _ => .bit :: List.replicate a .qubit
  outs
    | .alloc | .reset => [.qubit]
    | .release => []
    | .measure => [.qubit, .bit]
    | .gate a _ | .cgate a _ => List.replicate a .qubit
  ok
    | .gate _ g | .cgate _ g => (trait g).distinct
    | _ => true

/-- The bit operations. -/
inductive BitOp where
  /-- A constant. -/
  | const (b : Bool)
  /-- Negation. -/
  | not
  /-- Conjunction. -/
  | and
  /-- Disjunction. -/
  | or
  /-- Exclusive or. -/
  | xor
  /-- The value of a bit, stored in a new bit. -/
  | store
  deriving DecidableEq, Repr

instance : OpSig BitOp where
  ins
    | .const _ => []
    | .not | .store => [.bit]
    | _ => [.bit, .bit]
  outs _ := [.bit]

instance : OpEval BitOp Bool where
  eval
    | .const b, [] => some [b]
    | .not, [a] => some [!a]
    | .and, [a, b] => some [a && b]
    | .or, [a, b] => some [a || b]
    | .xor, [a, b] => some [Bool.xor a b]
    | .store, [a] => some [a]
    | _, _ => none

/-- The angle operations, on exact angles `a + b·π`. -/
inductive AngOp where
  /-- A constant. -/
  | const (θ : PiLin)
  /-- The sum. -/
  | add
  /-- The negation. -/
  | neg
  deriving DecidableEq

instance : OpSig AngOp where
  ins
    | .const _ => []
    | .neg => [.angle]
    | .add => [.angle, .angle]
  outs _ := [.angle]

instance : OpEval AngOp PiLin where
  eval
    | .const θ, [] => some [θ]
    | .neg, [a] => some [-a]
    | .add, [a, b] => some [a + b]
    | _, _ => none

/-- The operations of the value level: quantum operations and bit operations. -/
abbrev VOp := QOp ⊕ BitOp

/-- A value-level program. -/
abbrev VProg := Prog VOp

/-- **The XZ gadget** `X^x Z^z` on the qubit `q` with the bits `x` and `z`: two conditional
    Pauli operations, through the intermediate value `m`. -/
def xz (x z q m q' : ℕ) (k : VProg) : VProg :=
  .op (.inl (.cgate 1 (.z 0))) [z, q] [m] <| .op (.inl (.cgate 1 (.x 0))) [x, m] [q'] k

/-- A statement with its operands renamed. -/
def renameQ {a n : ℕ} (π : Fin a → Fin n) : QGate a → QGate n
  | .h q => .h (π q) | .x q => .x (π q) | .y q => .y (π q) | .z q => .z (π q)
  | .s q => .s (π q) | .sdg q => .sdg (π q) | .t q => .t (π q) | .tdg q => .tdg (π q)
  | .sx q => .sx (π q) | .sxdg q => .sxdg (π q)
  | .rx q θ => .rx (π q) θ | .ry q θ => .ry (π q) θ | .rz q θ => .rz (π q) θ
  | .p q θ => .p (π q) θ | .u q θ φ l => .u (π q) θ φ l | .u2 q φ l => .u2 (π q) φ l
  | .cx c t => .cx (π c) (π t) | .cz c t => .cz (π c) (π t) | .swap c t => .swap (π c) (π t)
  | .cp c t θ => .cp (π c) (π t) θ
  | .ccx c d t => .ccx (π c) (π d) (π t) | .ccz c d t => .ccz (π c) (π d) (π t)

/-- The operand positions of a renamed statement are the renamed operand positions. -/
@[simp, grind =]
theorem positions_renameQ {a n : ℕ} (π : Fin a → Fin n) (g : QGate a) :
    positions (renameQ π g) = (positions g).map π := by
  cases g <;> rfl

/-! ### Linearity probes -/

/-- Two Toffolis on the same values around statements on other values. -/
example : Linear (.op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
    .op (.inl .alloc) [] [2] <| .op (.inl .alloc) [] [3] <| .op (.inl .alloc) [] [4] <|
    .op (.inl (.gate 3 (.ccx 0 1 2))) [0, 1, 2] [5, 6, 7] <|
    .op (.inl (.gate 1 (.h 0))) [3] [8] <| .op (.inl (.gate 2 (.cx 0 1))) [8, 4] [9, 10] <|
    .op (.inl (.gate 3 (.ccx 0 1 2))) [5, 6, 7] [11, 12, 13] <|
    .op (.inl .measure) [13] [14, 15] <| .done : VProg) := by decide +kernel

/-- Two qubits kept, and three times a qubit allocated, used and released. -/
example : Linear (.op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
    .op (.inl .alloc) [] [2] <| .op (.inl (.gate 3 (.ccx 0 1 2))) [0, 1, 2] [3, 4, 5] <|
    .op (.inl .release) [5] [] <|
    .op (.inl .alloc) [] [6] <| .op (.inl (.gate 3 (.ccx 0 1 2))) [3, 4, 6] [7, 8, 9] <|
    .op (.inl .release) [9] [] <|
    .op (.inl .alloc) [] [10] <| .op (.inl (.gate 3 (.ccx 0 1 2))) [7, 8, 10] [11, 12, 13] <|
    .op (.inl .release) [13] [] <| .done : VProg) := by decide +kernel

/-- A name defined twice is rejected by single assignment. -/
example : ¬ Linear (.op (.inl .alloc) [] [0] <| .op (.inl (.gate 1 (.h 0))) [0] [1] <|
    .op (.inl .alloc) [] [0] <| .op (.inl (.gate 1 (.h 0))) [1] [2] <|
    .op (.inl (.gate 1 (.x 0))) [2] [3] <| .done : VProg) := by decide +kernel

/-- Measurement-based uncomputation with an XZ gadget is linear. -/
example : Linear (.op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
    .op (.inl (.gate 2 (.cx 0 1))) [0, 1] [2, 3] <| .op (.inl (.gate 1 (.h 0))) [3] [4] <|
    .op (.inl .measure) [4] [5, 6] <| .op (.inr (.const false)) [] [7] <|
    xz 7 6 2 8 9 <| .op (.inl .release) [5] [] <| .op (.inl .alloc) [] [10] <|
    .op (.inl (.gate 2 (.cx 0 1))) [9, 10] [11, 12] <| .op (.inl .release) [12] [] <|
    .done : VProg) := by decide +kernel

/-- A conditional with a joined qubit and a joined bit, then a loop carrying a qubit and its
    guard bit, is linear. -/
example : Linear (.op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
    .op (.inl (.gate 1 (.h 0))) [1] [2] <| .op (.inl .measure) [2] [3, 4] <|
    .op (.inl .release) [3] [] <|
    .ifBit 4 (.op (.inl (.gate 1 (.x 0))) [0] [5] <| .op (.inr (.const true)) [] [6] <| .done)
      (.op (.inl (.gate 1 (.z 0))) [0] [7] <| .op (.inr (.const false)) [] [8] <| .done)
      [⟨.qubit, 9, 5, 7⟩, ⟨.bit, 10, 6, 8⟩] <|
    .op (.inl .alloc) [] [11] <|
    .whileBit .done 13
      (.op (.inl (.gate 1 (.h 0))) [14] [15] <| .op (.inl .measure) [15] [16, 17] <| .done)
      [⟨.qubit, 12, 14, 11, 16, 14⟩, ⟨.bit, 18, 13, 10, 17, 13⟩] <|
    .op (.inl .release) [12] [] <| .op (.inl .alloc) [] [19] <|
    .op (.inl (.gate 2 (.cx 0 1))) [9, 19] [20, 21] <| .op (.inl .release) [21] [] <|
    .done : VProg) := by decide +kernel

/-- A gate on one value twice is rejected by the distinctness trait. -/
example : ¬ Linear (.op (.inl (.gate 2 (.cx 0 0))) [0, 1] [2, 3] <| .done : VProg) := by
  decide +kernel

/-! ### Scope probes -/

namespace LinearTest

/-- Two Toffolis on the same values around statements on other values. -/
def exCancel : VProg :=
  .op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <| .op (.inl .alloc) [] [2] <|
  .op (.inl .alloc) [] [3] <| .op (.inl .alloc) [] [4] <|
  .op (.inl (.gate 3 (.ccx 0 1 2))) [0, 1, 2] [5, 6, 7] <|
  .op (.inl (.gate 1 (.h 0))) [3] [8] <|
  .op (.inl (.gate 2 (.cx 0 1))) [8, 4] [9, 10] <|
  .op (.inl (.gate 3 (.ccx 0 1 2))) [5, 6, 7] [11, 12, 13] <|
  .op (.inl .measure) [13] [14, 15] <| .done

/-- Two qubits kept, and three times a qubit allocated, used and released. -/
def exReuse : VProg :=
  .op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
  .op (.inl .alloc) [] [2] <| .op (.inl (.gate 3 (.ccx 0 1 2))) [0, 1, 2] [3, 4, 5] <|
  .op (.inl .release) [5] [] <|
  .op (.inl .alloc) [] [6] <| .op (.inl (.gate 3 (.ccx 0 1 2))) [3, 4, 6] [7, 8, 9] <|
  .op (.inl .release) [9] [] <|
  .op (.inl .alloc) [] [10] <| .op (.inl (.gate 3 (.ccx 0 1 2))) [7, 8, 10] [11, 12, 13] <|
  .op (.inl .release) [13] [] <| .done

/-- Two `X` gates on a qubit, then a classical negation of the qubit result. -/
def cex : VProg :=
  .op (.inl .alloc) [] [0] <| .op (.inl (.gate 1 (.x 0))) [0] [1] <|
  .op (.inl (.gate 1 (.x 0))) [1] [2] <| .op (.inr .not) [2] [3] <| .done

/-- A bit defined inside an arm and read by a conditional gate after the conditional. -/
def armLocal : VProg :=
  .op (.inl .alloc) [] [0] <| .op (.inl .measure) [0] [1, 2] <|
  .ifBit 2 (.op (.inr (.const true)) [] [3] .done) .done [] <|
  .op (.inl (.cgate 1 (.x 0))) [3, 1] [4] <| .op (.inl .release) [4] [] .done

/-- A bit join whose value from the first arm is never defined. -/
def undefJoin : VProg :=
  .op (.inl .alloc) [] [0] <| .op (.inl .measure) [0] [1, 2] <|
  .ifBit 2 .done .done [⟨.bit, 5, 9, 2⟩] <| .op (.inl .release) [1] [] .done

/-- A conditional on the exclusive or of two measured bits. Bits are named 0 to 2, qubits from
    8 on. -/
def ifXor : VProg :=
  .op (.inl .alloc) [] [8] <| .op (.inl .alloc) [] [9] <| .op (.inl .alloc) [] [10] <|
  .op (.inl .measure) [8] [11, 0] <| .op (.inl .measure) [9] [12, 1] <|
  .op (.inr .xor) [0, 1] [2] <|
  .ifBit 2 (.op (.inl (.gate 1 (.x 0))) [10] [13] .done) .done [⟨.qubit, 14, 13, 10⟩] <| .done

/-- Arms that yield different bits, joined as a bit that a later conditional tests. -/
def ifJoin : VProg :=
  .op (.inl .alloc) [] [8] <| .op (.inl .alloc) [] [9] <| .op (.inl .measure) [8] [10, 0] <|
  .ifBit 0 (.op (.inr (.const true)) [] [1] .done) (.op (.inr (.const false)) [] [2] .done)
    [⟨.bit, 3, 1, 2⟩] <|
  .ifBit 3 (.op (.inl (.gate 1 (.x 0))) [9] [11] .done) .done [⟨.qubit, 12, 11, 9⟩] <| .done

/-- A loop on a measured guard: the guard block, a Hadamard and a measurement, is the guard
    region of the loop, run before the first test and after every pass; the qubit is carried, and
    its value after the measurement is its value after the loop. -/
def whileMeasured : VProg :=
  .op (.inl .alloc) [] [8] <|
  .whileBit (.op (.inl (.gate 1 (.h 0))) [11] [12] <| .op (.inl .measure) [12] [13, 0] .done) 0
    .done [⟨.qubit, 14, 11, 8, 13, 13⟩] <| .done

/-- A conditional on a stored copy of the exclusive or of two measured bits. -/
def ifStore : VProg :=
  .op (.inl .alloc) [] [8] <| .op (.inl .alloc) [] [9] <| .op (.inl .alloc) [] [10] <|
  .op (.inl .measure) [8] [11, 0] <| .op (.inl .measure) [9] [12, 1] <|
  .op (.inr .xor) [0, 1] [2] <| .op (.inr .store) [2] [3] <|
  .ifBit 3 (.op (.inl (.gate 1 (.x 0))) [10] [13] .done) .done [⟨.qubit, 14, 13, 10⟩] <| .done

/-- `store` reads one bit and returns its value. -/
example : OpSig.ins BitOp.store = [.bit] ∧ OpSig.outs BitOp.store = [.bit] ∧
    (OpEval.eval BitOp.store [true] : Option (List Bool)) = some [true] ∧
    (OpEval.eval BitOp.store [true, false] : Option (List Bool)) = none := by decide

/-- A store of a computed bit, tested by a later conditional, is linear. -/
example : Linear ifStore := by decide +kernel

/-- A classical read of a qubit result, a bit read outside the arm that defines it, and a join
    of an undefined value are rejected. -/
example : ¬ Linear cex ∧ ¬ Linear armLocal ∧ ¬ Linear undefJoin := by decide +kernel

/-- Straight-line programs, conditionals on computed and joined bits, and a loop on a measured
    guard are linear. -/
example : Linear exCancel ∧ Linear exReuse ∧ Linear ifXor ∧ Linear ifJoin ∧
    Linear whileMeasured := by decide +kernel

end LinearTest

end CatCrypt.Quantum.Dialect
