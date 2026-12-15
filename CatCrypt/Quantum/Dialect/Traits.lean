/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Dialect.Region
public import CatCrypt.Quantum.Dialect.QuantumOps
public import CatCrypt.Quantum.Cost.Objective
public import CatCrypt.Quantum.Dialect.OfVIR

/-!
# Operation traits of the value level

The syntactic traits of an operation alphabet that the passes over `Prog O` read in place of a
case analysis on the operations: self-inverse, cost components, commutation kinds per qubit
operand, pinning to a resource named by an attribute, pass-through of qubit operands,
measurement, classical control, the Clifford property, allocation and release, and the operand
positions at which a zero value makes the operation the identity. Every field has the default of
an alphabet about which nothing is known, so a pass written over `OpTraits O` applies to every
front that reaches `Prog O`.

The wire operations of a dynamic circuit, whose instance has every operation pinned, are an
alphabet of the development tree; their instance is stated beside them.

## Main definitions

* `OpTraits`: the trait interface of an alphabet, with defaults.
* `cliffQ`, `kindsQ`, `ctrlPosQ`: the Clifford statements of `qelib1.inc`, the kinds of a
  statement at its operand positions and its control positions.
* Instances for `QOp`, `BitOp`, `AngOp`, sums of alphabets, and (at low priority, with the
  defaults) the operations of a VIR dialect.
* `Prog.resGo`, `Prog.res`: the cost components of a program over an alphabet with traits.

## Main results

* `Prog.res_width`: the width component of `Prog.res` is the peak number of live values.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.OpenQASMImport (QGate)
open CatCrypt.Quantum.Optimization.CommuteCancel (Kind)

namespace CatCrypt.Quantum.Dialect

/-- The traits of an operation alphabet read by the passes. Every field has the default of an
    alphabet about which nothing is known. -/
class OpTraits (O : Type) where
  /-- The operation is its own inverse. -/
  selfInv : O → Bool := fun _ => false
  /-- The cost components; the Toffoli cost is the component `tof`. -/
  cost : O → Res := fun _ => {}
  /-- The commutation kind at each qubit operand, in operand order. -/
  kinds : O → List Kind := fun _ => []
  /-- The operation acts on a resource named by an attribute, not by a value. -/
  pinned : O → Bool := fun _ => false
  /-- The qubit results are the qubit operands, position by position. -/
  thru : O → Bool := fun _ => false
  /-- The operation measures. -/
  measures : O → Bool := fun _ => false
  /-- The first operand is a bit and the operation is the identity when it is unset. -/
  cond : O → Bool := fun _ => false
  /-- The operation is Clifford. -/
  clifford : O → Bool := fun _ => false
  /-- The operation allocates its one result. -/
  allocs : O → Bool := fun _ => false
  /-- The operation releases its one operand. -/
  releases : O → Bool := fun _ => false
  /-- The operand positions at which a value in the state zero makes the operation the
      identity. -/
  ctrlPos : O → List ℕ := fun _ => []

/-- The Clifford statements of `qelib1.inc`. -/
def cliffQ {a : ℕ} : QGate a → Bool
  | .h _ | .x _ | .y _ | .z _ | .s _ | .sdg _ | .sx _ | .sxdg _ => true
  | .cx _ _ | .cz _ _ | .swap _ _ => true
  | _ => false

/-- The kind of a statement at each operand position; a position without an atom is of kind
    `other`. -/
def kindsQ {a : ℕ} (g : QGate a) : List Kind :=
  (List.finRange a).map fun i => ((trait g).atoms.lookup i).getD .other

/-- The operand positions of a statement at which a value in the state zero makes it the
    identity. -/
def ctrlPosQ {a : ℕ} : QGate a → List (Fin a)
  | .cx c _ => [c]
  | .ccx c d _ => [c, d]
  | .cz c t => [c, t]
  | .ccz c d t => [c, d, t]
  | .cp c t _ => [c, t]
  | _ => []

/-- The traits of the quantum operations: those of the statement for a gate, the bit operand
    first for a classically controlled gate. -/
instance : OpTraits QOp where
  selfInv
    | .gate _ g => (trait g).selfInv
    | _ => false
  cost
    | .gate _ g | .cgate _ g => Res.ofQGate g
    | .measure => { meas := 1 }
    | _ => {}
  kinds
    | .gate _ g | .cgate _ g => kindsQ g
    | .measure | .reset | .release => [.other]
    | .alloc => []
  thru
    | .gate _ _ | .cgate _ _ | .measure | .reset => true
    | _ => false
  measures
    | .measure => true
    | _ => false
  cond
    | .cgate _ _ => true
    | _ => false
  clifford
    | .gate _ g | .cgate _ g => cliffQ g
    | _ => true
  allocs
    | .alloc => true
    | _ => false
  releases
    | .release => true
    | _ => false
  ctrlPos
    | .gate _ g => (ctrlPosQ g).map (·.val)
    | .cgate _ g => 0 :: (ctrlPosQ g).map (·.val + 1)
    | _ => []

/-- A pure classical alphabet has the default traits. -/
instance : OpTraits BitOp := {}

/-- The angle operations have the default traits. -/
instance : OpTraits AngOp := {}

/-- The traits of a sum of alphabets: those of the summand. -/
instance {O₁ O₂ : Type} [OpTraits O₁] [OpTraits O₂] : OpTraits (O₁ ⊕ O₂) where
  selfInv := Sum.elim OpTraits.selfInv OpTraits.selfInv
  cost := Sum.elim OpTraits.cost OpTraits.cost
  kinds := Sum.elim OpTraits.kinds OpTraits.kinds
  pinned := Sum.elim OpTraits.pinned OpTraits.pinned
  thru := Sum.elim OpTraits.thru OpTraits.thru
  measures := Sum.elim OpTraits.measures OpTraits.measures
  cond := Sum.elim OpTraits.cond OpTraits.cond
  clifford := Sum.elim OpTraits.clifford OpTraits.clifford
  allocs := Sum.elim OpTraits.allocs OpTraits.allocs
  releases := Sum.elim OpTraits.releases OpTraits.releases
  ctrlPos := Sum.elim OpTraits.ctrlPos OpTraits.ctrlPos

/-- The operations of a VIR dialect, as erased by `eraseGo`, have the default traits; a
    dialect with quantum operations gives an instance of its own, which takes precedence. -/
instance (priority := low) ofDialect
    (d : CatCrypt.Crypto.SecureCompilation.VIR.Dialect.{0, 0}) : OpTraits d.Op := {}

/-- The components of a program without the width, for the components `cost` of the
    operations: sums along a path, the maximum over the arms of a conditional, the guard region
    and one pass of a loop. -/
def Prog.resGo {O : Type} (cost : O → Res) : Prog O → Res
  | .done => {}
  | .op o _ _ k => (cost o).add (Prog.resGo cost k)
  | .ifBit _ t e _ k => ((Prog.resGo cost t).sup (Prog.resGo cost e)).add (Prog.resGo cost k)
  | .whileBit g _ body _ k =>
      ((Prog.resGo cost g).add (Prog.resGo cost body)).add (Prog.resGo cost k)

/-- The cost components of a program over an alphabet with traits: the sum of the operation
    costs along its regions, and the peak number of live qubit values as the width. -/
def Prog.res {O : Type} [OpSig O] [OpTraits O] (p : Prog O) : Res :=
  { Prog.resGo OpTraits.cost p with width := peakLive p }

/-- The width component of the components of a program is its peak number of live values. -/
@[simp, grind =]
theorem Prog.res_width {O : Type} [OpSig O] [OpTraits O] (p : Prog O) :
    (Prog.res p).width = peakLive p := rfl

/-! ### Probes -/

/-- Two Toffolis on the same values around a CNOT: Toffoli cost two, width four. -/
example : (Prog.res (.op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
    .op (.inl .alloc) [] [2] <| .op (.inl .alloc) [] [3] <|
    .op (.inl (.gate 3 (.ccx 0 1 2))) [0, 1, 2] [4, 5, 6] <|
    .op (.inl (.gate 2 (.cx 0 1))) [4, 3] [7, 8] <|
    .op (.inl (.gate 3 (.ccx 0 1 2))) [7, 5, 6] [9, 10, 11] <| .done : VProg)).tof = 2 ∧
  (Prog.res (.op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
    .op (.inl .alloc) [] [2] <| .op (.inl .alloc) [] [3] <| .done : VProg)).width = 4 := by
  decide +kernel

/-- The traits of a Toffoli at the value level. -/
example : OpTraits.selfInv (Sum.inl (QOp.gate 3 (.ccx 0 1 2)) : VOp) = true ∧
    OpTraits.kinds (Sum.inl (QOp.gate 3 (.ccx 0 1 2)) : VOp) = [.diag, .diag, .xl] ∧
    OpTraits.ctrlPos (Sum.inl (QOp.cgate 3 (.ccx 0 1 2)) : VOp) = [0, 1, 2] ∧
    OpTraits.selfInv (Sum.inr BitOp.not : VOp) = false := by
  decide +kernel

/-- The operations of every VIR dialect have traits. -/
example (d : CatCrypt.Crypto.SecureCompilation.VIR.Dialect.{0, 0}) (o : d.Op) :
    OpTraits.selfInv o = false := rfl

end CatCrypt.Quantum.Dialect
