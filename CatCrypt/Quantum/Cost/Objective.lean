/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.OpenQASMImport
public import CatCrypt.Quantum.Cost.AngleT

/-!
# Cost components and objectives

## Main definitions

* `Res`: the cost components of a program, with `Res.add` and `Res.sup`.
* `Res.ofQGate`, `Res.ofStmts`: the components of a statement and of a statement list.
* `Objective`, `Objective.eval`: the objectives and their values at the components.
* `Objective.tFirst`: whether an objective orders statement lists by the T-cost first.
* `guarded`: a pass under the guard of an objective.

## Main results

* `Res.add_le_add`, `Res.sup_le_sup`: componentwise monotonicity of `Res.add` and `Res.sup`.
* `Objective.eval_mono`: every objective is monotone in the components.
* `guarded_le`: a guarded pass does not raise its objective.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum
open CatCrypt.Quantum.OpenQASMImport (QGate)

namespace CatCrypt.Quantum.Dialect


/-- The cost components of a program or a statement list. -/
structure Res where
  /-- Statements of `T`-cost one: `T`, its adjoint and each rotation by an odd multiple of
  `π/4`, those inside `u`, `u2` and `cp` included. It differs from the number of `T` gates of the
  lowering: a Toffoli has none here and seven there, and a rotation by `π/4` is one here and no
  `T` gate there. -/
  quarter : ℕ := 0
  /-- Rotations by an angle that is not a multiple of `π/4`. -/
  rot : ℕ := 0
  /-- Two-qubit gates of the lowering outside the Toffolis: a `cx` or `cz` is one, a `swap`
  three, a `cp` two, a Toffoli none. -/
  nonTofTwoQ : ℕ := 0
  /-- Toffoli and doubly controlled `Z`. -/
  tof : ℕ := 0
  /-- Other statements. -/
  one : ℕ := 0
  /-- Measurements. -/
  meas : ℕ := 0
  /-- The peak number of live qubits. -/
  width : ℕ := 0

instance : Preorder Res where
  le a b := a.quarter ≤ b.quarter ∧ a.rot ≤ b.rot ∧ a.nonTofTwoQ ≤ b.nonTofTwoQ ∧
    a.tof ≤ b.tof ∧ a.one ≤ b.one ∧ a.meas ≤ b.meas ∧ a.width ≤ b.width
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
    h₁.2.2.2.2.2.1.trans h₂.2.2.2.2.2.1, h₁.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2⟩

/-- Componentwise sum; the widths are joined. -/
def Res.add (a b : Res) : Res :=
  ⟨a.quarter + b.quarter, a.rot + b.rot, a.nonTofTwoQ + b.nonTofTwoQ, a.tof + b.tof,
    a.one + b.one, a.meas + b.meas, max a.width b.width⟩

/-- Componentwise maximum: the two arms of a conditional. -/
def Res.sup (a b : Res) : Res :=
  ⟨max a.quarter b.quarter, max a.rot b.rot, max a.nonTofTwoQ b.nonTofTwoQ, max a.tof b.tof,
    max a.one b.one, max a.meas b.meas, max a.width b.width⟩

/-- The components of a rotation by `θ`. -/
def rotRes (θ : PiLin) : Res :=
  match angleTCost θ with
  | 0 => { one := 1 }
  | 1 => { quarter := 1 }
  | _ => { rot := 1 }

/-- The components of a statement. -/
def Res.ofQGate {a : ℕ} : QGate a → Res
  | .t _ | .tdg _ => { quarter := 1 }
  | .rx _ θ | .ry _ θ | .rz _ θ | .p _ θ => rotRes θ
  | .u _ θ φ l => ((rotRes θ).add (rotRes φ)).add (rotRes l)
  | .u2 _ φ l => (rotRes φ).add (rotRes l)
  | .cx _ _ | .cz _ _ => { nonTofTwoQ := 1 }
  | .swap _ _ => { nonTofTwoQ := 3 }
  | .cp _ _ θ => (rotRes θ).add { nonTofTwoQ := 2 }
  | .ccx _ _ _ | .ccz _ _ _ => { tof := 1 }
  | _ => { one := 1 }

/-- The estimated `T` count: one per quarter rotation, 100 per rotation, 7 per Toffoli. -/
def Res.estT (r : Res) : ℕ := r.quarter + 100 * r.rot + 7 * r.tof

/-- The two-qubit gates (CNOT and CZ) of the lowering: those outside the Toffolis and six per
Toffoli. -/
def Res.twoQ (r : Res) : ℕ := r.nonTofTwoQ + 6 * r.tof

/-- The sum of the components other than the measurements and the width: a `swap`, a `cp` and a
`u` each count as the rotations and two-qubit gates they contain, a Toffoli as one. -/
def Res.size (r : Res) : ℕ := r.quarter + r.rot + r.nonTofTwoQ + r.tof + r.one

/-- The objectives a program or a command line names. -/
inductive Objective where
  /-- The number of statements (`List.length` of a statement list), of gates (`Circuit.gateCount`)
  or of units (`Res.size`), at the statement, gate and value level. -/
  | gates
  /-- The statement `T`-cost (`stmtTCost`), then the statements, at the statement level; the gate
  `T`-cost (`segTCost`), then the gates, at the gate level; the estimated `T` count
  (`Res.estT`), then the units, at the value level. -/
  | t
  /-- The `cx` statements (`cxCount`), then the statements, at the statement level; the
  two-qubit gates (`segTwoQCount`), then the gates, at the gate level; the two-qubit gates
  (`Res.twoQ`: a Toffoli counted six times), then the units, at the value level. -/
  | cx
  /-- Qubits times the `T` cost: ordered by the statement `T`-cost at the statement level, by the
  gate `T`-cost at the gate level, and the width times `Res.estT` at the value level. -/
  | volume
  /-- Toffolis times peak qubits (`Res.tof * Res.width`) at the value level; the statement level
  orders by the statements as at `gates`, and the gate level has no reading. -/
  | toffoliPeak
  deriving DecidableEq

/-- The value of an objective at the components. -/
def Objective.eval : Objective → Res → ℕ
  | .gates, r => r.size
  | .t, r => 1000000 * r.estT + r.size
  | .cx, r => 1000000 * r.twoQ + r.size
  | .volume, r => r.width * r.estT
  | .toffoliPeak, r => r.tof * r.width

/-- The objective named by a command-line argument. -/
def Objective.ofString? : String → Option Objective
  | "gates" => some .gates
  | "t" => some .t
  | "cx" => some .cx
  | "volume" => some .volume
  | "toffoli-peak" => some .toffoliPeak
  | _ => none

/-- Whether an objective orders statement lists by the T-cost first: true at `t` and at
`volume`, since a pass that keeps the register orders the volume as the T-cost. -/
def Objective.tFirst : Objective → Bool
  | .t | .volume => true
  | .gates | .cx | .toffoliPeak => false

/-- Every objective is monotone in the components. -/
theorem Objective.eval_mono (J : Objective) : Monotone J.eval := by
  intro a b h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases J <;> simp only [Objective.eval, Res.estT, Res.size, Res.twoQ] <;>
    first | omega | exact Nat.mul_le_mul (by omega) (by omega)

/-- A pass that raises no component raises no objective, at any carrier `α` with components
    `res`. -/
theorem objective_le {α : Type} (res : α → Res) (J : Objective) {p q : α} (h : res p ≤ res q) :
    J.eval (res p) ≤ J.eval (res q) :=
  J.eval_mono h

/-- A pass under the guard of an objective: its result when the objective does not rise. -/
def guarded {α : Type} (res : α → Res) (J : Objective) (pass : α → α) (p : α) : α :=
  if J.eval (res (pass p)) ≤ J.eval (res p) then pass p else p

/-- A guarded pass does not raise its objective. -/
theorem guarded_le {α : Type} (res : α → Res) (J : Objective) (pass : α → α) (p : α) :
    J.eval (res (guarded res J pass p)) ≤ J.eval (res p) := by
  unfold guarded
  split <;> omega

/-- The components of a statement list. -/
def Res.ofStmts {n : ℕ} (l : List (QGate n)) : Res := l.foldr (fun g r => (Res.ofQGate g).add r) {}

/-- Componentwise addition is monotone in both arguments. -/
theorem Res.add_le_add {a b c d : Res} (h₁ : a ≤ b) (h₂ : c ≤ d) : a.add c ≤ b.add d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h₁
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h₂
  exact ⟨by simp only [Res.add]; omega, by simp only [Res.add]; omega,
    by simp only [Res.add]; omega, by simp only [Res.add]; omega,
    by simp only [Res.add]; omega, by simp only [Res.add]; omega,
    by simp only [Res.add]; omega⟩

/-- Componentwise maximum is monotone in both arguments. -/
theorem Res.sup_le_sup {a b c d : Res} (h₁ : a ≤ b) (h₂ : c ≤ d) : a.sup c ≤ b.sup d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h₁
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h₂
  exact ⟨by simp only [Res.sup]; omega, by simp only [Res.sup]; omega,
    by simp only [Res.sup]; omega, by simp only [Res.sup]; omega,
    by simp only [Res.sup]; omega, by simp only [Res.sup]; omega,
    by simp only [Res.sup]; omega⟩

end CatCrypt.Quantum.Dialect
