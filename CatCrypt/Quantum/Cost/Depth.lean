/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.Cost.Objective
public import CatCrypt.Quantum.Dialect.QuantumOps

/-!
# Depth of value-level programs

The `T` depth and the depth of a program `Prog O` are the lengths of the longest paths of its
def-use graph, counting the `T` layers and all layers of the operations. They are not components
of `Res`: under sequencing a depth is neither a sum nor a maximum of the depths of the parts.

The depth of a loop is a one-pass bound along the path guard, body, guard: the guard region runs
on the initial values, the body runs under the time of the test bit, and the guard region runs
again on the yields of the body, whose end gives the exit times and the next test.

## Main definitions

* `DepthRes`: the `T` depth and the depth, ordered componentwise.
* `OpDepth`: the depth increment of an operation, with instances for `QOp`, `BitOp` and sums.
* `depthGo`, `Prog.tdepth`, `Prog.depth`: the ready time of every value and the running
  maximum, and the depths of a closed program.
* `DepthObjective`, `DepthObjective.eval`: the objectives that read the depths.

## Main results

* `le_depthGo`: the running maximum only grows.
* `tdepth_le_depth`: the `T` depth is at most the depth.
* `DepthObjective.eval_mono`: every depth objective is monotone in the components and depths.
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.OpenQASMImport (QGate)

namespace CatCrypt.Quantum.Dialect

/-- The depth components of a program: the `T` depth and the depth. -/
structure DepthRes where
  /-- The number of `T` layers on the longest path. -/
  tdepth : ℕ := 0
  /-- The number of layers on the longest path. -/
  depth : ℕ := 0
  deriving DecidableEq, Repr

instance : Preorder DepthRes where
  le a b := a.tdepth ≤ b.tdepth ∧ a.depth ≤ b.depth
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- Componentwise maximum. -/
def DepthRes.sup (a b : DepthRes) : DepthRes := ⟨max a.tdepth b.tdepth, max a.depth b.depth⟩

/-- Componentwise sum. -/
def DepthRes.add (a b : DepthRes) : DepthRes := ⟨a.tdepth + b.tdepth, a.depth + b.depth⟩

/-- The `T` depth is at most the depth. -/
def DepthRes.Bal (a : DepthRes) : Prop := a.tdepth ≤ a.depth

/-- The depth increment of the operations of `O`: what an operation adds to the times of its
    operands. -/
class OpDepth (O : Type) where
  /-- The increment of the `T` depth and of the depth. -/
  step : O → DepthRes
  /-- An operation adds no more to the `T` depth than to the depth. -/
  step_bal : ∀ o, (step o).Bal

/-- The increment of a sum of alphabets. -/
instance {O₁ O₂ : Type} [OpDepth O₁] [OpDepth O₂] : OpDepth (O₁ ⊕ O₂) where
  step := Sum.elim OpDepth.step OpDepth.step
  step_bal o := by cases o <;> exact OpDepth.step_bal _

/-- The increment of a statement: one layer, and one `T` layer when the statement has a
    positive estimated `T` count. A Toffoli and a non-Clifford rotation each count one `T` layer,
    as do `t`, `tdg` and a `cp` at a non-Clifford angle; `cp (π/2)` counts none, since its
    estimated `T` count is 0. -/
def qgateDepth {a : ℕ} (g : QGate a) : DepthRes :=
  ⟨if (Res.ofQGate g).estT = 0 then 0 else 1, 1⟩

/-- The increment of a quantum operation: a statement, controlled or not, as `qgateDepth`; a
    measurement and a reset one layer; an allocation and a release nothing. -/
instance : OpDepth QOp where
  step
    | .gate _ g | .cgate _ g => qgateDepth g
    | .measure | .reset => ⟨0, 1⟩
    | .alloc | .release => {}
  step_bal o := by
    cases o <;> simp only [DepthRes.Bal, qgateDepth] <;> first | omega | (split <;> omega)

/-- Bit operations add nothing to the depths. -/
instance : OpDepth BitOp where
  step _ := {}
  step_bal _ := le_rfl

/-- The time at which the operands `ins` are ready, under the control time `c`. -/
def readyAt (c : DepthRes) (s : ℕ → DepthRes) (ins : List ℕ) : DepthRes :=
  ins.foldr (fun i a => (s i).sup a) c

/-- **The depth pass.** Under the control time `c`, from the ready times `s` and the running
    maximum `m`: the ready times after the program and the running maximum. The results of an
    operation are ready at the time of its operands plus its increment; the arms of a conditional
    run under the time of the condition bit, and a joined value is ready at the later of its two
    arm values; a loop is one pass of the path guard, body, guard: the guard region runs on the
    initial values, the body under the time of its test bit, and the guard region again on the
    yields of the body; a carried value is ready after the loop at the later of its exit time at
    the end of the first and of the second run of the guard region, and after the tests of both. -/
def depthGo {O : Type} [OpDepth O] :
    DepthRes → (ℕ → DepthRes) → DepthRes → Prog O → (ℕ → DepthRes) × DepthRes
  | _, s, m, .done => (s, m)
  | c, s, m, .op o ins outs k =>
      let t := (readyAt c s ins).add (OpDepth.step o)
      depthGo c (setAll s outs (outs.map fun _ => t)) (m.sup t) k
  | c, s, m, .ifBit b t e js k =>
      let c' := c.sup (s b)
      let rt := depthGo c' s m t
      let re := depthGo c' s m e
      depthGo c (setAll s (js.map (·.out)) (js.map fun j => (rt.1 j.thn).sup (re.1 j.els)))
        (rt.2.sup re.2) k
  | c, s, m, .whileBit g b body cs k =>
      let s₁ := setAll s (cs.map (·.param)) (cs.map (s ·.init))
      let rg := depthGo c s₁ m g
      let c' := c.sup (rg.1 b)
      let rb := depthGo c' rg.1 rg.2 body
      let s₂ := setAll rb.1 (cs.map (·.param)) (cs.map (rb.1 ·.yld))
      let rg₂ := depthGo c' s₂ rb.2 g
      let c'' := c'.sup (rg₂.1 b)
      depthGo c (setAll s (cs.map (·.out))
        (cs.map fun x => ((rg₂.1 x.exit).sup (rg.1 x.exit)).sup c'')) rg₂.2 k

/-- The `T` depth of a closed program. -/
def Prog.tdepth {O : Type} [OpDepth O] (p : Prog O) : ℕ := (depthGo {} (fun _ => {}) {} p).2.tdepth

/-- The depth of a closed program. -/
def Prog.depth {O : Type} [OpDepth O] (p : Prog O) : ℕ := (depthGo {} (fun _ => {}) {} p).2.depth

/-- A componentwise maximum is above its first argument. -/
theorem DepthRes.le_sup_left (a b : DepthRes) : a ≤ a.sup b :=
  ⟨le_max_left _ _, le_max_left _ _⟩

/-- A componentwise maximum is above its second argument. -/
theorem DepthRes.le_sup_right (a b : DepthRes) : b ≤ a.sup b :=
  ⟨le_max_right _ _, le_max_right _ _⟩

/-- **The running maximum only grows** along the depth pass. -/
theorem le_depthGo {O : Type} [OpDepth O] (p : Prog O) :
    ∀ (c : DepthRes) (s : ℕ → DepthRes) (m : DepthRes), m ≤ (depthGo c s m p).2 := by
  induction p with
  | done =>
    intro c s m
    simp [depthGo]
  | op o ins outs k ih =>
    intro c s m
    exact (DepthRes.le_sup_left _ _).trans (ih _ _ _)
  | ifBit b t e js k iht ihe ihk =>
    intro c s m
    exact (iht _ _ _).trans ((DepthRes.le_sup_left _ _).trans (ihk _ _ _))
  | whileBit g b body cs k ihg ihb ihk =>
    intro c s m
    exact (ihg _ _ _).trans ((ihb _ _ _).trans ((ihg _ _ _).trans (ihk _ _ _)))

/-- Balance is kept by a componentwise maximum. -/
theorem DepthRes.Bal.sup {a b : DepthRes} (ha : a.Bal) (hb : b.Bal) : (a.sup b).Bal := by
  unfold DepthRes.Bal DepthRes.sup at *
  grind

/-- Balance is kept by a componentwise sum. -/
theorem DepthRes.Bal.add {a b : DepthRes} (ha : a.Bal) (hb : b.Bal) : (a.add b).Bal := by
  unfold DepthRes.Bal DepthRes.add at *
  grind

/-- The ready time of balanced operands under a balanced control time is balanced. -/
theorem readyAt_bal {c : DepthRes} {s : ℕ → DepthRes} (hc : c.Bal) (hs : ∀ i, (s i).Bal)
    (ins : List ℕ) : (readyAt c s ins).Bal := by
  induction ins with
  | nil => exact hc
  | cons i ins ih => exact (hs i).sup ih

/-- A store set at balanced values stays balanced. -/
theorem setAll_bal {s : ℕ → DepthRes} (hs : ∀ i, (s i).Bal) :
    ∀ (ns : List ℕ) (vs : List DepthRes), (∀ v ∈ vs, v.Bal) → ∀ i, (setAll s ns vs i).Bal := by
  intro ns
  induction ns with
  | nil => intro vs _ i; cases vs <;> exact hs i
  | cons n ns ih =>
    intro vs hv i
    cases vs with
    | nil => exact hs i
    | cons v vs =>
      simp only [setAll]
      split
      · grind
      · grind

/-- The depth pass keeps the ready times and the running maximum balanced. -/
theorem depthGo_bal {O : Type} [OpDepth O] (p : Prog O) :
    ∀ (c : DepthRes) (s : ℕ → DepthRes) (m : DepthRes), c.Bal → (∀ i, (s i).Bal) → m.Bal →
      (∀ i, ((depthGo c s m p).1 i).Bal) ∧ (depthGo c s m p).2.Bal := by
  induction p with
  | done =>
    intro c s m _ hs hm
    simp [depthGo, hs, hm]
  | op o ins outs k ih =>
    intro c s m hc hs hm
    have ht := (readyAt_bal hc hs ins).add (OpDepth.step_bal o)
    exact ih _ _ _ hc (setAll_bal hs _ _ (by simp only [List.mem_map]; grind)) (hm.sup ht)
  | ifBit b t e js k iht ihe ihk =>
    intro c s m hc hs hm
    have hc' := hc.sup (hs b)
    obtain ⟨hts, htm⟩ := iht _ s m hc' hs hm
    obtain ⟨hes, hem⟩ := ihe _ s m hc' hs hm
    exact ihk _ _ _ hc (setAll_bal hs _ _ (by simp only [List.mem_map]; grind [DepthRes.Bal.sup]))
      (htm.sup hem)
  | whileBit g b body cs k ihg ihb ihk =>
    intro c s m hc hs hm
    have hs₁ := setAll_bal hs (cs.map (·.param)) (cs.map (s ·.init))
      (by simp only [List.mem_map]; grind)
    obtain ⟨hgs, hgm⟩ := ihg _ _ m hc hs₁ hm
    have hc' := hc.sup (hgs b)
    obtain ⟨hbs, hbm⟩ := ihb _ _ _ hc' hgs hgm
    simp only [depthGo]
    generalize depthGo c (setAll s (cs.map (·.param)) (cs.map (s ·.init))) m g = rg at *
    generalize depthGo (c.sup (rg.1 b)) rg.1 rg.2 body = rb at *
    obtain ⟨hs₂, hm₂⟩ := ihg (c.sup (rg.1 b)) (setAll rb.1 (cs.map (·.param))
      (cs.map (rb.1 ·.yld))) rb.2 hc' (setAll_bal hbs _ _ (by simp only [List.mem_map]; grind)) hbm
    exact ihk _ _ _ hc (setAll_bal hs _ _ (by simp only [List.mem_map]; grind [DepthRes.Bal.sup]))
      hm₂

/-- **The `T` depth of a program is at most its depth.** -/
theorem tdepth_le_depth {O : Type} [OpDepth O] (p : Prog O) : p.tdepth ≤ p.depth :=
  (depthGo_bal p {} (fun _ => {}) {} (Nat.le_refl 0) (fun _ => Nat.le_refl 0)
    (Nat.le_refl 0)).2

/-- The objectives that read the depths. -/
inductive DepthObjective where
  /-- The two-qubit gates (`Res.twoQ`: a Toffoli counted six times), then the depth. -/
  | nisq
  /-- Qubits times the `T` depth. -/
  | qubitsTDepth
  deriving DecidableEq

/-- The value of a depth objective at the components and the depths. -/
def DepthObjective.eval : DepthObjective → Res → DepthRes → ℕ
  | .nisq, r, d => 1000000 * r.twoQ + d.depth
  | .qubitsTDepth, r, d => r.width * d.tdepth

/-- The depth objective named by a command-line argument. -/
def DepthObjective.ofString? : String → Option DepthObjective
  | "nisq" => some .nisq
  | "qubits-tdepth" => some .qubitsTDepth
  | _ => none

/-- Every depth objective is monotone in the components and the depths. -/
theorem DepthObjective.eval_mono (J : DepthObjective) :
    Monotone fun x : Res × DepthRes => J.eval x.1 x.2 := by
  intro a b h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩ := h
  cases J <;> simp only [DepthObjective.eval, Res.twoQ]
  · omega
  · exact Nat.mul_le_mul h7 h8

/-! ### Probes -/

/-- Two `T` statements in a chain on one qubit: `T` depth 2. -/
example : (.op (.inl .alloc) [] [0] <| .op (.inl (.gate 1 (.t 0))) [0] [1] <|
    .op (.inl (.gate 1 (.t 0))) [1] [2] <| .done : VProg).tdepth = 2 := by decide

/-- Two `T` statements on different qubits: `T` depth 1 and depth 1. -/
example : (.op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
    .op (.inl (.gate 1 (.t 0))) [0] [2] <| .op (.inl (.gate 1 (.t 0))) [1] [3] <|
    .done : VProg).tdepth = 1 ∧
    (.op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
    .op (.inl (.gate 1 (.t 0))) [0] [2] <| .op (.inl (.gate 1 (.t 0))) [1] [3] <|
    .done : VProg).depth = 1 := by decide

/-- A CX joining the two qubits after their `T` statements: `T` depth 1, depth 2. -/
example : (.op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
    .op (.inl (.gate 1 (.t 0))) [0] [2] <| .op (.inl (.gate 1 (.t 0))) [1] [3] <|
    .op (.inl (.gate 2 (.cx 0 1))) [2, 3] [4, 5] <| .done : VProg).tdepth = 1 ∧
    (.op (.inl .alloc) [] [0] <| .op (.inl .alloc) [] [1] <|
    .op (.inl (.gate 1 (.t 0))) [0] [2] <| .op (.inl (.gate 1 (.t 0))) [1] [3] <|
    .op (.inl (.gate 2 (.cx 0 1))) [2, 3] [4, 5] <| .done : VProg).depth = 2 := by decide

/-- A conditional on a measured bit with an `X` in one arm: `H`, the measurement and the arm
    give depth 3. -/
example : (.op (.inl .alloc) [] [0] <| .op (.inl (.gate 1 (.h 0))) [0] [1] <|
    .op (.inl .measure) [1] [2, 3] <|
    .ifBit 3 (.op (.inl (.gate 1 (.x 0))) [2] [4] <| .done) .done [⟨.qubit, 5, 4, 2⟩] <|
    .done : VProg).depth = 3 := by decide

end CatCrypt.Quantum.Dialect
