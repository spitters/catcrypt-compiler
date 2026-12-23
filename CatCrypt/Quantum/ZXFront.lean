/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.ZXEquivCheck
public import CatCrypt.Quantum.ZXPivotResidue
public import CatCrypt.Quantum.ZXCompact
public import CatCrypt.Quantum.ZXSearch
public import CatCrypt.Quantum.ZXIdFuseRes
public meta import CatCrypt.Quantum.ZXIdFuseRes
public meta import CatCrypt.Quantum.ZXEquivCheck
public meta import CatCrypt.Quantum.ZXPivotResidue
public meta import CatCrypt.Quantum.ZXCompact
public meta import CatCrypt.Quantum.ZXSearch
public import CatCrypt.Quantum.QCircuit
public meta import CatCrypt.Quantum.QCircuit

/-!
# A computable front from circuits to residue graphs

`zxEquivCheckReduced` takes the residue representation of each circuit's graph
as an argument. Nothing produced one, so the check could not be run on a
circuit. `circuitToResGraph` is that producer, for the Clifford+T fragment.

The fold cannot go through `Builder`: its phases are reals, so `buildCircuit`
lives in a `noncomputable section` and no value of it evaluates. `SBuilder`
carries the same four pieces of data with residues of `π/4` in place of the
reals, folds the same way, and `Agrees` says the two folds stay in step — same vertex count,
same frontier, same adjacency, and each residue denoting the real beside it.

The fragment is syntactic. `Rz` is rejected outright: whether a real angle is a
multiple of `π/4` is not decidable, so a front that inspected the angle could not
be computable, and the residue has to come from the gate instead. Every other
gate names its residue, `T` and `Tdg` included.

## Main definitions

* `SBuilder`, `sBuildCircuit` — the residue fold.
* `circuitToResGraph` — the front, `none` off the Clifford+T fragment.
* `zxEquivCheckCircuit` — the equivalence check, run on two circuits.

## Main results

* `toZXGraph_circuitToResGraph` — the front's graph is the circuit's graph.
* `unitaryDenote_eq_of_zxEquivCheckCircuit` — circuits the check accepts have the
  same unitary channel.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Quantum.ZXGraph.Builder

open CatCrypt.Quantum.ZXCalculus CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.QCircuit CatCrypt.Quantum.GateUnitarity

variable {n : ℕ}

/-! ## The residue fold -/

/-- A builder carrying residues instead of real phases, and no invariants: those
    are read off the `Builder` it agrees with. -/
structure SBuilder (n : ℕ) where
  /-- Interior vertices allocated so far. -/
  numI : ℕ
  /-- The interior vertex carrying each wire. -/
  frontier : Fin n → ℕ
  /-- The residue of each interior vertex's phase. -/
  rphase : ℕ → Fin 8
  /-- Adjacency at natural-number indices. -/
  adj : ℕ → ℕ → Bool

/-- The residue fold's seed. -/
def sSeed (n : ℕ) : SBuilder n where
  numI := n
  frontier := fun q => 2 * n + q.val
  rphase := fun _ => 0
  adj := seedAdj n

/-- The adjacency an append produces, read off `SBuilder`'s data. -/
def sAppendAdj (S : SBuilder n) (q : Fin n) (a b : ℕ) : Bool :=
  if pairEq a b (outVtx q) (S.frontier q) then false
  else if pairEq a b (S.frontier q) (2 * n + S.numI) ||
      pairEq a b (2 * n + S.numI) (outVtx q) then true
  else S.adj a b

/-- The residue an angle `a + b·π` names, when `a = 0` and `b` is a whole
    number of quarter turns. -/
def quarterResidue (p : PiLin) : Option (Fin 8) :=
  if p.a = 0 ∧ (4 * p.b).den = 1 then
    some ⟨(((4 * p.b).num) % 8).toNat, by
      have h0 : (0 : ℤ) ≤ (4 * p.b).num % 8 := Int.emod_nonneg _ (by norm_num)
      have h8 : (4 * p.b).num % 8 < 8 := Int.emod_lt_of_pos _ (by norm_num)
      omega⟩
  else none

/-- **The residue denotes the rotation**, up to a whole number of turns, which
    is what `graphDenote` reads. -/
theorem expPhase_quarterResidue {p : PiLin} {r : Fin 8} (h : quarterResidue p = some r) :
    Complex.exp (Complex.I * ((phaseOfResidue r : ℝ) : ℂ))
      = Complex.exp (Complex.I * ((PiLin.toReal p : ℝ) : ℂ)) := by
  rw [quarterResidue] at h
  split at h
  · next hc =>
    obtain ⟨ha, hden⟩ := hc
    have hr : r.val = (((4 * p.b).num) % 8).toNat := by
      rw [← Option.some_inj.mp h]
    set m : ℤ := (4 * p.b).num with hm
    have h0 : (0 : ℤ) ≤ m % 8 := Int.emod_nonneg _ (by norm_num)
    have hrz : ((r.val : ℤ)) = m % 8 := by rw [hr]; omega
    have hq : (4 : ℚ) * p.b = (m : ℚ) := by
      rw [hm]
      exact ((Rat.den_eq_one_iff _).1 hden).symm
    have hreal : (p.b : ℝ) = (m : ℝ) / 4 := by
      have hc := congrArg (fun x : ℚ => (x : ℝ)) hq
      push_cast at hc
      linarith
    rw [expPhase_phaseOfResidue r, hrz, zeta8_zpow_emod,
      show PiLin.toReal p = (p.b : ℝ) * Real.pi by simp [PiLin.toReal, ha]]
    rw [hreal, zeta8]
    rw [show (Complex.I * ((((m : ℝ) / 4) * Real.pi : ℝ) : ℂ))
        = (m : ℂ) * (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) from by push_cast; ring,
      Complex.exp_intCast_mul]
  · exact absurd h (by simp)

/-- Append a fresh vertex of residue `k` to wire `q`. -/
def sAppend (S : SBuilder n) (q : Fin n) (k : Fin 8) : SBuilder n where
  numI := S.numI + 1
  frontier := Function.update S.frontier q (2 * n + S.numI)
  rphase := fun a => if a = 2 * n + S.numI then k else S.rphase a
  adj := sAppendAdj S q

/-- Append a fresh vertex to each of `c` and `t` and join the two. -/
def sAppendCross (S : SBuilder n) (c t : Fin n) : SBuilder n :=
  let S' := sAppend (sAppend S c 0) t 0
  { S' with adj := fun a b => pairEq a b (2 * n + S.numI) (2 * n + S.numI + 1) || S'.adj a b }

/-- A gate's block in residues, `none` off the Clifford+T fragment, which is every gate but `Rz` at a phase that is not a multiple of `π/4`. -/
def sGateBlock : Gate n → SBuilder n → Option (SBuilder n)
  | .H q, S => some (sAppend S q 0)
  | .Z q, S => some (sAppend (sAppend S q 4) q 0)
  | .S q, S => some (sAppend (sAppend S q 2) q 0)
  | .T q, S => some (sAppend (sAppend S q 1) q 0)
  | .Tdg q, S => some (sAppend (sAppend S q 7) q 0)
  | .Rz _ _, _ => none
  | .RzQ q a, S =>
      match quarterResidue a with
      | some r => some (sAppend (sAppend S q r) q 0)
      | none => none
  | .X q, S => some (sAppend (sAppend S q 0) q 4)
  | .Y q, S => some (sAppend (sAppend S q 4) q 4)
  | .CZ c t, S =>
      if c = t then some S else some (sAppend (sAppend (sAppendCross S c t) c 0) t 0)
  | .CNOT c t, S =>
      if c = t then some S else some (sAppend (sAppendCross (sAppend S t 0) c t) c 0)

/-- Fold a circuit into the residue builder, head gate first. -/
def sBuildCircuit : Circuit n → SBuilder n → Option (SBuilder n)
  | .empty, S => some S
  | .gate g c, S => (sGateBlock g S).bind (sBuildCircuit c)
  | .seq c₁ c₂, S => (sBuildCircuit c₁ S).bind (sBuildCircuit c₂)

/-! ## The two folds stay in step -/

/-- The residue fold agrees with the real one: same vertex count, same frontier,
    same adjacency, and each residue denoting the real beside it. -/
structure Agrees (S : SBuilder n) (B : Builder n) : Prop where
  /-- Same vertex count. -/
  numI : S.numI = B.numI
  /-- Same frontier. -/
  frontier : ∀ q, S.frontier q = B.frontier q
  /-- Same adjacency. -/
  adj : ∀ a b, S.adj a b = B.adj a b
  /-- Each residue denotes the real beside it, up to a whole number of turns.
      `graphDenote` reads a phase only through `exp (i · φ)`, so agreement
      modulo `2π` is what the two folds have to keep. -/
  rphase : ∀ a, Complex.exp (Complex.I * (phaseOfResidue (S.rphase a) : ℂ))
    = Complex.exp (Complex.I * ((B.phase a : ℝ) : ℂ))

theorem agrees_sSeed (n : ℕ) : Agrees (sSeed n) (seed n) where
  numI := rfl
  frontier := fun _ => rfl
  adj := fun _ _ => rfl
  rphase := fun _ => rfl

theorem agrees_sAppend {S : SBuilder n} {B : Builder n} (h : Agrees S B) (q : Fin n)
    (k : Fin 8) : Agrees (sAppend S q k) (B.append q (phaseOfResidue k)) where
  numI := by show S.numI + 1 = B.numI + 1; rw [h.numI]
  frontier := by
    intro r
    show Function.update S.frontier q (2 * n + S.numI) r
      = Function.update B.frontier q (2 * n + B.numI) r
    by_cases hr : r = q
    · rw [hr, Function.update_self, Function.update_self, h.numI]
    · rw [Function.update_of_ne hr, Function.update_of_ne hr, h.frontier]
  adj := by
    intro a b
    show sAppendAdj S q a b = appendAdj B q a b
    rw [sAppendAdj, appendAdj, h.frontier q, h.numI, h.adj a b]
  rphase := by
    intro a
    show Complex.exp (Complex.I *
        ((phaseOfResidue (if a = 2 * n + S.numI then k else S.rphase a) : ℝ) : ℂ))
      = Complex.exp (Complex.I *
        (((if a = 2 * n + B.numI then phaseOfResidue k else B.phase a : ℝ)) : ℂ))
    rw [h.numI]
    split_ifs with ha
    · rfl
    · exact h.rphase a


/-- `agrees_sAppend` against any real the residue denotes, rather than against
    `phaseOfResidue` on the nose. -/
theorem agrees_sAppend_of_exp {S : SBuilder n} {B : Builder n} (h : Agrees S B) (q : Fin n)
    (k : Fin 8) (φ : ℝ)
    (hφ : Complex.exp (Complex.I * ((phaseOfResidue k : ℝ) : ℂ))
      = Complex.exp (Complex.I * (φ : ℂ))) :
    Agrees (sAppend S q k) (B.append q φ) where
  numI := (agrees_sAppend h q k).numI
  frontier := (agrees_sAppend h q k).frontier
  adj := (agrees_sAppend h q k).adj
  rphase := by
    intro a
    show Complex.exp (Complex.I *
        ((phaseOfResidue (if a = 2 * n + S.numI then k else S.rphase a) : ℝ) : ℂ))
      = Complex.exp (Complex.I * (((if a = 2 * n + B.numI then φ else B.phase a : ℝ)) : ℂ))
    rw [h.numI]
    split_ifs with ha
    · exact hφ
    · exact h.rphase a

theorem agrees_sAppendCross {S : SBuilder n} {B : Builder n} (h : Agrees S B) (c t : Fin n)
    (hct : c ≠ t) : Agrees (sAppendCross S c t) (B.appendCross c t hct) := by
  have h0 : phaseOfResidue (0 : Fin 8) = 0 := rfl
  have h2 := agrees_sAppend (agrees_sAppend h c 0) t 0
  rw [h0] at h2
  refine ⟨h2.numI, h2.frontier, ?_, h2.rphase⟩
  intro a b
  show (pairEq a b (2 * n + S.numI) (2 * n + S.numI + 1) ||
      (sAppend (sAppend S c 0) t 0).adj a b) = _
  show _ = (pairEq a b (2 * n + B.numI) (2 * n + B.numI + 1) ||
      ((B.append c 0).append t 0).adj a b)
  rw [h.numI, h2.adj a b]

theorem agrees_sGateBlock {S : SBuilder n} {B : Builder n} (h : Agrees S B) (g : Gate n)
    {S' : SBuilder n} (hg : sGateBlock g S = some S') : Agrees S' (gateBlock g B) := by
  have e0 : phaseOfResidue (0 : Fin 8) = 0 := rfl
  have e1 : phaseOfResidue (2 : Fin 8) = Real.pi / 2 := rfl
  have e2 : phaseOfResidue (4 : Fin 8) = Real.pi := rfl
  have e3 : phaseOfResidue (1 : Fin 8) = Real.pi / 4 := rfl
  have e7 : phaseOfResidue (7 : Fin 8) = -(Real.pi / 4) := rfl
  cases g with
  | H q =>
    rw [sGateBlock, Option.some_inj] at hg
    subst hg
    simpa [gateBlock, e0] using agrees_sAppend h q 0
  | Z q =>
    rw [sGateBlock, Option.some_inj] at hg
    subst hg
    simpa [gateBlock, e0, e2] using agrees_sAppend (agrees_sAppend h q 4) q 0
  | S q =>
    rw [sGateBlock, Option.some_inj] at hg
    subst hg
    simpa [gateBlock, e0, e1] using agrees_sAppend (agrees_sAppend h q 2) q 0
  | X q =>
    rw [sGateBlock, Option.some_inj] at hg
    subst hg
    simpa [gateBlock, e0, e2] using agrees_sAppend (agrees_sAppend h q 0) q 4
  | Y q =>
    rw [sGateBlock, Option.some_inj] at hg
    subst hg
    simpa [gateBlock, e2] using agrees_sAppend (agrees_sAppend h q 4) q 4
  | T q =>
    rw [sGateBlock, Option.some_inj] at hg
    subst hg
    simpa [gateBlock, e0, e3] using agrees_sAppend (agrees_sAppend h q 1) q 0
  | Tdg q =>
    rw [sGateBlock, Option.some_inj] at hg
    subst hg
    simpa [gateBlock, e0, e7] using agrees_sAppend (agrees_sAppend h q 7) q 0
  | Rz q θ => exact absurd hg (by rw [sGateBlock]; simp)
  | RzQ q a =>
    rw [sGateBlock] at hg
    cases hr : quarterResidue a with
    | none => rw [hr] at hg; exact absurd hg (by simp)
    | some r =>
      rw [hr, Option.some_inj] at hg
      subst hg
      simpa [gateBlock, e0] using
        agrees_sAppend (agrees_sAppend_of_exp h q r (PiLin.toReal a)
          (expPhase_quarterResidue hr)) q 0
  | CZ c t =>
    rw [sGateBlock] at hg
    by_cases hct : c = t
    · rw [ite_eq_left hct, Option.some_inj] at hg
      subst hg
      show Agrees _ (if h : c = t then B else _)
      rw [dite_eq_left hct]
      exact h
    · rw [ite_eq_right hct, Option.some_inj] at hg
      subst hg
      show Agrees _ (if h : c = t then B else _)
      rw [dite_eq_right hct]
      simpa [e0] using agrees_sAppend (agrees_sAppend (agrees_sAppendCross h c t hct) c 0) t 0
  | CNOT c t =>
    rw [sGateBlock] at hg
    by_cases hct : c = t
    · rw [ite_eq_left hct, Option.some_inj] at hg
      subst hg
      show Agrees _ (if h : c = t then B else _)
      rw [dite_eq_left hct]
      exact h
    · rw [ite_eq_right hct, Option.some_inj] at hg
      subst hg
      show Agrees _ (if h : c = t then B else _)
      rw [dite_eq_right hct]
      simpa [e0] using
        agrees_sAppend (agrees_sAppendCross (agrees_sAppend h t 0) c t hct) c 0

theorem agrees_sBuildCircuit (c : Circuit n) : ∀ {S : SBuilder n} {B : Builder n},
    Agrees S B → ∀ {S' : SBuilder n}, sBuildCircuit c S = some S' →
      Agrees S' (buildCircuit c B) := by
  induction c with
  | empty =>
    intro S B h S' hc
    rw [sBuildCircuit, Option.some_inj] at hc
    subst hc
    exact h
  | gate g k ih =>
    intro S B h S' hc
    rw [sBuildCircuit] at hc
    cases hgb : sGateBlock g S with
    | none => rw [hgb] at hc; exact absurd hc (by simp)
    | some S1 =>
      rw [hgb] at hc
      exact ih (agrees_sGateBlock h g hgb) hc
  | seq k₁ k₂ ih₁ ih₂ =>
    intro S B h S' hc
    rw [sBuildCircuit] at hc
    cases hb : sBuildCircuit k₁ S with
    | none => rw [hb] at hc; exact absurd hc (by simp)
    | some S1 =>
      rw [hb] at hc
      exact ih₂ (ih₁ h hb) hc

/-! ## The front -/

theorem Agrees.symm_adj {S : SBuilder n} {B : Builder n} (h : Agrees S B) :
    ∀ a b, S.adj a b = S.adj b a := fun a b => by rw [h.adj, h.adj, B.adj_symm]

theorem Agrees.irrefl_adj {S : SBuilder n} {B : Builder n} (h : Agrees S B) :
    ∀ a, S.adj a a = false := fun a => by rw [h.adj, B.adj_irrefl]

/-- The residue graph a residue builder describes. -/
def SBuilder.toResGraph (S : SBuilder n) (hs : ∀ a b, S.adj a b = S.adj b a)
    (hi : ∀ a, S.adj a a = false) : ResGraph n n where
  numInterior := S.numI
  phase := fun i => S.rphase (2 * n + i.val)
  adj := fun i j => S.adj i.val j.val
  adj_symm := fun i j => hs i.val j.val
  adj_irrefl := fun i => hi i.val
/-- **The two folds denote the same graph.** They agree on the vertex count and
    the adjacency exactly, and on the phases modulo `2π`, which is all
    `graphDenote` reads. -/
theorem graphDenote_toResGraph {S : SBuilder n} {B : Builder n} (h : Agrees S B)
    (hs : ∀ a b, S.adj a b = S.adj b a) (hi : ∀ a, S.adj a a = false) :
    graphDenote (S.toResGraph hs hi).toZXGraph = graphDenote (toGraph B) := by
  revert h hs hi
  obtain ⟨sn, sf, sp, sa⟩ := S
  obtain ⟨bn, bf, bp, ba, -, -, -, -, -, -⟩ := B
  rintro ⟨hn, hf, ha, hp⟩ hs hi
  simp only at hn hp ha
  subst hn
  refine graphDenote_congr_exp _ _ rfl (fun i j => ha i.val j.val) (fun v hv => ?_)
  exact hp (2 * n + (interiorIndex _ v hv).val)

/-- **The residue graph of a circuit**, when the circuit is Clifford. -/
def circuitToResGraph (c : Circuit n) : Option (ResGraph n n) :=
  match hS : sBuildCircuit c (sSeed n) with
  | none => none
  | some S =>
      some (S.toResGraph (agrees_sBuildCircuit c (agrees_sSeed n) hS).symm_adj
        (agrees_sBuildCircuit c (agrees_sSeed n) hS).irrefl_adj)

/-- **The front's graph is the circuit's graph.** -/
theorem graphDenote_circuitToResGraph (c : Circuit n) (s : ResGraph n n)
    (h : circuitToResGraph c = some s) :
    graphDenote s.toZXGraph = graphDenote (circuitToGraph c) := by
  rw [circuitToResGraph] at h
  split at h
  · exact absurd h (by simp)
  · rw [Option.some_inj] at h
    subst h
    exact graphDenote_toResGraph (agrees_sBuildCircuit c (agrees_sSeed n) ‹_›) _ _

/-! ## The check, run on two circuits -/

/-- Compare two Clifford circuits through their reduced residue graphs. -/
def zxEquivCheckCircuit (fuel : ℕ) (c₁ c₂ : Circuit n) : Bool :=
  match circuitToResGraph c₁, circuitToResGraph c₂ with
  | some s₁, some s₂ => zxEquivCheckReduced fuel s₁ s₂
  | _, _ => false

/-- **Circuits the check accepts have the same unitary channel.** -/
theorem unitaryDenote_eq_of_zxEquivCheckCircuit (fuel : ℕ) (c₁ c₂ : Circuit n)
    (h : zxEquivCheckCircuit fuel c₁ c₂ = true) : unitaryDenote c₁ = unitaryDenote c₂ := by
  rw [zxEquivCheckCircuit] at h
  split at h
  · next s₁ s₂ h₁ h₂ =>
    exact unitaryDenote_eq_of_zxEquivCheckReduced fuel c₁ c₂ s₁ s₂
      (graphDenote_circuitToResGraph c₁ s₁ h₁) (graphDenote_circuitToResGraph c₂ s₂ h₂) h
  · exact absurd h (by simp)

/-! ## The check that extends the boundary first

Neither rewrite has a site next to the boundary, so `reduce` alone identifies
almost nothing. `reduceFull` subdivides the boundary edges first, which is what
gives the rules somewhere to fire. -/

/-- Extend the boundary and run both rules on each graph, then compare. -/
def zxEquivCheckFull (fuel : ℕ) (g h : ResGraph n n) : Bool :=
  zxEquivCheck (reduceFull fuel g) (reduceFull fuel h)

/-- **Graphs whose fully reduced forms agree denote the same channel.** The
    scalars the two reductions introduce cancel. -/
theorem unitaryDenote_eq_of_zxEquivCheckFull (fuel : ℕ) (c₁ c₂ : Circuit n)
    (g₁ g₂ : ResGraph n n)
    (h₁ : graphDenote g₁.toZXGraph = graphDenote (circuitToGraph c₁))
    (h₂ : graphDenote g₂.toZXGraph = graphDenote (circuitToGraph c₂))
    (hb : zxEquivCheckFull fuel g₁ g₂ = true) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  obtain ⟨d₁, hd₁, he₁⟩ := graphEquiv_reduceFull fuel g₁
  obtain ⟨d₂, hd₂, he₂⟩ := graphEquiv_reduceFull fuel g₂
  have hcmp : graphDenote (reduceFull fuel g₁).toZXGraph
      = graphDenote (reduceFull fuel g₂).toZXGraph := beq_sound _ _ hb
  rw [he₁, he₂] at hcmp
  refine unitaryDenote_eq_of_graphEquiv c₁ c₂ (d₁⁻¹ * d₂) ?_
  rw [← h₁, ← h₂]
  refine smul_right_injective _ hd₁ ?_
  show d₁ • graphDenote g₁.toZXGraph = d₁ • ((d₁⁻¹ * d₂) • graphDenote g₂.toZXGraph)
  rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hd₁, one_mul]
  exact hcmp

/-! ## The check that sees past size and labelling

`ResGraph.beq` compares the vertex count and then the adjacency index by index.
The rewrites isolate rather than delete, and they number their output by the
order they fired in, so two circuits that reduce to the same diagram still fail
that comparison on both counts. Padding and relabelling are the two moves that
close it, and each is a `GraphEquiv`, so a witness for them is a proof.

The witness is supplied rather than searched for. Finding it is a permutation
search, which belongs outside the kernel; checking it is a `beq`. -/

/-- **Circuits whose reduced graphs agree after padding and relabelling have the
    same unitary channel.** `k₁`, `k₂` say how many isolated vertices each side
    needs and `σ` is the relabelling; every scalar the reductions, the padding
    and the relabelling introduce cancels. -/
theorem unitaryDenote_eq_of_reducedWitness (fuel : ℕ) (c₁ c₂ : Circuit n)
    (g₁ g₂ : ResGraph n n)
    (h₁ : graphDenote g₁.toZXGraph = graphDenote (circuitToGraph c₁))
    (h₂ : graphDenote g₂.toZXGraph = graphDenote (circuitToGraph c₂))
    (k₁ k₂ : ℕ)
    (σ : Equiv.Perm (Fin (sPad (reduceFull fuel g₁) k₁).numInterior))
    (hb : ResGraph.beq (sPermute (sPad (reduceFull fuel g₁) k₁) σ)
        (sPad (reduceFull fuel g₂) k₂) = true) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  have hmid : graphDenote (sPermute (sPad (reduceFull fuel g₁) k₁) σ).toZXGraph
      = graphDenote (sPad (reduceFull fuel g₂) k₂).toZXGraph := beq_sound _ _ hb
  have hleft : ZXGraph.GraphEquiv (graphDenote g₁.toZXGraph)
      (graphDenote (sPermute (sPad (reduceFull fuel g₁) k₁) σ).toZXGraph) :=
    ((graphEquiv_sPermute _ σ).trans
      ((graphEquiv_sPad _ k₁).trans (graphEquiv_reduceFull fuel g₁))).symm
  have hright : ZXGraph.GraphEquiv (graphDenote (sPad (reduceFull fuel g₂) k₂).toZXGraph)
      (graphDenote g₂.toZXGraph) :=
    (graphEquiv_sPad _ k₂).trans (graphEquiv_reduceFull fuel g₂)
  obtain ⟨d, hd, he⟩ := (hleft.trans (hmid ▸ hright))
  refine unitaryDenote_eq_of_graphEquiv c₁ c₂ d ?_
  rw [← h₁, ← h₂]
  exact he

/-! ## The check with the witness found rather than supplied

Reduce both, pad each to the other's size, and search for a relabelling. -/

/-- Pad `a` up to the larger of the two vertex counts. Both arguments are already
    reduced, so nothing is recomputed here. -/
def padUp (a b : ResGraph n n) : ResGraph n n :=
  sPad a (max a.numInterior b.numInterior - a.numInterior)

/-- The comparison on two already-reduced graphs. Keeping the reduction out of it
    is what stops it being run once per occurrence: the reduction is by far the
    expensive half, and a search that mentions it four times pays four times. -/
def resEquivSearchR (r₁ r₂ : ResGraph n n) : Bool :=
  (searchWitness (padUp r₁ r₂) (padUp r₂ r₁)).isSome

theorem graphEquiv_of_resEquivSearchR (r₁ r₂ : ResGraph n n)
    (h : resEquivSearchR r₁ r₂ = true) :
    ZXGraph.GraphEquiv (graphDenote r₁.toZXGraph) (graphDenote r₂.toZXGraph) := by
  rw [resEquivSearchR] at h
  cases hw : searchWitness (padUp r₁ r₂) (padUp r₂ r₁) with
  | none => rw [hw] at h; exact absurd h (by simp)
  | some f =>
    have hmid : graphDenote (sPermute (padUp r₁ r₂)
        (Equiv.ofBijective f
          (Finite.injective_iff_bijective.1 (injective_of_searchWitness hw)))).toZXGraph
        = graphDenote (padUp r₂ r₁).toZXGraph :=
      beq_sound _ _ (beq_of_searchWitness hw)
    have h1 : ZXGraph.GraphEquiv (graphDenote (padUp r₁ r₂).toZXGraph)
        (graphDenote r₁.toZXGraph) := graphEquiv_sPad _ _
    have h2 : ZXGraph.GraphEquiv (graphDenote (padUp r₂ r₁).toZXGraph)
        (graphDenote r₂.toZXGraph) := graphEquiv_sPad _ _
    have h3 := graphEquiv_sPermute (padUp r₁ r₂)
      (Equiv.ofBijective f
        (Finite.injective_iff_bijective.1 (injective_of_searchWitness hw)))
    have h4 : ZXGraph.GraphEquiv (graphDenote (sPermute (padUp r₁ r₂)
        (Equiv.ofBijective f
          (Finite.injective_iff_bijective.1 (injective_of_searchWitness hw)))).toZXGraph)
        (graphDenote r₂.toZXGraph) := by rw [hmid]; exact h2
    exact (h1.symm.trans h3.symm).trans h4

/-- Compare two residue graphs: reduce both, pad each to the other's size, and
    search for a relabelling. -/
def resEquivSearch (fuel : ℕ) (s₁ s₂ : ResGraph n n) : Bool :=
  resEquivSearchR (reduceFull fuel s₁) (reduceFull fuel s₂)

/-- **Graphs the search identifies denote the same thing up to a nonzero
    scalar.** -/
theorem graphEquiv_of_resEquivSearch (fuel : ℕ) (s₁ s₂ : ResGraph n n)
    (h : resEquivSearch fuel s₁ s₂ = true) :
    ZXGraph.GraphEquiv (graphDenote s₁.toZXGraph) (graphDenote s₂.toZXGraph) :=
  ((graphEquiv_reduceFull fuel s₁).symm.trans
    (graphEquiv_of_resEquivSearchR _ _ h)).trans (graphEquiv_reduceFull fuel s₂)

def zxEquivSearch (fuel : ℕ) (c₁ c₂ : Circuit n) : Bool :=
  match circuitToResGraph c₁, circuitToResGraph c₂ with
  | some s₁, some s₂ => resEquivSearch fuel s₁ s₂
  | _, _ => false

/-- **Circuits the search accepts have the same unitary channel.** The relabelling
    the search returns is injective, hence a permutation, and the comparison it
    passed is what the witness theorem asks for. -/
theorem unitaryDenote_eq_of_zxEquivSearch (fuel : ℕ) (c₁ c₂ : Circuit n)
    (h : zxEquivSearch fuel c₁ c₂ = true) : unitaryDenote c₁ = unitaryDenote c₂ := by
  rw [zxEquivSearch] at h
  split at h
  · next s₁ s₂ hs₁ hs₂ =>
    obtain ⟨d, hd, he⟩ := graphEquiv_of_resEquivSearch fuel s₁ s₂ h
    refine unitaryDenote_eq_of_graphEquiv c₁ c₂ d ?_
    rw [← graphDenote_circuitToResGraph c₁ s₁ hs₁,
      ← graphDenote_circuitToResGraph c₂ s₂ hs₂]
    exact he
  · exact absurd h (by simp)

/-- Compare two Clifford circuits through their fully reduced graphs. -/
def zxEquivCheckCircuitFull (fuel : ℕ) (c₁ c₂ : Circuit n) : Bool :=
  match circuitToResGraph c₁, circuitToResGraph c₂ with
  | some s₁, some s₂ => zxEquivCheckFull fuel s₁ s₂
  | _, _ => false

/-- **Circuits the full check accepts have the same unitary channel.** -/
theorem unitaryDenote_eq_of_zxEquivCheckCircuitFull (fuel : ℕ) (c₁ c₂ : Circuit n)
    (h : zxEquivCheckCircuitFull fuel c₁ c₂ = true) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  rw [zxEquivCheckCircuitFull] at h
  split at h
  · next s₁ s₂ h₁ h₂ =>
    exact unitaryDenote_eq_of_zxEquivCheckFull fuel c₁ c₂ s₁ s₂
      (graphDenote_circuitToResGraph c₁ s₁ h₁) (graphDenote_circuitToResGraph c₂ s₂ h₂) h
  · exact absurd h (by simp)

/-! ## Extraction

A circuit recovered from a graph. This is not Duncan–Kissinger–Perdrix–van de
Wetering's procedure, which reads a focused gflow off the graph and consumes it;
it enumerates circuits and keeps one the check identifies with the graph. What it
shares with theirs is the statement — a circuit whose own graph denotes what the
given graph denotes — and that statement is what the compiler needs of it.

The enumeration is over a fixed alphabet and bounded length, so extraction is
complete only for what that bound reaches. Its soundness does not depend on the
bound. -/

/-- The single- and two-qubit Clifford gates the enumeration draws on. -/
def gateAlphabet (n : ℕ) : List (Gate n) :=
  (List.finRange n).flatMap (fun q => [Gate.H q, Gate.S q, Gate.Z q, Gate.X q]) ++
    ((List.finRange n) ×ˢ (List.finRange n)).filterMap
      (fun p => if p.1 = p.2 then none else some (Gate.CNOT p.1 p.2))

/-- Every circuit over the alphabet with at most `k` gates. -/
def frontCircuits (n : ℕ) : ℕ → List (Circuit n)
  | 0 => [Circuit.empty]
  | k + 1 =>
      Circuit.empty ::
        (gateAlphabet n).flatMap (fun g => (frontCircuits n k).map (Circuit.gate g))

/-- **Extract a circuit from a residue graph.** -/
def extract (fuel bound : ℕ) (g : ResGraph n n) : Option (Circuit n) :=
  (frontCircuits n bound).find? (fun c =>
    match circuitToResGraph c with
    | some s => resEquivSearch fuel s g
    | none => false)

/-- **What extraction returns denotes what the graph denotes.** -/
theorem extract_sound (fuel bound : ℕ) (g : ResGraph n n) (c : Circuit n)
    (h : extract fuel bound g = some c) :
    ZXGraph.GraphEquiv (graphDenote (circuitToGraph c)) (graphDenote g.toZXGraph) := by
  rw [extract] at h
  have hc := List.find?_some h
  split at hc
  · next s hs =>
    have hg := graphDenote_circuitToResGraph c s hs
    rw [← hg]
    exact graphEquiv_of_resEquivSearch fuel s g hc
  · exact absurd hc (by simp)

/-! ## The optimizer

Every candidate the optimizer returns has been through the check, so its
soundness is the check's and does not depend on how the candidates were
generated. Generating them is therefore free to be a heuristic. -/

/-- The circuits obtained by deleting one gate. -/
def dropOne : Circuit n → List (Circuit n)
  | .empty => []
  | .gate g k => k :: (dropOne k).map (Circuit.gate g)
  | .seq a b => (dropOne a).map (fun a' => .seq a' b) ++ (dropOne b).map (fun b' => .seq a b')

/-- **A verified simplification step.** Return a shorter circuit with the same
    channel when the check finds one, and the circuit itself otherwise. -/
def zxOptimizeStep (fuel : ℕ) (c : Circuit n) : Circuit n :=
  match (dropOne c ++ (dropOne c).flatMap dropOne).find?
      (fun c' => zxEquivSearch fuel c c') with
  | some c' => c'
  | none => c

/-- **The step preserves the channel.** -/
theorem unitaryDenote_zxOptimizeStep (fuel : ℕ) (c : Circuit n) :
    unitaryDenote (zxOptimizeStep fuel c) = unitaryDenote c := by
  rw [zxOptimizeStep]
  cases hf : (dropOne c ++ (dropOne c).flatMap dropOne).find?
      (fun c' => zxEquivSearch fuel c c') with
  | none => rfl
  | some c' =>
    exact (unitaryDenote_eq_of_zxEquivSearch fuel c c' (by
      simpa using List.find?_some hf)).symm

/-- **The optimizer.** Repeat the step; each round is checked, so the result has
    the original's channel however many rounds it takes. -/
def zxOptimize (fuel : ℕ) : ℕ → Circuit n → Circuit n
  | 0, c => c
  | k + 1, c => zxOptimize fuel k (zxOptimizeStep fuel c)

/-- **The optimizer preserves the channel.** -/
theorem unitaryDenote_zxOptimize (fuel : ℕ) (rounds : ℕ) (c : Circuit n) :
    unitaryDenote (zxOptimize fuel rounds c) = unitaryDenote c := by
  induction rounds generalizing c with
  | zero => rfl
  | succ k ih => exact (ih (zxOptimizeStep fuel c)).trans (unitaryDenote_zxOptimizeStep fuel c)

/-! ## The pass

Translate, simplify, extract. Unlike `zxOptimize`, which searches around the
circuit, this goes through the graph and comes back, which is the shape a ZX
compiler is supposed to have. -/

/-- **The ZX pass.** Translate the circuit, reduce its graph, and extract a
    circuit from what is left; keep the original if any step declines. -/
def zxCompile (fuel bound : ℕ) (c : Circuit n) : Circuit n :=
  match circuitToResGraph c with
  | some s => (extract fuel bound (reduceFusedBatch fuel s)).getD c
  | none => c

/-- **The pass preserves the channel.** -/
theorem unitaryDenote_zxCompile (fuel bound : ℕ) (c : Circuit n) :
    unitaryDenote (zxCompile fuel bound c) = unitaryDenote c := by
  rw [zxCompile]
  split
  · next s hs =>
    cases he : extract fuel bound (reduceFusedBatch fuel s) with
    | none => rfl
    | some c' =>
      have h1 : ZXGraph.GraphEquiv (graphDenote (circuitToGraph c'))
          (graphDenote (reduceFusedBatch fuel s).toZXGraph) := extract_sound fuel bound _ c' he
      have h2 : ZXGraph.GraphEquiv (graphDenote (reduceFusedBatch fuel s).toZXGraph)
          (graphDenote (circuitToGraph c)) := by
        rw [← graphDenote_circuitToResGraph c s hs]
        exact graphEquiv_reduceFusedBatch fuel s
      obtain ⟨d, hd, hde⟩ := h1.trans h2
      exact unitaryDenote_eq_of_graphEquiv c' c d hde
  · rfl

/-! ## Splitting at the gates the front rejects

The front is Clifford; a benchmark circuit is Clifford+T. Cutting the circuit at
each `T`, `Tdg` and `Rz`, running the pass on the Clifford runs between them and
reassembling leaves the rejected gates exactly where they were. Gate count falls
where the runs allow; T-count cannot move, since no `T` is ever removed or
introduced. -/

/-- A circuit as its gate sequence. -/
def flatten : Circuit n → List (Gate n)
  | .empty => []
  | .gate g k => g :: flatten k
  | .seq a b => flatten a ++ flatten b

/-- A gate sequence as a circuit. -/
def gatesToCircuit : List (Gate n) → Circuit n
  | [] => .empty
  | g :: gs => .gate g (gatesToCircuit gs)

lemma unitaryDenote_gatesToCircuit_append (l₁ l₂ : List (Gate n)) :
    unitaryDenote (gatesToCircuit (l₁ ++ l₂))
      = unitaryDenote (Circuit.seq (gatesToCircuit l₁) (gatesToCircuit l₂)) := by
  induction l₁ with
  | nil => rw [List.nil_append, gatesToCircuit, unitaryDenote_seq_empty_left]
  | cons g gs ih =>
    show (denoteGateU g).qbind (fun _ => unitaryDenote (gatesToCircuit (gs ++ l₂)))
      = ((denoteGateU g).qbind (fun _ => unitaryDenote (gatesToCircuit gs))).qbind
          (fun _ => unitaryDenote (gatesToCircuit l₂))
    rw [ih, unitaryDenote_seq, QComp.qbind_assoc]

lemma unitaryDenote_flatten (c : Circuit n) :
    unitaryDenote (gatesToCircuit (flatten c)) = unitaryDenote c := by
  induction c with
  | empty => rfl
  | gate g k ih => rw [flatten, gatesToCircuit, unitaryDenote, ih, unitaryDenote]
  | seq a b iha ihb =>
    rw [flatten, unitaryDenote_gatesToCircuit_append, unitaryDenote_seq, iha, ihb,
      unitaryDenote_seq]

/-- Whether the front accepts a gate. Only `Rz` at a phase the residues do not
    name is left in place. -/
def isFrontGate : Gate n → Bool
  | .Rz _ _ => false
  | .RzQ _ a => (quarterResidue a).isSome
  | _ => true

/-- Run the optimizer on each maximal run the front accepts, leaving the rest in place.
    The runs go through the graph — `zxOptimize` keeps a shorter candidate only
    when `zxEquivSearch` accepts it, and that check reduces both sides. -/
def zxPassList (fuel rounds : ℕ) : ℕ → List (Gate n) → Circuit n
  | 0, gs => gatesToCircuit gs
  | _ + 1, [] => .empty
  | k + 1, g :: gs =>
      if isFrontGate g then
        .seq (zxOptimize fuel rounds (gatesToCircuit ((g :: gs).takeWhile isFrontGate)))
          (zxPassList fuel rounds k ((g :: gs).dropWhile isFrontGate))
      else .gate g (zxPassList fuel rounds k gs)

theorem unitaryDenote_zxPassList (fuel rounds k : ℕ) (gs : List (Gate n)) :
    unitaryDenote (zxPassList fuel rounds k gs) = unitaryDenote (gatesToCircuit gs) := by
  induction k generalizing gs with
  | zero => rfl
  | succ k ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      rw [zxPassList]
      split
      · rw [unitaryDenote_seq, unitaryDenote_zxOptimize, ih,
          ← unitaryDenote_seq, ← unitaryDenote_gatesToCircuit_append,
          List.takeWhile_append_dropWhile]
      · show (denoteGateU g).qbind (fun _ => unitaryDenote (zxPassList fuel rounds k gs))
          = (denoteGateU g).qbind (fun _ => unitaryDenote (gatesToCircuit gs))
        rw [ih]

/-- **The pass on a Clifford+T circuit.** -/
def zxPass (fuel rounds : ℕ) (c : Circuit n) : Circuit n :=
  zxPassList fuel rounds (c.gateCount + 1) (flatten c)

/-- **The pass preserves the channel.** -/
theorem unitaryDenote_zxPass (fuel rounds : ℕ) (c : Circuit n) :
    unitaryDenote (zxPass fuel rounds c) = unitaryDenote c := by
  rw [zxPass, unitaryDenote_zxPassList, unitaryDenote_flatten]

/-! ## The check on circuits

The front is what makes these evaluate at all. Each is a `#guard`, so it is
checked at compile time and contributes no axiom. -/

section Run

/-- Two Hadamards on one wire. -/
private def hhOne : Circuit 1 := .gate (.H 0) (.gate (.H 0) .empty)

/-- One Hadamard followed by an `S`. -/
private def hs : Circuit 1 := .gate (.H 0) (.gate (.S 0) .empty)

/-- A circuit with a `T`. -/
private def ht : Circuit 1 := .gate (.H 0) (.gate (.T 0) .empty)

-- The front produces a graph for every Clifford+T circuit.
#guard (circuitToResGraph hhOne).isSome
#guard (circuitToResGraph hs).isSome
#guard (circuitToResGraph ht).isSome

-- The check accepts a circuit against itself and does not accept `H;H` against
-- `H;S`, whose channels differ.
#guard zxEquivCheckCircuit 20 hhOne hhOne
#guard !zxEquivCheckCircuit 20 hhOne hs

-- A `T` is inside the fragment, so the check answers rather than declining.
#guard zxEquivCheckCircuit 20 ht ht

-- One seed vertex per wire, one more per `H`.
#guard (circuitToResGraph hhOne).map (fun s => s.numInterior) = some 3

private def edgeCount {m k : ℕ} (s : ResGraph m k) : ℕ :=
  ((List.finRange (m + k + s.numInterior)) ×ˢ
    (List.finRange (m + k + s.numInterior))).countP (fun p => s.adj p.1 p.2)

private def liveCount {m k : ℕ} (s : ResGraph m k) : ℕ :=
  (List.finRange (m + k + s.numInterior)).countP
    (fun v => (List.finRange (m + k + s.numInterior)).any (fun w => s.adj v w))

private def hhhhOne : Circuit 1 :=
  .gate (.H 0) (.gate (.H 0) (.gate (.H 0) (.gate (.H 0) .empty)))

-- The reduction shrinks the graph. `H;H;H;H` starts with twelve directed edges
-- on seven live vertices and comes back with eight on five.
#guard (circuitToResGraph hhhhOne).map (fun s => (edgeCount s, liveCount s)) = some (12, 7)
#guard (circuitToResGraph hhhhOne).map
  (fun s => let g := reduceFull 30 s; (edgeCount g, liveCount g)) = some (8, 5)

-- The search identifies circuits of different lengths, which is what the
-- padding and the relabelling are for: `H;H` and `H;H;H;H` are both the
-- identity, and their reduced graphs differ in size and in labelling.
#guard zxEquivSearch 30 hhOne hhOne
#guard zxEquivSearch 30 hhOne hhhhOne
#guard !zxEquivSearch 30 hhOne hs
#guard zxEquivSearch 30 ht ht

-- The optimizer removes the gates. `H;H;H;H` loses two per round and reaches the
-- empty circuit; `H;S` is not the identity and is left alone.
#guard hhhhOne.gateCount = 4
#guard (zxOptimize 30 1 hhhhOne).gateCount = 2
#guard (zxOptimize 30 2 hhhhOne).gateCount = 0
#guard (zxOptimize 30 2 hhOne).gateCount = 0
#guard (zxOptimize 30 2 hs).gateCount = 2

-- The pass goes through the graph and comes back. `H;H;H;H` and `H;H` reduce to
-- a graph the empty circuit is extracted from; `H;S` is not the identity, so at
-- this bound nothing is extracted and the circuit is kept.
#guard (zxCompile 30 0 hhhhOne).gateCount = 0
#guard (zxCompile 30 0 hhOne).gateCount = 0
#guard (zxCompile 30 0 hs).gateCount = 2


/-! ## A certified T-count, without extraction

`extract` searches circuits by size, so a circuit is only recovered from its
reduced graph at a bound reaching the circuit's optimal length
(`Benchmark/ExtractLimit`). The reduced graph is still a diagram the circuit
equals up to a nonzero scalar, and its non-Clifford spiders can be counted. So
the reduction certifies a T-count for the circuit even where no circuit comes
back out. -/

/-- The T-count of the diagram the reduction leaves, when the front accepts the
    circuit. -/
def zxTCountBound (fuel : ℕ) (c : Circuit n) : Option ℕ :=
  (circuitToResGraph c).map (fun s => ZXGraph.tCount (reduceFusedBatch fuel s))

/-- **What the bound certifies.** The circuit's graph equals, up to a nonzero
    scalar, a residue graph whose non-Clifford spider count is the bound. -/
theorem zxTCountBound_spec (fuel : ℕ) (c : Circuit n) {k : ℕ}
    (h : zxTCountBound fuel c = some k) :
    ∃ s : ResGraph n n, ZXGraph.tCount (reduceFusedBatch fuel s) = k ∧
      ZXGraph.GraphEquiv (graphDenote (reduceFusedBatch fuel s).toZXGraph)
        (graphDenote (circuitToGraph c)) := by
  rw [zxTCountBound, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨s, rfl, ?_⟩
  rw [← graphDenote_circuitToResGraph c s hs]
  exact graphEquiv_reduceFusedBatch fuel s

/-- **The bound never exceeds the circuit's own T-count.** -/
theorem zxTCountBound_le (fuel : ℕ) (c : Circuit n) {k : ℕ}
    (h : zxTCountBound fuel c = some k) :
    ∃ s : ResGraph n n, circuitToResGraph c = some s ∧ k ≤ ZXGraph.tCount s := by
  rw [zxTCountBound, Option.map_eq_some_iff] at h
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, hs, ZXGraph.tCount_reduceFusedBatch_le fuel s⟩

/-! ### A rotation that names a residue

`Gate.Rz` carries a real and the front reads the constructor, so it refuses a
`Gate.Rz` by `π/4` although `π/4` names a residue. `Gate.RzQ` carries the exact
angle `a + b·π`, `quarterResidue` reads the residue off it, and
`expPhase_quarterResidue` is what `agrees_sGateBlock` needs — agreement modulo
`2π`, which is all `graphDenote` reads. -/

/-- `T` written as a rotation by a quarter turn. -/
def tAsRzQ : Circuit 1 := Circuit.single (Gate.RzQ (0 : Fin 1) (1 / 4))

/-- `T†` written as a rotation by minus a quarter turn. -/
def tdgAsRzQ : Circuit 1 := Circuit.single (Gate.RzQ (0 : Fin 1) (-(1 / 4)))

-- The front takes a rotation by a whole number of quarter turns and refuses
-- one by an eighth, which names no residue.
#guard isFrontGate (Gate.RzQ (0 : Fin 1) (1 / 4))
#guard isFrontGate (Gate.RzQ (0 : Fin 1) (-(1 / 4)))
#guard isFrontGate (Gate.RzQ (0 : Fin 1) (1 / 2))
#guard !isFrontGate (Gate.RzQ (0 : Fin 1) (1 / 8))
#guard !isFrontGate (Gate.Rz (0 : Fin 1) 0)

#guard (circuitToResGraph tAsRzQ).isSome
#guard (circuitToResGraph tdgAsRzQ).isSome

-- And gives it the graph the corresponding gate has.
#guard zxEquivSearch 30 tAsRzQ (Circuit.single (Gate.T (0 : Fin 1)))
#guard zxEquivSearch 30 tdgAsRzQ (Circuit.single (Gate.Tdg (0 : Fin 1)))
#guard !zxEquivSearch 30 tAsRzQ (Circuit.single (Gate.Tdg (0 : Fin 1)))

end Run

end CatCrypt.Quantum.ZXGraph.Builder
