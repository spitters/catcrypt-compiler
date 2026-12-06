/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QCircuit
public import CatCrypt.Quantum.ZXCalculus

/-!
# Translation from Quantum Circuits to ZX Diagrams

This module defines a compositional translation from the `QCircuit` gate-based
circuit representation to `ZXDiagram`s from the ZX calculus.

## Main definitions

* `gateToZX1` — translate a single-qubit gate to a `ZXDiagram 1 1`
* `gateToZX2` — translate a two-qubit gate to a `ZXDiagram 2 2`
* `wireN`     — `n` parallel identity wires as a `ZXDiagram n n`
* `embedGateZX` — embed a gate acting on specific qubits into `n`-wire diagram
* `circuitToZX` — translate a full `Circuit n` to a `ZXDiagram n n`

## Structural Theorems

* `circuitToZX_empty` — empty circuit maps to `wireN n`
* `circuitToZX_seq` — sequential composition maps to ZX composition
* `circuitToZX_spiderCount_le` — spider count bounded by gate count

## References

* van de Wetering — *ZX-calculus for the working quantum computer scientist*, 2020
* Hietala et al. — *A Verified Optimizer for Quantum Circuits*, POPL 2021
-/

@[expose] public section

set_option autoImplicit false

open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.ZXCalculus
open CatCrypt.Quantum.ZXCalculus.ZXDiagram

noncomputable section

namespace CatCrypt.Quantum.CircuitToZX

/-! ## Casting Helper -/

/-- Cast a `ZXDiagram` along equalities on input/output wire counts. -/
def castZX {m₁ n₁ m₂ n₂ : ℕ} (d : ZXDiagram m₁ n₁)
    (hm : m₁ = m₂) (hn : n₁ = n₂) : ZXDiagram m₂ n₂ :=
  hm ▸ hn ▸ d

/-! ## Wire Identity -/

/-- `n` parallel identity wires.  Avoids the cast issue in `ZXDiagram.wires`
    by using `castZX` to rewrite `1 + n` to `n + 1`. -/
def wireN : (n : ℕ) → ZXDiagram n n
  | 0     => .empty
  | n + 1 => castZX (ZXDiagram.tensor .wire (wireN n)) (by omega) (by omega)

@[simp]
theorem wireN_zero : wireN 0 = .empty := rfl

theorem wireN_one : wireN 1 = castZX (ZXDiagram.tensor .wire .empty) (by omega) (by omega) := rfl

/-! ## Single-Qubit Gate Translation -/

/-- Translate a single-qubit `Gate 1` to a `ZXDiagram 1 1`.

    Standard decompositions (van de Wetering 2020):
    - `H`     = Euler form: `Z(pi/2) ; X(pi/2) ; Z(pi/2)`
    - `X`     = `X(1,1,pi)` (X-spider with phase pi)
    - `Y`     = `Z(pi) ; X(pi)` (up to global phase)
    - `Z`     = `Z(1,1,pi)`
    - `T`     = `Z(1,1,pi/4)`
    - `Tdg`   = `Z(1,1,-pi/4)`
    - `S`     = `Z(1,1,pi/2)`
    - `Rz(t)` = `Z(1,1,t)`
    - `CNOT`/`CZ` on 1 qubit are degenerate (cannot occur with distinct wires) -/
def gateToZX1 : Gate 1 → ZXDiagram 1 1
  | .H _    => hadamardBox
  | .X _    => pauliXGate
  | .Y _    => pauliYGate
  | .Z _    => pauliZGate
  | .T _    => tGateZX
  | .Tdg _  => .zSpider 1 1 (-(Real.pi / 4))
  | .S _    => sGate
  | .Rz _ θ => ZXDiagram.rzGate θ
  | .RzQ _ a => ZXDiagram.rzGate (PiLin.toReal a)
  | .CNOT _ _ => .wire   -- degenerate: only 1 qubit
  | .CZ _ _   => .wire   -- degenerate: only 1 qubit

/-! ## Two-Qubit ZX Diagrams (named aliases) -/

/-- The adjacent-qubit CNOT as a ZX diagram (control qubit 0, target qubit 1).
    Equal to `ZXCalculus.cnotGate`; its 4×4 denotation is `cnotZX_denote`
    (in `Optimization.ZXBridge`). -/
def cnotZX : ZXDiagram 2 2 := cnotGate

/-- The adjacent-qubit CZ as a ZX diagram, `CZ = (I ⊗ H) · CNOT · (I ⊗ H)`.

    `ZXCalculus.czGate` (two phase-0 Z-spiders, no Hadamard edge) denotes the
    parity projector `|00⟩⟨00| + |11⟩⟨11|`, not the CZ unitary `diag(1,1,1,-1)`;
    the ZX CZ has a Hadamard edge between the two Z-spiders, realised here by
    conjugating `cnotGate` with `hadamardBox` on the target.  `czZX` denotes the
    CZ matrix up to the nonzero scalar `i/√2` from the `hadamardBox`/`cnotGate`
    normalisations (`czZX_denote` in `Optimization.ZXBridge`). -/
def czZX : ZXDiagram 2 2 :=
  .compose (.compose (ZXDiagram.tensor .wire hadamardBox) cnotGate)
           (ZXDiagram.tensor .wire hadamardBox)

/-! ## Two-Qubit Gate Translation -/

/-- Translate a two-qubit `Gate 2` to a `ZXDiagram 2 2`.

    - `CNOT(0,1)` = Z-copy on control, X-merge on target
    - `CNOT(1,0)` = SWAP, then CNOT(0,1), then SWAP
    - `CZ(c,t)`   = `czZX` for `c ≠ t` (CZ is invariant under swap of `c, t`);
      two identity wires for `c = t`, whose `gateEmbedding` is the identity
    - Single-qubit gates on qubit 0: gate tensor wire
    - Single-qubit gates on qubit 1: wire tensor gate -/
def gateToZX2 : Gate 2 → ZXDiagram 2 2
  | .CNOT c t =>
      if c.val = 0 ∧ t.val = 1 then cnotGate
      else if c.val = 1 ∧ t.val = 0 then
        .compose (.compose .swap cnotGate) .swap
      else ZXDiagram.tensor .wire .wire  -- c = t (degenerate)
  | .CZ c t => if c = t then ZXDiagram.tensor .wire .wire else czZX
  | .H i =>
      if i.val = 0 then ZXDiagram.tensor hadamardBox .wire
      else ZXDiagram.tensor .wire hadamardBox
  | .X i =>
      if i.val = 0 then ZXDiagram.tensor pauliXGate .wire
      else ZXDiagram.tensor .wire pauliXGate
  | .Y i =>
      if i.val = 0 then ZXDiagram.tensor pauliYGate .wire
      else ZXDiagram.tensor .wire pauliYGate
  | .Z i =>
      if i.val = 0 then ZXDiagram.tensor pauliZGate .wire
      else ZXDiagram.tensor .wire pauliZGate
  | .T i =>
      if i.val = 0 then ZXDiagram.tensor tGateZX .wire
      else ZXDiagram.tensor .wire tGateZX
  | .Tdg i =>
      let tdg := ZXDiagram.zSpider 1 1 (-(Real.pi / 4))
      if i.val = 0 then ZXDiagram.tensor tdg .wire
      else ZXDiagram.tensor .wire tdg
  | .S i =>
      if i.val = 0 then ZXDiagram.tensor sGate .wire
      else ZXDiagram.tensor .wire sGate
  | .Rz i θ =>
      if i.val = 0 then ZXDiagram.tensor (ZXDiagram.rzGate θ) .wire
      else ZXDiagram.tensor .wire (ZXDiagram.rzGate θ)
  | .RzQ i a =>
      if i.val = 0 then ZXDiagram.tensor (ZXDiagram.rzGate (PiLin.toReal a)) .wire
      else ZXDiagram.tensor .wire (ZXDiagram.rzGate (PiLin.toReal a))

theorem cnotZX_eq : cnotZX = cnotGate := rfl

/-- The reverse-adjacent CNOT as a ZX diagram: control on the *higher* wire,
    target on the lower (`CNOT(1,0)` on two wires).  Obtained by conjugating the
    standard adjacent CNOT by a SWAP, `SWAP ⊚ cnotZX ⊚ SWAP`.  This is exactly
    the diagram `gateToZX2` builds for the `c = 1, t = 0` two-qubit case.  Its
    4×4 denotation is `swapCnotZX_denote` (in `Optimization.ZXBridge`). -/
def swapCnotZX : ZXDiagram 2 2 :=
  .compose (.compose .swap cnotZX) .swap

/-! ## Adjacent Two-Qubit Gate Embedding -/

/-- Embed a 2-qubit ZX diagram `d` at the adjacent wire pair `(i, i+1)` inside
    `n` parallel wires (requires `i + 2 ≤ n`): identity wires on qubits
    `0..i-1`, then `d` on qubits `i, i+1`, then identity wires on
    `i+2 .. n-1`.  Concretely `wireN i ⊗ (d ⊗ wireN (n - i - 2))`, cast from
    `i + (2 + (n - i - 2))` to `n`.

    For `i + 2 > n` (out of range) it returns `wireN n` (identity), so the
    function is total. -/
def embedAdjZX (n i : ℕ) (d : ZXDiagram 2 2) : ZXDiagram n n :=
  if h : i + 2 ≤ n then
    castZX (ZXDiagram.tensor (wireN i) (ZXDiagram.tensor d (wireN (n - i - 2))))
      (by omega) (by omega)
  else
    wireN n

/-! ## Swap Network (general far-apart routing) -/

/-- The adjacent transposition of wires `k` and `k + 1` inside `n` parallel
    wires: identity wires elsewhere, a `swap` on the pair `(k, k+1)`.  This is
    `embedAdjZX n k .swap`; its denotation is the qubit-transposition
    permutation matrix `I_{2^k} ⊗ SWAP ⊗ I_{2^(n-k-2)}` (`swapAdjZX_denote`). -/
def swapAdjZX (n k : ℕ) : ZXDiagram n n := embedAdjZX n k .swap

/-- A descending chain of adjacent swaps that moves the wire at position `j`
    rightwards/downwards to position `j + steps`, sliding the wires in between
    one position to the left.  `routeChain n j steps` composes
    `swapAdjZX n j ⊚ swapAdjZX n (j+1) ⊚ … ⊚ swapAdjZX n (j+steps-1)`.

    With `steps = 0` it is the identity (`wireN n`).  Concretely it realises the
    cyclic shift needed to bring a control or target wire adjacent to its
    partner before applying an adjacent two-qubit gate. -/
def routeChain (n : ℕ) (j : ℕ) : ℕ → ZXDiagram n n
  | 0          => wireN n
  | steps + 1  => .compose (swapAdjZX n j) (routeChain n (j + 1) steps)

/-- The inverse swap chain of `routeChain n j steps`: the same adjacent
    transpositions composed in the *reverse* order.  Because each `swapAdjZX`
    is an involution, `routeChainRev` realises the inverse permutation, so
    `routeChain n j steps ⊚ routeChainRev n j steps` denotes the identity
    (`routeChain_routeChainRev_id`).  `routeChain` is a cyclic shift (NOT
    self-inverse for `steps ≥ 2`), so the reverse chain is what undoes the
    routing — using the same chain twice would double the shift. -/
def routeChainRev (n : ℕ) (j : ℕ) : ℕ → ZXDiagram n n
  | 0          => wireN n
  | steps + 1  => .compose (routeChainRev n (j + 1) steps) (swapAdjZX n j)

/-- Route an adjacent two-qubit diagram `d` (acting on wires `c, c+1`) so that it
    acts on the *far* pair `(c, c + 1 + gap)`.  The ascending swap chain
    `P = routeChain n (c+1) gap` realises a permutation `π` that fixes `c` and
    maps wire `c+1 ↦ c+1+gap` (= the target), so *conjugating* the adjacent gate
    by `P` relabels its moving leg from `c+1` to the far wire:
    `P ⊚ (embedAdjZX n c d) ⊚ P⁻¹` with `P⁻¹ = routeChainRev n (c+1) gap`.

    With the `denote` convention `denote (compose A B) = B.denote * A.denote`,
    this denotes `P.denote * (embedAdjZX …).denote * P⁻¹.denote`
    (= `p · E · p⁻¹`, conjugation by `π`).  Note the orientation: `P` is on the
    *outer left*, `P⁻¹` on the inner right — the opposite orientation
    (`P⁻¹ · E · P`) would only advance the near leg by one (to `c+2`), collapsing
    the far routing via disjoint-swap commutation. -/
def embedFarZX (n c gap : ℕ) (d : ZXDiagram 2 2) : ZXDiagram n n :=
  let P := routeChain n (c + 1) gap
  let Pinv := routeChainRev n (c + 1) gap
  .compose (.compose Pinv (embedAdjZX n c d)) P

/-- Embed a 1-qubit ZX diagram `d` at wire `i` inside `n` parallel wires:
    identity wires below (`wireN i`), `d` on wire `i`, identity wires above
    (`wireN (n-i-1)`).  Its denotation is the Kronecker embedding
    `I_{2^i} ⊗ d ⊗ I_{2^(n-i-1)}` (`embedSingleZX_denote`). -/
def embedSingleZX (n i : ℕ) (d : ZXDiagram 1 1) : ZXDiagram n n :=
  if h : i + 1 ≤ n then
    castZX (ZXDiagram.tensor (wireN i) (ZXDiagram.tensor d (wireN (n - i - 1))))
      (by omega) (by omega)
  else
    wireN n

/-! ## General Gate Embedding -/

/-- Embed a gate into an `n`-wire ZX diagram by placing the gate at the
    appropriate qubit position(s) and threading identity wires elsewhere.

    For the general case (arbitrary `n`), this requires routing wires via
    swaps to bring target qubits adjacent. We handle `n = 1` and `n = 2`
    concretely.  For `n ≥ 3`:
    - an *adjacent* CNOT/CZ (`t = c + 1`) gets a translation via
      `embedAdjZX`;
    - a *reverse-adjacent* CNOT (`c = t + 1`) routes through `swapCnotZX`
      (`SWAP ⊚ CNOT ⊚ SWAP`) embedded at the lower wire `t`;
    - a *reverse-adjacent* CZ (`c = t + 1`) reuses the symmetric `czZX`
      (CZ is invariant under control/target swap);
    - *far-apart* CNOT/CZ (`|c - t| ≥ 2`) route through `embedFarZX`, a swap
      network conjugating the adjacent gate.
    Remaining out-of-pattern multi-qubit gates fall back to `wireN n`. -/
def embedGateZX {n : ℕ} (g : Gate n) : ZXDiagram n n :=
  match n, g with
  | 1, g => gateToZX1 g
  | 2, g => gateToZX2 g
  | (_ + 3), .H i => embedSingleZX _ i.val hadamardBox
  | (_ + 3), .X i => embedSingleZX _ i.val pauliXGate
  | (_ + 3), .Y i => embedSingleZX _ i.val pauliYGate
  | (_ + 3), .Z i => embedSingleZX _ i.val pauliZGate
  | (_ + 3), .T i => embedSingleZX _ i.val tGateZX
  | (_ + 3), .Tdg i => embedSingleZX _ i.val (.zSpider 1 1 (-(Real.pi / 4)))
  | (_ + 3), .S i => embedSingleZX _ i.val sGate
  | (_ + 3), .Rz i θ => embedSingleZX _ i.val (ZXDiagram.rzGate θ)
  | (_ + 3), .RzQ i a => embedSingleZX _ i.val (ZXDiagram.rzGate (PiLin.toReal a))
  | (_ + 3), .CNOT c t =>
      if t.val = c.val + 1 then embedAdjZX _ c.val cnotZX
      else if c.val = t.val + 1 then embedAdjZX _ t.val swapCnotZX
      else if c.val + 1 < t.val then
        embedFarZX _ c.val (t.val - c.val - 1) cnotZX
      else if t.val + 1 < c.val then
        embedFarZX _ t.val (c.val - t.val - 1) swapCnotZX
      else wireN _
  | (_ + 3), .CZ c t =>
      if t.val = c.val + 1 then embedAdjZX _ c.val czZX
      else if c.val = t.val + 1 then embedAdjZX _ t.val czZX
      else if c.val + 1 < t.val then
        embedFarZX _ c.val (t.val - c.val - 1) czZX
      else if t.val + 1 < c.val then
        embedFarZX _ t.val (c.val - t.val - 1) czZX
      else wireN _
  | _, _ => wireN _  -- general routing requires swap networks

/-! ## Circuit Translation -/

/-- Translate a `Circuit n` to a `ZXDiagram n n`.

    - `empty` maps to `wireN n` (identity diagram)
    - `gate g c` maps to `embedGateZX g` composed with `circuitToZX c`
    - `seq c1 c2` maps to `circuitToZX c1` composed with `circuitToZX c2` -/
def circuitToZX {n : ℕ} : Circuit n → ZXDiagram n n
  | .empty    => wireN n
  | .gate g c => .compose (embedGateZX g) (circuitToZX c)
  | .seq c₁ c₂ => .compose (circuitToZX c₁) (circuitToZX c₂)

/-! ## Structural Theorems -/

/-- Empty circuit translates to identity wires. -/
@[simp]
theorem circuitToZX_empty {n : ℕ} :
    circuitToZX (.empty : Circuit n) = wireN n := rfl

/-- Sequential composition translates to ZX sequential composition. -/
@[simp]
theorem circuitToZX_seq {n : ℕ} (c₁ c₂ : Circuit n) :
    circuitToZX (.seq c₁ c₂) = .compose (circuitToZX c₁) (circuitToZX c₂) := rfl

/-- Gate-then-continuation translates to ZX composition. -/
@[simp]
theorem circuitToZX_gate {n : ℕ} (g : Gate n) (c : Circuit n) :
    circuitToZX (.gate g c) = .compose (embedGateZX g) (circuitToZX c) := rfl

/-- A single-gate circuit (gate followed by empty) translates to the gate
    composed with the identity. -/
theorem circuitToZX_single {n : ℕ} (g : Gate n) :
    circuitToZX (.single g) = .compose (embedGateZX g) (wireN n) := rfl

/-! ## Gate Decomposition Identities -/

/-- The Hadamard translation matches the ZXCalculus Hadamard box. -/
theorem gateToZX1_H (i : Fin 1) :
    gateToZX1 (.H i) = hadamardBox := rfl

/-- Z-rotation translates to Z-spider. -/
theorem gateToZX1_Rz (i : Fin 1) (θ : ℝ) :
    gateToZX1 (.Rz i θ) = ZXDiagram.rzGate θ := rfl

/-- T gate translates to Z-spider with phase pi/4. -/
theorem gateToZX1_T (i : Fin 1) :
    gateToZX1 (.T i) = tGateZX := rfl

/-- CNOT(0,1) translates to the standard ZX CNOT diagram. -/
theorem gateToZX2_CNOT_01 :
    gateToZX2 (.CNOT ⟨0, by omega⟩ ⟨1, by omega⟩) = cnotGate := by
  simp [gateToZX2]

/-! ## Spider Count Bound -/

/-- `castZX` preserves spider count. -/
private theorem spiderCount_castZX {m₁ n₁ m₂ n₂ : ℕ}
    (d : ZXDiagram m₁ n₁) (hm : m₁ = m₂) (hn : n₁ = n₂) :
    (castZX d hm hn).spiderCount = d.spiderCount := by
  subst hm; subst hn; rfl

/-- `wireN n` has zero spiders. -/
private theorem wireN_spiderCount (n : ℕ) : (wireN n).spiderCount = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wireN, spiderCount_castZX, ZXDiagram.spiderCount, ih]

/-- Each single-qubit gate translates to at most 3 spiders. -/
private theorem gateToZX1_spiderCount (g : Gate 1) :
    (gateToZX1 g).spiderCount ≤ 3 := by
  cases g with
  | H => simp [gateToZX1, hadamardBox, ZXDiagram.spiderCount]
  | X => simp [gateToZX1, pauliXGate, ZXDiagram.spiderCount]
  | Y => simp [gateToZX1, pauliYGate, ZXDiagram.spiderCount]
  | Z => simp [gateToZX1, pauliZGate, ZXDiagram.spiderCount]
  | T => simp [gateToZX1, tGateZX, ZXDiagram.spiderCount]
  | Tdg => simp [gateToZX1, ZXDiagram.spiderCount]
  | S => simp [gateToZX1, sGate, ZXDiagram.spiderCount]
  | Rz _ θ => simp [gateToZX1, ZXDiagram.rzGate, ZXDiagram.spiderCount]
  | RzQ _ a => simp [gateToZX1, ZXDiagram.rzGate, ZXDiagram.spiderCount]
  | CNOT _ _ => simp [gateToZX1, ZXDiagram.spiderCount]
  | CZ _ _ => simp [gateToZX1, ZXDiagram.spiderCount]

/-- Each two-qubit gate translates to at most 8 spiders. -/
private theorem gateToZX2_spiderCount (g : Gate 2) :
    (gateToZX2 g).spiderCount ≤ 8 := by
  cases g with
  | H i => simp [gateToZX2]; split <;> simp [hadamardBox, ZXDiagram.spiderCount]
  | X i => simp [gateToZX2]; split <;> simp [pauliXGate, ZXDiagram.spiderCount]
  | Y i => simp [gateToZX2]; split <;> simp [pauliYGate, ZXDiagram.spiderCount]
  | Z i => simp [gateToZX2]; split <;> simp [pauliZGate, ZXDiagram.spiderCount]
  | T i => simp [gateToZX2]; split <;> simp [tGateZX, ZXDiagram.spiderCount]
  | Tdg i => simp [gateToZX2]; split <;> simp [ZXDiagram.spiderCount]
  | S i => simp [gateToZX2]; split <;> simp [sGate, ZXDiagram.spiderCount]
  | Rz i θ => simp [gateToZX2]; split <;> simp [ZXDiagram.rzGate, ZXDiagram.spiderCount]
  | RzQ i a => simp [gateToZX2]; split <;> simp [ZXDiagram.rzGate, ZXDiagram.spiderCount]
  | CNOT c t =>
    simp only [gateToZX2]
    split
    · simp [cnotGate, ZXDiagram.spiderCount]
    · split
      · simp [cnotGate, ZXDiagram.spiderCount]
      · simp [ZXDiagram.spiderCount]
  | CZ c t =>
    simp only [gateToZX2]
    split
    · simp [ZXDiagram.spiderCount]
    · exact le_of_eq rfl

/-- `embedAdjZX` adds exactly the spiders of `d` (identity wires contribute
    none); in the out-of-range branch it is `wireN n` (zero spiders).  Either
    way the spider count is bounded by `d.spiderCount`. -/
theorem embedAdjZX_spiderCount (n i : ℕ) (d : ZXDiagram 2 2) :
    (embedAdjZX n i d).spiderCount ≤ d.spiderCount := by
  unfold embedAdjZX
  split
  · simp only [spiderCount_castZX, ZXDiagram.spiderCount, wireN_spiderCount,
      Nat.add_zero, Nat.zero_add, le_refl]
  · simp only [wireN_spiderCount]; exact Nat.zero_le _

/-- `embedSingleZX n i d` adds only the spiders of the single-qubit diagram `d`:
    the surrounding identity wires are spider-free. -/
theorem embedSingleZX_spiderCount (n i : ℕ) (d : ZXDiagram 1 1) :
    (embedSingleZX n i d).spiderCount ≤ d.spiderCount := by
  unfold embedSingleZX
  split
  · simp only [spiderCount_castZX, ZXDiagram.spiderCount, wireN_spiderCount,
      Nat.add_zero, Nat.zero_add, le_refl]
  · simp only [wireN_spiderCount]; exact Nat.zero_le _

/-- `cnotZX` has two spiders. -/
theorem cnotZX_spiderCount : cnotZX.spiderCount = 2 := rfl

/-- `czZX` has eight spiders (`cnotGate`'s 2 plus two `hadamardBox`es at 3 each). -/
theorem czZX_spiderCount : czZX.spiderCount = 8 := rfl

/-- `swapCnotZX` (`SWAP ⊚ cnotZX ⊚ SWAP`) has two spiders (the swaps are
    spider-free). -/
theorem swapCnotZX_spiderCount : swapCnotZX.spiderCount = 2 := rfl

/-- `swapAdjZX n k` (an embedded `swap`) has zero spiders. -/
theorem swapAdjZX_spiderCount (n k : ℕ) : (swapAdjZX n k).spiderCount = 0 := by
  unfold swapAdjZX
  have := embedAdjZX_spiderCount n k .swap
  simpa [ZXDiagram.spiderCount] using Nat.le_zero.mp this

/-- `routeChain` is a composition of (spider-free) adjacent swaps, hence has
    zero spiders. -/
theorem routeChain_spiderCount (n j steps : ℕ) :
    (routeChain n j steps).spiderCount = 0 := by
  induction steps generalizing j with
  | zero => simpa [routeChain] using wireN_spiderCount n
  | succ s ih =>
    simp only [routeChain, ZXDiagram.spiderCount, swapAdjZX_spiderCount, ih]

/-- `routeChainRev` (the reverse swap chain) is likewise spider-free. -/
theorem routeChainRev_spiderCount (n j steps : ℕ) :
    (routeChainRev n j steps).spiderCount = 0 := by
  induction steps generalizing j with
  | zero => simpa [routeChainRev] using wireN_spiderCount n
  | succ s ih =>
    simp only [routeChainRev, ZXDiagram.spiderCount, swapAdjZX_spiderCount, ih]

/-- `embedFarZX n c gap d` adds only the spiders of `d`: the surrounding swap
    network (`routeChain` and its reverse `routeChainRev`) is spider-free, so its
    spider count is bounded by `d.spiderCount`. -/
theorem embedFarZX_spiderCount (n c gap : ℕ) (d : ZXDiagram 2 2) :
    (embedFarZX n c gap d).spiderCount ≤ d.spiderCount := by
  simp only [embedFarZX, ZXDiagram.spiderCount, routeChain_spiderCount,
    routeChainRev_spiderCount, Nat.zero_add, Nat.add_zero]
  exact embedAdjZX_spiderCount n c d

/-- Each gate embedding has at most 8 spiders.  (The adjacent-`CZ` embedding is
    the densest: `CZ = (I ⊗ H)·CNOT·(I ⊗ H)` contributes the 2 `cnotGate`
    spiders plus two 3-spider `hadamardBox`es.) -/
private theorem embedGateZX_spiderCount {n : ℕ} (g : Gate n) :
    (embedGateZX g).spiderCount ≤ 8 := by
  match n, g with
  | 0, g => cases g <;> exact (Fin.elim0 ‹_›)
  | 1, g => exact le_trans (gateToZX1_spiderCount g) (by omega)
  | 2, g => exact gateToZX2_spiderCount g
  | _ + 3, .H _ => exact le_trans (embedSingleZX_spiderCount _ _ _) (by decide)
  | _ + 3, .X _ => exact le_trans (embedSingleZX_spiderCount _ _ _) (by decide)
  | _ + 3, .Y _ => exact le_trans (embedSingleZX_spiderCount _ _ _) (by decide)
  | _ + 3, .Z _ => exact le_trans (embedSingleZX_spiderCount _ _ _) (by decide)
  | _ + 3, .T _ => exact le_trans (embedSingleZX_spiderCount _ _ _) (by decide)
  | _ + 3, .Tdg _ => exact le_trans (embedSingleZX_spiderCount _ _ _) (by decide)
  | _ + 3, .S _ => exact le_trans (embedSingleZX_spiderCount _ _ _) (by decide)
  | _ + 3, .Rz _ _ => exact le_trans (embedSingleZX_spiderCount _ _ _) (by
      simp [ZXDiagram.rzGate, ZXDiagram.spiderCount])
  | _ + 3, .RzQ _ _ => exact le_trans (embedSingleZX_spiderCount _ _ _) (by
      simp [ZXDiagram.rzGate, ZXDiagram.spiderCount])
  | _ + 3, .CNOT c t =>
      simp only [embedGateZX]
      split
      · exact le_trans (embedAdjZX_spiderCount _ _ _)
          (by rw [cnotZX_spiderCount]; omega)
      split
      · exact le_trans (embedAdjZX_spiderCount _ _ _)
          (by rw [swapCnotZX_spiderCount]; omega)
      split
      · exact le_trans (embedFarZX_spiderCount _ _ _ _)
          (by rw [cnotZX_spiderCount]; omega)
      split
      · exact le_trans (embedFarZX_spiderCount _ _ _ _)
          (by rw [swapCnotZX_spiderCount]; omega)
      · simp [wireN_spiderCount]
  | _ + 3, .CZ c t =>
      simp only [embedGateZX]
      split
      · exact le_trans (embedAdjZX_spiderCount _ _ _)
          (by rw [czZX_spiderCount])
      split
      · exact le_trans (embedAdjZX_spiderCount _ _ _)
          (by rw [czZX_spiderCount])
      split
      · exact le_trans (embedFarZX_spiderCount _ _ _ _)
          (by rw [czZX_spiderCount])
      split
      · exact le_trans (embedFarZX_spiderCount _ _ _ _)
          (by rw [czZX_spiderCount])
      · simp [wireN_spiderCount]

/-- The spider count of a translated circuit is bounded by a constant
    multiple of the gate count (each gate produces at most 8 spiders). -/
theorem circuitToZX_spiderCount_le {n : ℕ} (c : Circuit n) :
    (circuitToZX c).spiderCount ≤ 8 * c.gateCount + (wireN n).spiderCount := by
  induction c with
  | empty => simp [circuitToZX]
  | gate g c ih =>
    simp only [circuitToZX, ZXDiagram.spiderCount, Circuit.gateCount]
    calc (embedGateZX g).spiderCount + (circuitToZX c).spiderCount
        ≤ 8 + (8 * c.gateCount + (wireN n).spiderCount) := by
          linarith [embedGateZX_spiderCount g]
      _ = 8 * (1 + c.gateCount) + (wireN n).spiderCount := by ring
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [circuitToZX, ZXDiagram.spiderCount, Circuit.gateCount]
    calc (circuitToZX c₁).spiderCount + (circuitToZX c₂).spiderCount
        ≤ (8 * c₁.gateCount + (wireN n).spiderCount) +
          (8 * c₂.gateCount + (wireN n).spiderCount) := by linarith
      _ = 8 * (c₁.gateCount + c₂.gateCount) + 2 * (wireN n).spiderCount := by ring
      _ ≤ 8 * (c₁.gateCount + c₂.gateCount) + (wireN n).spiderCount := by
          linarith [wireN_spiderCount n]

end CatCrypt.Quantum.CircuitToZX
