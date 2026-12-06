/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.CircuitToZX
public import CatCrypt.Quantum.ZXOptimize
public import CatCrypt.Quantum.Optimization.PhaseInvariance
public import CatCrypt.Quantum.ZXBialgebra
public import CatCrypt.Quantum.Optimization.MixedCommute
public import CatCrypt.Quantum.Optimization.SwapConj

/-!
# Semantic bridge: ZX denotation meets the circuit unitary semantics

This module connects the `circuitToZX` translation (`CircuitToZX.lean`) to the
real gate-matrix semantics `gateMatrix1` / `gateEmbedding` / `unitaryDenote`
(`QCircuit.lean`, `GateUnitarity.lean`). The point is to let the
*already-proven-sound* ZX optimizer (`ZXOptimize.optimize_correct`, stated
with `≃zx`, i.e. equality up to a nonzero scalar) reach `unitaryDenote`.

## Main results

* `gateToZX1_denote_equiv` — the ZX diagram of a single-qubit gate denotes its matrix up to a
  nonzero scalar;
* `circuitToZX_denote_equiv` — the same for one-qubit circuits;
* `embedGateZX_gateEmbedding`, `circuitToZX_denote_gateEmbedding` — the diagram of a gate and of a
  circuit on `m + 3` wires denotes the matrix of the gate and of the circuit up to a nonzero scalar;
* `unitaryDenote_eq_of_circuitToZX_equiv` — circuits on `m + 3` wires whose diagrams are
  ZX-equivalent have the same unitary channel.

## Strategy

`denote` is a monoidal functor:
`denote (compose d₁ d₂) = d₂.denote * d₁.denote` (definitional). So the bridge
reduces to *per-gate* agreement, lifted by functoriality.

* **Phase 1 — generators.** `(gateToZX1 g).denote ≃zx gateMatrix1' g` for every
  single-qubit gate (`gateToZX1_denote_equiv`). Each is a 2×2 fact.
* **Phase 2 — assembly.** Functoriality lifts the generators to
  `(circuitToZX c).denote ≃zx circuitMatrix1 c` for `c : Circuit 1`
  (`circuitToZX_denote_equiv`).
* **Phase 3 — semantics.** `≃zx` discards a *nonzero* scalar, and a global phase
  is invisible to the conjugation channel (`conjugate_smul_unit`). A scalar
  relating two unitary matrices has modulus one
  (`mul_conj_eq_one_of_unitary_smul`), so a ZX-equivalence of single-qubit
  circuits upgrades to equality of `unitaryDenote`
  (`unitaryDenote_eq_of_circuitToZX_equiv_one`).
* **Phase 4 — two-qubit.** `cnotGate` generator (`gateToZX2_CNOT01_denote`) and
  the tensor-functoriality lift; the residual is documented inline.
* **Stage C/D — `n` qubits.** The per-gate bridge `embedGateZX_gateEmbedding` and
  its functorial assembly `circuitToZX_denote_gateEmbedding` give the circuit
  unitary `circuitUnitaryN` up to a nonzero scalar; `circuitUnitaryGroupN` places
  it in the unitary group and `unitaryDenote_eq_unitaryChannelN` identifies
  `unitaryDenote` with its conjugation channel, so
  `unitaryDenote_eq_of_circuitToZX_equiv` reaches the channel semantics on
  `m + 3` wires.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.ZXCalculus
open CatCrypt.Quantum.ZXCalculus.ZXDiagram
open CatCrypt.Quantum.CircuitToZX
open CatCrypt.Quantum.Programs.Qubit

noncomputable section

namespace CatCrypt.Quantum.Optimization.ZXBridge

/-! ## Phase 1 — per-gate generators

For each single-qubit `Gate 1`, the ZX denotation of `gateToZX1 g` agrees,
up to a nonzero scalar, with the standard 2×2 gate matrix `gateMatrix1 g`.
We package the target matrix as a total function (the `Option` in
`gateMatrix1` is `some` on every single-qubit generator). -/

/-- The 2×2 target matrix of a single-qubit gate, total on the generators that
    `gateToZX1` maps to a `ZXDiagram 1 1`. For the degenerate cases
    (`CNOT`/`CZ` on one qubit) the target is the identity, matching
    `gateToZX1`'s `.wire`. -/
def gateMatrix1' (g : Gate 1) : Matrix (Fin 2) (Fin 2) ℂ :=
  match g with
  | .H _    => hadamard
  | .X _    => pauliX
  | .Y _    => pauliY
  | .Z _    => pauliZ
  | .T _    => tGate
  | .Tdg _  => tDaggerGate
  | .S _    => phaseS
  | .Rz _ θ => QCircuit.rzGate θ
  | .RzQ _ a => QCircuit.rzGate (PiLin.toReal a)
  | .CNOT _ _ => 1
  | .CZ _ _   => 1

/-- The `Z`-spider on one wire is the diagonal phase gate `diag(1, e^{iα})`. -/
theorem zSpiderMatrix_one_one (α : ℝ) :
    zSpiderMatrix 1 1 α = !![1, 0; 0, Complex.exp (Complex.I * (α : ℂ))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zSpiderMatrix, repeatedBasisKet, Matrix.of_apply, Fin.isValue]

/-! ### Diagonal-gate generators (Z, S, T, Tdg, Rz): strict equality -/

private theorem exp_I_pi_half' : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (↑(Real.pi / 2) : ℂ) * Complex.I from by
    push_cast; ring]
  rw [Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

private theorem exp_I_pi' : Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) = -1 := by
  rw [show Complex.I * ((Real.pi : ℝ) : ℂ) = (↑Real.pi : ℂ) * Complex.I from by ring]
  exact Complex.exp_pi_mul_I

/-- `Z`-gate generator. -/
theorem zSpider_pi_eq_pauliZ : zSpiderMatrix 1 1 Real.pi = pauliZ := by
  rw [zSpiderMatrix_one_one, exp_I_pi']
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.of_apply]

/-- `S`-gate generator. -/
theorem zSpider_half_pi_eq_phaseS : zSpiderMatrix 1 1 (Real.pi / 2) = phaseS := by
  rw [zSpiderMatrix_one_one, exp_I_pi_half']
  ext i j; fin_cases i <;> fin_cases j <;> simp [phaseS, Matrix.of_apply]

/-- `T`-gate generator. -/
theorem zSpider_quarter_pi_eq_tGate : zSpiderMatrix 1 1 (Real.pi / 4) = tGate := by
  rw [zSpiderMatrix_one_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [tGate, Matrix.of_apply]

/-- `Tdg`-gate generator: `Z(-π/4)` equals `tDaggerGate`. -/
theorem zSpider_neg_quarter_pi_eq_tDagger :
    zSpiderMatrix 1 1 (-(Real.pi / 4)) = tDaggerGate := by
  rw [zSpiderMatrix_one_one,
    show Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) = -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) from by
      push_cast; ring]
  ext i j; fin_cases i <;> fin_cases j <;> simp [tDaggerGate, Matrix.of_apply]

/-- `Rz(θ)`-gate generator. -/
theorem zSpider_eq_rzGate (θ : ℝ) : zSpiderMatrix 1 1 θ = QCircuit.rzGate θ := by
  rw [zSpiderMatrix_one_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [QCircuit.rzGate, Matrix.of_apply]

/-! ### X and Y generators (colour-change / Euler decomposition) -/

/-- `X`-gate generator: the π-phase X-spider is the Pauli-X matrix. -/
theorem xSpider_pi_eq_pauliX : xSpiderMatrix 1 1 Real.pi = pauliX := by
  have hinvsq2 : (↑(Real.sqrt 2) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq]; exact ofReal_sqrt2_inv_sq
  have hH00 : hadamardMatrix 0 0 = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  have hH01 : hadamardMatrix 0 1 = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  have hH10 : hadamardMatrix 1 0 = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  have hH11 : hadamardMatrix 1 1 = -((↑(Real.sqrt 2) : ℂ)⁻¹) := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  simp only [xSpiderMatrix, hadamardTensor_one_eq, zSpider_pi_eq_pauliZ]
  rw [Matrix.mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliZ, pauliX, Matrix.of_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
       Fin.mk_zero, Fin.mk_one, hH00, hH01, hH10, hH11, Fin.isValue] ;
     ring_nf) <;>
    (first | rfl
           | linear_combination hinvsq2 | linear_combination -hinvsq2
           | linear_combination 2 * hinvsq2)

/-- `Y`-gate generator (up to a global phase `-i`): the ZX `Y = Z(π)·X(π)`
    diagram denotes `pauliX · pauliZ = (-i) • pauliY`. -/
theorem pauliYGate_denote_eq :
    denote pauliYGate = (-Complex.I) • pauliY := by
  show xSpiderMatrix 1 1 Real.pi * zSpiderMatrix 1 1 Real.pi = (-Complex.I) • pauliY
  rw [xSpider_pi_eq_pauliX, zSpider_pi_eq_pauliZ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX, pauliZ, pauliY, Matrix.of_apply,
      Matrix.smul_apply, Complex.I_mul_I]

/-! ### Hadamard generator (up to a global phase via `hadamardBox_denote_eq`) -/

/-- `H`-gate generator (up to the global phase `(1+i)/√2`): the ZX Hadamard box
    denotes `((1+i)/√2) • hadamard`. This is `hadamardBox_denote_eq` with the
    target named `hadamard` (definitionally `hadamardMatrix`). -/
theorem hadamardBox_denote_eq' :
    denote hadamardBox = ((1 + Complex.I) / ↑(Real.sqrt 2)) • hadamard :=
  hadamardBox_denote_eq

/-! ## Phase 1 (assembled): single-qubit generators agree up to a nonzero scalar

`(gateToZX1 g).denote ≃zx gateMatrix1' g` for every `g : Gate 1`, where `≃zx`
is matrix-equality up to a nonzero scalar (`ZXDiagram.equiv` reads through
`denote`). The scalar is `1` for the diagonal/X generators, `-i` for `Y`, and
`(1+i)/√2` for `H`. -/

/-- Helper: `(1+i)/√2 ≠ 0`. -/
private theorem hadamard_phase_ne_zero :
    ((1 + Complex.I) / ↑(Real.sqrt 2) : ℂ) ≠ 0 := by
  apply div_ne_zero
  · intro h
    have := congrArg Complex.im h
    simp at this
  · exact sqrt2_ne_zero

/-- **Phase 1.** Each single-qubit gate's ZX translation denotes its standard
    2×2 gate matrix up to a nonzero scalar. -/
theorem gateToZX1_denote_equiv (g : Gate 1) :
    (gateToZX1 g).denote = (gateMatrix1' g) ∨
    ∃ c : ℂ, c ≠ 0 ∧ (gateToZX1 g).denote = c • (gateMatrix1' g) := by
  cases g with
  | H _ => exact Or.inr ⟨_, hadamard_phase_ne_zero, hadamardBox_denote_eq'⟩
  | X _ => exact Or.inl (by show xSpiderMatrix 1 1 Real.pi = pauliX; exact xSpider_pi_eq_pauliX)
  | Y _ => exact Or.inr ⟨-Complex.I, by simp [Complex.I_ne_zero], pauliYGate_denote_eq⟩
  | Z _ => exact Or.inl (by show zSpiderMatrix 1 1 Real.pi = pauliZ; exact zSpider_pi_eq_pauliZ)
  | T _ => exact Or.inl (by
      show zSpiderMatrix 1 1 (Real.pi / 4) = tGate; exact zSpider_quarter_pi_eq_tGate)
  | Tdg _ => exact Or.inl (by
      show zSpiderMatrix 1 1 (-(Real.pi / 4)) = tDaggerGate
      exact zSpider_neg_quarter_pi_eq_tDagger)
  | S _ => exact Or.inl (by show zSpiderMatrix 1 1 (Real.pi / 2) = phaseS; exact zSpider_half_pi_eq_phaseS)
  | Rz _ θ => exact Or.inl (by show zSpiderMatrix 1 1 θ = QCircuit.rzGate θ; exact zSpider_eq_rzGate θ)
  | RzQ _ a => exact Or.inl (zSpider_eq_rzGate (PiLin.toReal a))
  | CNOT _ _ => exact Or.inl rfl
  | CZ _ _ => exact Or.inl rfl

/-- **Phase 1 (packaged as `≃zx`).** The single-qubit generator equivalence as a
    ZX equivalence to the constant `ZXDiagram` carrying the target
    matrix. We expose the matrix-level statement directly, since `gateMatrix1'`
    is a raw matrix, not a diagram. -/
theorem gateToZX1_denote_smul_equiv (g : Gate 1) :
    ∃ c : ℂ, c ≠ 0 ∧ (gateToZX1 g).denote = c • (gateMatrix1' g) := by
  rcases gateToZX1_denote_equiv g with h | ⟨c, hc, h⟩
  · exact ⟨1, one_ne_zero, by rw [h, one_smul]⟩
  · exact ⟨c, hc, h⟩

/-! ## Phase 2 — assembly: the whole single-qubit circuit

By functoriality of `denote` (`denote (compose d₁ d₂) = d₂.denote * d₁.denote`)
and `embedGateZX (n := 1) = gateToZX1`, the per-gate generators lift to the
matrix of the whole circuit. We collect the standard unitary of a
single-qubit circuit as a *right-to-left* product (matching the `denote`
convention `compose d₁ d₂ ↦ d₂ * d₁`). -/

/-- The composite 2×2 unitary of a single-qubit circuit, built from the
    per-gate matrices in the order `denote` multiplies them: `gate g c`
    contributes `circuitMatrix1 c * gateMatrix1' g`. -/
def circuitMatrix1 : Circuit 1 → Matrix (Fin 2) (Fin 2) ℂ
  | .empty    => 1
  | .gate g c => circuitMatrix1 c * gateMatrix1' g
  | .seq c₁ c₂ => circuitMatrix1 c₂ * circuitMatrix1 c₁

/-- `wireN 1` (the `empty`-circuit translation) denotes the 2×2 identity. -/
theorem wireN_one_denote : (wireN 1).denote = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [wireN_one]
  show (castZX (ZXDiagram.tensor .wire .empty) _ _).denote = 1
  simp only [castZX]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [denote, tensorMatrix, Matrix.one_apply, Matrix.of_apply, finProdFinEquiv] <;> decide

/-- **Phase 2.** The ZX translation of any single-qubit circuit denotes the
    circuit's composite unitary `circuitMatrix1 c`, up to a nonzero scalar. The
    scalar is the (nonzero) product of the per-gate phases. -/
theorem circuitToZX_denote_equiv (c : Circuit 1) :
    ∃ d : ℂ, d ≠ 0 ∧ (circuitToZX c).denote = d • circuitMatrix1 c := by
  induction c with
  | empty =>
    exact ⟨1, one_ne_zero, by
      simp only [circuitToZX, circuitMatrix1, one_smul, wireN_one_denote]⟩
  | gate g c ih =>
    obtain ⟨d, hd, hc⟩ := ih
    obtain ⟨e, he, hg⟩ := gateToZX1_denote_smul_equiv g
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    -- denote (compose (embedGateZX g) (circuitToZX c)) = (circuitToZX c).denote * (gateToZX1 g).denote
    show (circuitToZX c).denote * (gateToZX1 g).denote = (d * e) • (circuitMatrix1 c * gateMatrix1' g)
    rw [hc, hg, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | seq c₁ c₂ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁, hc₁⟩ := ih₁
    obtain ⟨d₂, hd₂, hc₂⟩ := ih₂
    refine ⟨d₂ * d₁, mul_ne_zero hd₂ hd₁, ?_⟩
    show (circuitToZX c₂).denote * (circuitToZX c₁).denote
        = (d₂ * d₁) • (circuitMatrix1 c₂ * circuitMatrix1 c₁)
    rw [hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- **Phase 2 (as a ZX `equiv`).** When all per-gate phases are `1` — i.e. the
    circuit contains no `H` or `Y` gate — the translation denotes the circuit
    unitary *strictly*. In general it is equal up to a nonzero scalar, which is
    exactly `ZXDiagram.equiv` read at the matrix level: there is a `d ≠ 0` with
    `(circuitToZX c).denote = d • circuitMatrix1 c`. -/
theorem circuitToZX_denote_smul (c : Circuit 1) :
    ∃ d : ℂ, d ≠ 0 ∧ (circuitToZX c).denote = d • circuitMatrix1 c :=
  circuitToZX_denote_equiv c

/-! ## Phase 3 — connecting to the circuit unitary semantics `unitaryDenote`

`unitaryDenote` (`GateUnitarity.lean`) interprets a circuit as a composition of
conjugation channels `ρ ↦ U ρ U†`. For a single-qubit circuit the embedded
unitary `gateEmbedding g` *is* the bare gate matrix `gateMatrix1' g` (no
surrounding identity wires), so `unitaryDenote c = unitaryChannel (circuitUnitary1 c)`
where `(circuitUnitary1 c).val = circuitMatrix1 c`.

Because `≃zx` discards a nonzero scalar, a unit global phase is invisible to the
conjugation channel (`conjugate_smul_unit`), and a scalar relating two unitary
matrices is of unit modulus (`mul_conj_eq_one_of_unitary_smul`), a ZX-equivalence
of single-qubit circuits upgrades to equality of `unitaryDenote`. -/

open CatCrypt.Quantum.UnitaryChannel
open CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Optimization.PhaseInvariance

/-- On a single wire, embedding a 1-qubit gate is the identity on the gate: the
    surrounding-identity factors are trivial. -/
theorem embedGate1_one_eq (i : Fin 1) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    embedGate1 1 i G = G := by
  ext r c
  fin_cases i
  simp [embedGate1]
  fin_cases r <;> fin_cases c <;> simp

/-- For a single-qubit gate, `gateEmbedding` is exactly the 2×2 gate matrix
    `gateMatrix1'`. -/
theorem gateEmbedding_one_eq (g : Gate 1) :
    gateEmbedding g = gateMatrix1' g := by
  cases g with
  | H i => exact embedGate1_one_eq i hadamard
  | X i => exact embedGate1_one_eq i pauliX
  | Y i => exact embedGate1_one_eq i pauliY
  | Z i => exact embedGate1_one_eq i pauliZ
  | T i => exact embedGate1_one_eq i tGate
  | Tdg i => exact embedGate1_one_eq i tDaggerGate
  | S i => exact embedGate1_one_eq i phaseS
  | Rz i θ => exact embedGate1_one_eq i (QCircuit.rzGate θ)
  | RzQ i a => exact embedGate1_one_eq i (QCircuit.rzGate (PiLin.toReal a))
  | CNOT i j =>
      show (if h : i = j then 1 else _) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [dite_eq_left (Subsingleton.elim i j)]
  | CZ i j =>
      show (if h : i = j then 1 else _) = (1 : Matrix (Fin 2) (Fin 2) ℂ)
      rw [dite_eq_left (Subsingleton.elim i j)]

/-- The composite unitary-group element of a single-qubit circuit, mirroring
    `circuitMatrix1` but landing in the unitary group (so it can feed
    `unitaryChannel`). -/
def circuitUnitary1 : Circuit 1 → Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ
  | .empty    => 1
  | .gate g c => circuitUnitary1 c * gateEmbedding_unitaryGroup g
  | .seq c₁ c₂ => circuitUnitary1 c₂ * circuitUnitary1 c₁

/-- The underlying matrix of `circuitUnitary1 c` is `circuitMatrix1 c`. -/
theorem circuitUnitary1_val (c : Circuit 1) :
    ((circuitUnitary1 c : Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) = circuitMatrix1 c := by
  induction c with
  | empty => rfl
  | gate g c ih =>
    show ((circuitUnitary1 c * gateEmbedding_unitaryGroup g :
        Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [UnitaryGroup.mul_val, ih]
    show circuitMatrix1 c * gateEmbedding g = circuitMatrix1 c * gateMatrix1' g
    rw [gateEmbedding_one_eq]
  | seq c₁ c₂ ih₁ ih₂ =>
    show ((circuitUnitary1 c₂ * circuitUnitary1 c₁ :
        Matrix.unitaryGroup (Fin (2 ^ 1)) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [UnitaryGroup.mul_val, ih₁, ih₂]; rfl

/-- **Phase 3 (semantics bridge).** The real unitary semantics of a single-qubit
    circuit is the conjugation channel of `circuitUnitary1 c`. -/
theorem unitaryDenote_eq_unitaryChannel (c : Circuit 1) :
    unitaryDenote c = unitaryChannel (circuitUnitary1 c) := by
  induction c with
  | empty => exact (unitaryChannel_one_eq_qpure).symm
  | gate g c ih =>
    show QComp.qbind (denoteGateU g) (fun _ => unitaryDenote c) = _
    rw [ih]
    show QComp.qbind (unitaryChannel (gateEmbedding_unitaryGroup g))
        (fun _ => unitaryChannel (circuitUnitary1 c)) = _
    rw [unitaryChannel_compose]; rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    show QComp.qbind (unitaryDenote c₁) (fun _ => unitaryDenote c₂) = _
    rw [ih₁, ih₂, unitaryChannel_compose]; rfl

/-! ### Up-to-phase ⇒ equal `unitaryDenote`

The two facts that turn ZX `≃zx` into channel equality: a unit-modulus scalar in
front of a matrix is invisible to `conjugate`, and `unitaryChannel` factors
through `conjugate`. -/

/-- A scalar relating two unitary matrices has modulus one: if `U = s • V` with
    `U` and `V` unitary on a nonempty index type, then `s * conj s = 1`. -/
theorem mul_conj_eq_one_of_unitary_smul {d : ℕ} [NeZero d]
    {U V : Matrix (Fin d) (Fin d) ℂ} (s : ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h : U = s • V) : s * (starRingEnd ℂ) s = 1 := by
  have hU' : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hV' : V * Vᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have key : (1 : Matrix (Fin d) (Fin d) ℂ)
      = (s * (starRingEnd ℂ) s) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    calc (1 : Matrix (Fin d) (Fin d) ℂ) = U * Uᴴ := hU'.symm
      _ = (s • V) * (s • V)ᴴ := by rw [h]
      _ = (s * (starRingEnd ℂ) s) • (V * Vᴴ) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          rfl
      _ = (s * (starRingEnd ℂ) s) • (1 : Matrix (Fin d) (Fin d) ℂ) := by rw [hV']
  have h0 := congrFun (congrFun key (0 : Fin d)) (0 : Fin d)
  simpa only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one]
    using h0.symm

/-- If the underlying matrices of two single-qubit circuits agree up to a scalar
    `c`, their `unitaryDenote`s are equal. The scalar relates two unitary
    matrices, hence has modulus one, hence is invisible to the conjugation
    channel. -/
theorem unitaryDenote_eq_of_matrix_smul (c₁ c₂ : Circuit 1) (c : ℂ)
    (h : circuitMatrix1 c₁ = c • circuitMatrix1 c₂) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  have hc : c * (starRingEnd ℂ) c = 1 := by
    refine mul_conj_eq_one_of_unitary_smul c ?_ ?_ h
    · rw [← circuitUnitary1_val c₁]; exact (circuitUnitary1 c₁).2
    · rw [← circuitUnitary1_val c₂]; exact (circuitUnitary1 c₂).2
  rw [unitaryDenote_eq_unitaryChannel, unitaryDenote_eq_unitaryChannel]
  apply unitaryChannel_eq_of_conjugate
  rw [circuitUnitary1_val, circuitUnitary1_val, h, conjugate_smul_unit c hc]

/-- **Phase 3 (corollary).** ZX equivalence of the translations of two
    single-qubit circuits implies equality of their real unitary channel
    semantics: `circuitToZX c₁ ≃zx circuitToZX c₂` gives
    `unitaryDenote c₁ = unitaryDenote c₂`. This routes the ZX-level
    `ZXOptimize.optimize_correct` (an `≃zx` fact) down to `unitaryDenote`. -/
theorem unitaryDenote_eq_of_circuitToZX_equiv_one (c₁ c₂ : Circuit 1)
    (h : ZXDiagram.equiv (circuitToZX c₁) (circuitToZX c₂)) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  obtain ⟨s, hs, hden⟩ := h
  obtain ⟨d₁, hd₁, h₁⟩ := circuitToZX_denote_equiv c₁
  obtain ⟨d₂, _, h₂⟩ := circuitToZX_denote_equiv c₂
  refine unitaryDenote_eq_of_matrix_smul c₁ c₂ (d₁⁻¹ * (s * d₂)) ?_
  have hkey : d₁ • circuitMatrix1 c₁ = (s * d₂) • circuitMatrix1 c₂ := by
    rw [← h₁, hden, h₂, smul_smul]
  calc circuitMatrix1 c₁ = d₁⁻¹ • (d₁ • circuitMatrix1 c₁) := by
        rw [smul_smul, inv_mul_cancel₀ hd₁, one_smul]
    _ = d₁⁻¹ • ((s * d₂) • circuitMatrix1 c₂) := by rw [hkey]
    _ = (d₁⁻¹ * (s * d₂)) • circuitMatrix1 c₂ := by rw [smul_smul]

/-! ## Phase 4 — two-qubit `CNOT` generator and the tensor lift

The `CNOT(0,1)` generator agrees, up to the nonzero scalar `(√2)⁻¹`, with the
standard 4×4 CNOT matrix `cnot` (`Programs.Qubit`). This reuses the explicit
denotation `ZXBialgebra.cnotGate_denote_eq`. Together with tensor
functoriality (`compose_tensor_distrib`, already in `ZXCalculus`), this is the
two-qubit base case; the *full* `n`-qubit lift for `n ≥ 3` is bounded by the
fact that `embedGateZX` falls back to `wireN n` there (so the translation is
the identity, which `denote` sends to `1` — see `wireN_one_denote` for the
`n = 1` shape; the analogous `wireN_denote` for general `n` is the residual). -/

/-- **Phase 4.** The ZX `CNOT(0,1)` diagram denotes the standard CNOT matrix
    up to the nonzero scalar `(√2)⁻¹`. -/
theorem gateToZX2_CNOT01_denote_equiv :
    ∃ c : ℂ, c ≠ 0 ∧
      (gateToZX2 (.CNOT ⟨0, by omega⟩ ⟨1, by omega⟩)).denote = c • cnot := by
  refine ⟨(↑(Real.sqrt 2) : ℂ)⁻¹, inv_ne_zero sqrt2_ne_zero, ?_⟩
  rw [gateToZX2_CNOT_01]
  -- `cnotGate_denote_eq` gives the same explicit 4×4 matrix as `cnot`.
  rw [cnotGate_denote_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cnot, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- **`cnotZX` explicit denotation.** The named adjacent-CNOT diagram
    (`CircuitToZX.cnotZX`, definitionally `cnotGate`) denotes the standard CNOT
    matrix up to the nonzero scalar `(√2)⁻¹`. -/
theorem cnotZX_denote :
    denote cnotZX = (↑(Real.sqrt 2) : ℂ)⁻¹ • cnot := by
  rw [show cnotZX = cnotGate from CircuitToZX.cnotZX_eq, cnotGate_denote_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cnot, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-! ### Reverse-adjacent CNOT (`swapCnotZX = SWAP ⊚ CNOT ⊚ SWAP`)

`swapCnotZX` is the adjacent CNOT with control on the *higher* wire (qubit 1)
and target on the lower (qubit 0).  Conjugating the standard CNOT by a SWAP
flips the roles of control and target: `SWAP · CNOT · SWAP = cnotReversed`, the
matrix `|00⟩↦|00⟩, |01⟩↦|11⟩, |10⟩↦|10⟩, |11⟩↦|01⟩`. -/

/-- The reverse CNOT `diag`-permutation: control on qubit 1, target on qubit 0.
    `|00⟩↦|00⟩, |01⟩↦|11⟩, |10⟩↦|10⟩, |11⟩↦|01⟩`. -/
def cnotReversed : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0]

/-- Conjugating `cnot` by `swapMatrix` flips control and target. -/
theorem swap_cnot_swap_eq :
    swapMatrix * (cnot * swapMatrix) = cnotReversed := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, cnot, cnotReversed, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_four, Fin.isValue]

/-- **`swapCnotZX` explicit denotation.** The reverse-adjacent CNOT diagram
    `SWAP ⊚ CNOT ⊚ SWAP` denotes the reverse-CNOT matrix `cnotReversed` up to the
    nonzero scalar `(√2)⁻¹`. -/
theorem swapCnotZX_denote :
    denote swapCnotZX = (↑(Real.sqrt 2) : ℂ)⁻¹ • cnotReversed := by
  show denote (.compose (.compose .swap cnotZX) .swap) = _
  -- denote (compose A B) = B.denote * A.denote
  show swapMatrix * (denote cnotZX * swapMatrix) = _
  rw [cnotZX_denote, Matrix.smul_mul, Matrix.mul_smul, swap_cnot_swap_eq]

/-! ### `czZX` denotation (correct CZ via a Hadamard-conjugated CNOT)

`CircuitToZX.czZX = (I ⊗ H) ⊚ CNOT ⊚ (I ⊗ H)`, where `H = hadamardBox`. Since
`(I ⊗ H) · CNOT · (I ⊗ H) = CZ` and the ZX normalisations contribute the
nonzero phase `i/√2`, `czZX` denotes the CZ matrix `diag(1,1,1,-1)` up
to that nonzero scalar.  (The bare `ZXCalculus.czGate` — two phase-0 Z-spiders
with *no* Hadamard edge — instead denotes the parity projector
`|00⟩⟨00| + |11⟩⟨11|`, which is *not* CZ; `czZX` corrects this.) -/

/-- The CZ unitary `diag(1,1,1,-1)` as an explicit 4×4 matrix. -/
def czMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1]

/-- **CZ is control/target symmetric.** Conjugating `czMatrix` by `swapMatrix`
    leaves it unchanged — the formal justification for `embedGateZX_reverse_CZ`
    reusing `czZX` (rather than a swap-conjugated variant) for a reverse-adjacent
    CZ. -/
theorem czMatrix_swap_symmetric :
    swapMatrix * (czMatrix * swapMatrix) = czMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, czMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- `czZX` unfolds to the triple matrix product of its three layers. -/
private theorem czZX_denote_unfold :
    denote czZX =
      tensorMatrix (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (denote hadamardBox) *
        (denote cnotGate *
          tensorMatrix (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) (denote hadamardBox)) := by
  show denote ((ZXDiagram.tensor .wire hadamardBox) ⊚ cnotGate ⊚
        (ZXDiagram.tensor .wire hadamardBox)) = _
  simp only [denote]

/-- The explicit 4×4 form of `I ⊗ H` (`tensorMatrix 1 hadamardMatrix`), scaled
    by `(√2)⁻¹`. -/
private theorem ItensorH_eq :
    @tensorMatrix 1 1 1 1 (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) hadamardMatrix =
      (↑(Real.sqrt 2) : ℂ)⁻¹ •
        (!![1, 1, 0, 0; 1, -1, 0, 0; 0, 0, 1, 1; 0, 0, 1, -1] : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hH00 : hadamardMatrix 0 0 = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  have hH01 : hadamardMatrix 0 1 = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  have hH10 : hadamardMatrix 1 0 = (↑(Real.sqrt 2) : ℂ)⁻¹ := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  have hH11 : hadamardMatrix 1 1 = -((↑(Real.sqrt 2) : ℂ)⁻¹) := by
    simp [hadamardMatrix, Matrix.of_apply, one_div]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensorMatrix_apply, Matrix.of_apply, Matrix.one_apply, Matrix.smul_apply,
          Fin.isValue, hH00, hH01, hH10, hH11]

private theorem cz_concrete_core :
    @tensorMatrix 1 1 1 1 (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) hadamardMatrix *
      ((!![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℂ) *
        @tensorMatrix 1 1 1 1 (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) hadamardMatrix) =
      czMatrix := by
  have hinvsq2 : (↑(Real.sqrt 2) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by rw [sq]; exact ofReal_sqrt2_inv_sq
  rw [ItensorH_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [czMatrix, Matrix.mul_apply, Matrix.of_apply,
          Fin.sum_univ_four, Fin.isValue] <;>
      (try (ring_nf; rw [hinvsq2]; norm_num)))

/-- **`czZX` explicit denotation.** The corrected adjacent-CZ diagram denotes the
    CZ matrix `diag(1,1,1,-1)` up to the nonzero scalar `i/√2`. -/
theorem czZX_denote :
    denote czZX = (Complex.I * (↑(Real.sqrt 2) : ℂ)⁻¹) • czMatrix := by
  rw [czZX_denote_unfold, hadamardBox_denote_eq, cnotGate_denote_eq,
      tensorMatrix_smul_right, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul, cz_concrete_core]
  congr 1
  -- Scalar: ((1+i)/√2) · ((1+i)/√2) · (1/√2) = i/√2.
  rw [div_mul_div_comm, ← sq, ← sq]
  have h2 : ((↑(Real.sqrt 2) : ℂ)) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  rw [h2]
  have hI : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; rw [Complex.I_sq]; ring
  rw [hI]
  field_simp

/-! ### Embedded `n`-qubit denotation

`embedAdjZX n i d` places a 2-qubit diagram `d` at the adjacent wire pair
`(i, i+1)` inside `n` wires.  Its denotation is the Kronecker embedding of `d`'s
matrix between identity blocks, `I_{2^i} ⊗ denote d ⊗ I_{2^(n-i-2)}`. -/

/-- Pushing `denote` through `castZX` is the identity on the underlying matrix
    (the casts only rewrite the wire-count indices, which are equal). -/
theorem denote_castZX {m₁ n₁ m₂ n₂ : ℕ} (d : ZXDiagram m₁ n₁)
    (hm : m₁ = m₂) (hn : n₁ = n₂) :
    (castZX d hm hn).denote = hn ▸ hm ▸ d.denote := by
  subst hm; subst hn; rfl

/-- Casting an identity matrix between equal (power-of-two) dimensions yields the
    identity. -/
private theorem cast_matrix_one {a b : ℕ} (h : a = b) :
    (cast (by rw [h] : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ =
        Matrix (Fin (2 ^ b)) (Fin (2 ^ b)) ℂ) (1 : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ))
      = (1 : Matrix (Fin (2 ^ b)) (Fin (2 ^ b)) ℂ) := by
  subst h; rfl

/-- `denote (wireN k) = 1` for every `k` (identity wires denote the identity). -/
theorem wireN_denote (k : ℕ) :
    (wireN k).denote = (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wireN, denote_castZX]
    have hbody : denote (ZXDiagram.tensor (.wire : ZXDiagram 1 1) (wireN k)) =
        (1 : Matrix (Fin (2 ^ (1 + k))) (Fin (2 ^ (1 + k))) ℂ) := by
      show tensorMatrix (denote (.wire : ZXDiagram 1 1)) (denote (wireN k)) = _
      rw [show denote (.wire : ZXDiagram 1 1) = (1 : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) from rfl,
          ih]
      exact tensorMatrix_one_one
    rw [hbody]
    -- Casting `1` between equal dimensions stays `1`.
    simp only [eqRec_eq_cast, cast_cast]
    exact cast_matrix_one (show (1 : ℕ) + k = k + 1 by omega)

/-- **Embedded CNOT/CZ denotation.** For an adjacent embedding (`i + 2 ≤ n`),
    `embedAdjZX n i d` denotes — heterogeneously, since the wire-count index `n`
    is rearranged to `i + (2 + (n - i - 2))` by the embedding — the Kronecker
    embedding `I_{2^i} ⊗ (denote d ⊗ I_{2^(n-i-2)})`.  The `HEq` form avoids the
    `Eq.rec` motive coming from the `castZX` in `embedAdjZX`'s definition. -/
theorem embedAdjZX_denote {n i : ℕ} (d : ZXDiagram 2 2) (h : i + 2 ≤ n) :
    HEq (embedAdjZX n i d).denote
      (tensorMatrix (1 : Matrix (Fin (2 ^ i)) (Fin (2 ^ i)) ℂ)
        (tensorMatrix d.denote
          (1 : Matrix (Fin (2 ^ (n - i - 2))) (Fin (2 ^ (n - i - 2))) ℂ))) := by
  unfold embedAdjZX
  rw [dite_eq_left h]
  -- `denote` of a `castZX` is heterogeneously the `denote` of the cast body.
  refine HEq.trans (b := denote (ZXDiagram.tensor (wireN i)
      (ZXDiagram.tensor d (wireN (n - i - 2))))) ?_ ?_
  · -- castZX only rewrites the index types; the matrix is heterogeneously equal.
    rw [denote_castZX]
    simp only [eqRec_eq_cast, cast_cast]
    exact cast_heq _ _
  · -- The body's denotation is the tensor of the parts, with the two wireN = 1.
    show HEq (tensorMatrix (denote (wireN i))
        (denote (ZXDiagram.tensor d (wireN (n - i - 2))))) _
    rw [wireN_denote]
    show HEq (tensorMatrix (1 : Matrix (Fin (2 ^ i)) (Fin (2 ^ i)) ℂ)
        (tensorMatrix d.denote (denote (wireN (n - i - 2))))) _
    rw [wireN_denote]

/-- **Embedded swap denotation.** `swapAdjZX n k` (the adjacent transposition of
    wires `k, k+1`, defined as `embedAdjZX n k .swap`) denotes — heterogeneously,
    modulo the wire-count rearrangement `n ↦ k + (2 + (n - k - 2))` — the
    Kronecker embedding of `swapMatrix` between identity blocks,
    `I_{2^k} ⊗ SWAP ⊗ I_{2^(n-k-2)}`. -/
theorem swapAdjZX_denote {n k : ℕ} (h : k + 2 ≤ n) :
    HEq (swapAdjZX n k).denote
      (tensorMatrix (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ)
        (tensorMatrix swapMatrix
          (1 : Matrix (Fin (2 ^ (n - k - 2))) (Fin (2 ^ (n - k - 2))) ℂ))) := by
  have h' := embedAdjZX_denote (n := n) (i := k) .swap h
  rwa [show denote (.swap : ZXDiagram 2 2) = swapMatrix from rfl] at h'

/-- `swapMatrix` is its own inverse (`SWAP² = I`). -/
theorem swapMatrix_mul_self :
    swapMatrix * swapMatrix = (1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- Transport an involution across a heterogeneous matrix equality: if `M` is
    `HEq` to a square matrix `N` of equal dimension with `N * N = 1`, then
    `M * M = 1`. -/
private theorem heq_sq_one {a b : ℕ} {M : Matrix (Fin a) (Fin a) ℂ}
    {N : Matrix (Fin b) (Fin b) ℂ} (hab : a = b)
    (hHEq : HEq M N) (hN : N * N = 1) :
    M * M = (1 : Matrix (Fin a) (Fin a) ℂ) := by
  subst hab
  rw [eq_of_heq hHEq]; exact hN

/-- **`swapAdjZX` is an involution.** Composing the adjacent-swap embedding with
    itself denotes the identity: the embedded `swapMatrix² = I` between identity
    blocks collapses to `I_{2^n}`. -/
theorem swapAdjZX_involutive {n k : ℕ} (h : k + 2 ≤ n) :
    (swapAdjZX n k).denote * (swapAdjZX n k).denote =
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  refine heq_sq_one (b := 2 ^ (k + (2 + (n - k - 2)))) ?_ (swapAdjZX_denote h) ?_
  · congr 1; omega
  · rw [tensorMatrix_mul, tensorMatrix_mul, swapMatrix_mul_self, one_mul,
      one_mul, tensorMatrix_one_one, tensorMatrix_one_one]

/-- **The reverse chain is the inverse routing.** `routeChain n j steps` followed
    by `routeChainRev n j steps` denotes the identity — the cyclic-shift swap
    network and its reverse cancel, because each adjacent swap is an involution.
    Equivalently, `routeChainRev.denote = routeChain.denote⁻¹`. -/
theorem routeChain_routeChainRev_id {n : ℕ} (j steps : ℕ) (h : j + steps + 1 ≤ n) :
    ((routeChain n j steps).compose (routeChainRev n j steps)).denote =
      (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
  induction steps generalizing j with
  | zero =>
    show (routeChainRev n j 0).denote * (routeChain n j 0).denote = 1
    simp only [routeChain, routeChainRev, wireN_denote, mul_one]
  | succ s ih =>
    show ((swapAdjZX n j).denote * (routeChainRev n (j + 1) s).denote) *
         ((routeChain n (j + 1) s).denote * (swapAdjZX n j).denote) = 1
    have hIH : (routeChainRev n (j + 1) s).denote * (routeChain n (j + 1) s).denote
        = 1 := by have h2 := ih (j + 1) (by omega); exact h2
    have hinv : (swapAdjZX n j).denote * (swapAdjZX n j).denote = 1 :=
      swapAdjZX_involutive (by omega)
    rw [mul_assoc, ← mul_assoc (routeChainRev n (j + 1) s).denote, hIH, one_mul,
      hinv]

/-- **`embedFarZX` is a conjugation.** The far-apart embedding denotes
    the adjacent embedding conjugated by the routing permutation,
    `P · (embedAdjZX n c d) · P⁻¹` with `P = routeChain n (c+1) gap` and
    `P⁻¹ = routeChainRev n (c+1) gap`.  Since `P`'s permutation maps the moving
    leg `c+1 ↦ c+1+gap`, this conjugation relabels the adjacent gate onto the far
    pair — the correct semantics for a far-apart two-qubit gate. -/
theorem embedFarZX_denote {n c gap : ℕ} (d : ZXDiagram 2 2) :
    (embedFarZX n c gap d).denote =
      (routeChain n (c + 1) gap).denote * (embedAdjZX n c d).denote
        * (routeChainRev n (c + 1) gap).denote := by
  show (routeChain n (c + 1) gap).denote *
      ((embedAdjZX n c d).denote * (routeChainRev n (c + 1) gap).denote) = _
  rw [← mul_assoc]

/-- Heterogeneous matrix equality from a dimension equality and a cast-indexed
    entrywise equality. -/
private theorem matrix_heq_of_dim {a b : ℕ} (hab : a = b)
    {M : Matrix (Fin a) (Fin a) ℂ} {N : Matrix (Fin b) (Fin b) ℂ}
    (h : ∀ r c : Fin a, M r c = N (Fin.cast hab r) (Fin.cast hab c)) : HEq M N := by
  subst hab
  have : M = N := by ext r c; simpa using h r c
  exact heq_of_eq this

open CatCrypt.Quantum.Optimization.DisjointCommute
open CatCrypt.Quantum.Optimization.MixedCommute

/-- For an adjacent qubit pair `(i, j)` with `j = i + 1`, the two-qubit off-bit
    predicate `Match2` is exactly "agree on the high block (bits `≥ m + 2`) and
    on the low block (bits `< m`)" where `m = n - i - 2`.  The high split is
    written `2 + m` to match the outer Kronecker factor's wire count. -/
private theorem match2_adjacent_iff {n : ℕ} (i j : Fin n) (hj : j.val = i.val + 1)
    (r c : ℕ) :
    Match2 n i j r c ↔
      (r / 2 ^ (2 + (n - i.val - 2)) = c / 2 ^ (2 + (n - i.val - 2)) ∧
        r % 2 ^ (n - i.val - 2) = c % 2 ^ (n - i.val - 2)) := by
  have hpi : pos n i = n - i.val - 2 + 1 := by simp only [pos]; omega
  have hpj : pos n j = n - i.val - 2 := by simp only [pos]; omega
  rw [div_eq_iff_testBit, mod_eq_iff_testBit]
  constructor
  · intro h
    exact ⟨fun p hp => h p (by omega) (by omega), fun p hp => h p (by omega) (by omega)⟩
  · rintro ⟨hhi, hlo⟩ p hpi' hpj'
    rw [hpi] at hpi'; rw [hpj] at hpj'
    rcases lt_trichotomy p (n - i.val - 2) with h | h | h
    · exact hlo p h
    · exact absurd h hpj'
    · exact hhi p (by omega)

/-- For an adjacent pair `(i, j)` with `j = i + 1`, the `idx4` two-bit subindex
    is the middle Kronecker block index `(v % 2 ^ (2 + m)) / 2 ^ m`. -/
private theorem idx4_adjacent {n : ℕ} (i j : Fin n) (hj : j.val = i.val + 1)
    (v : ℕ) :
    (idx4 n i j v).val = (v % 2 ^ (2 + (n - i.val - 2))) / 2 ^ (n - i.val - 2) := by
  have hpi : pos n i = n - i.val - 2 + 1 := by simp only [pos]; omega
  have hpj : pos n j = n - i.val - 2 := by simp only [pos]; omega
  simp only [idx4, gbit_val, hpi, hpj]
  rw [show (2 : ℕ) ^ (2 + (n - i.val - 2)) = 2 ^ (n - i.val - 2) * 4 by rw [pow_add]; ring,
      Nat.mod_mul_right_div_self, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- Reducing a nested truncation `(v % 2 ^ (2 + m)) % 2 ^ m = v % 2 ^ m`. -/
private theorem mod_pow_mod_pow {v m : ℕ} :
    (v % 2 ^ (2 + m)) % 2 ^ m = v % 2 ^ m :=
  Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

/-- Core entrywise identity: `embedGate2 n i j d` is — heterogeneously, after the
    wire-count rearrangement `n ↦ i + (2 + (n - i - 2))` — the Kronecker embedding
    `I_{2^i} ⊗ (d ⊗ I_{2^(n-i-2)})`, for the adjacent pair `j = i + 1`. -/
private theorem embedGate2_heq_tensor {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (hj : j.val = i.val + 1) (d : ZXDiagram 2 2) :
    HEq (embedGate2 n i j d.denote hij)
      (tensorMatrix (1 : Matrix (Fin (2 ^ i.val)) (Fin (2 ^ i.val)) ℂ)
        (tensorMatrix d.denote
          (1 : Matrix (Fin (2 ^ (n - i.val - 2))) (Fin (2 ^ (n - i.val - 2))) ℂ))) := by
  have hjn := j.isLt
  refine matrix_heq_of_dim (congrArg (2 ^ ·) (show n = i.val + (2 + (n - i.val - 2)) by omega)) ?_
  intro r c
  rw [embedGate2_apply hij]
  simp only [tensorMatrix_apply, Fin.val_cast, Matrix.one_apply, Fin.mk.injEq,
    mod_pow_mod_pow]
  -- Rewrite the high/low block predicates and the middle index into `Match2`/`idx4`.
  by_cases hM : Match2 n i j r.val c.val
  · rw [ite_eq_left hM]
    obtain ⟨hhi, hlo⟩ := (match2_adjacent_iff i j hj r.val c.val).mp hM
    rw [ite_eq_left hhi, ite_eq_left hlo, one_mul, mul_one]
    congr 1 <;> (apply Fin.ext; rw [idx4_adjacent i j hj])
  · rw [ite_eq_right hM]
    by_cases hhi : r.val / 2 ^ (2 + (n - i.val - 2)) = c.val / 2 ^ (2 + (n - i.val - 2))
    · -- high block agrees, so the low block must disagree
      have hlo : r.val % 2 ^ (n - i.val - 2) ≠ c.val % 2 ^ (n - i.val - 2) := fun hlo =>
        hM ((match2_adjacent_iff i j hj r.val c.val).mpr ⟨hhi, hlo⟩)
      rw [ite_eq_right hlo, mul_zero, mul_zero]
    · rw [ite_eq_right hhi, zero_mul]

/-- **The adjacent ZX embedding denotes the embedded two-qubit gate.** For an
    adjacent qubit pair `(i, j)` with `j = i + 1`, the denotation of the ZX-level
    adjacent embedding `embedAdjZX n i d` equals the matrix-level two-qubit gate
    embedding `embedGate2 n i j d.denote` — bridging the ZX semantics to the
    circuit unitary semantics for adjacent two-qubit gates. -/
theorem embedAdjZX_eq_embedGate2 {n : ℕ} (i j : Fin n) (d : ZXDiagram 2 2)
    (hj : j.val = i.val + 1) :
    (embedAdjZX n i.val d).denote = embedGate2 n i j d.denote (by rintro rfl; omega) := by
  have hjn := j.isLt
  have h : i.val + 2 ≤ n := by omega
  exact eq_of_heq ((embedAdjZX_denote d h).trans
    (embedGate2_heq_tensor i j (by rintro rfl; omega) hj d).symm)

/-- Two-qubit single-gate embedding equals the two-qubit gate translation:
    `embedGateZX (g : Gate 2) = gateToZX2 g` (definitional), recorded for the
    tensor-lift assembly. -/
theorem embedGateZX_two (g : Gate 2) : embedGateZX g = gateToZX2 g := rfl

/-! ### `embedGateZX` wires the embedded CNOT/CZ for adjacent qubits

For `n = m + 3` wires and an *adjacent* CNOT/CZ (`t = c + 1`), `embedGateZX`
selects `embedAdjZX … cnotZX`/`czZX` — the translation — rather than the
identity fallback.  These lemmas expose the reduction, so the `embedAdjZX_denote`
/`cnotZX_denote` / `czZX_denote` chain applies to the wired-in result. -/

/-- For `n = m + 3` and an adjacent CNOT (`t = c + 1`), `embedGateZX` is the
    embedded CNOT. -/
theorem embedGateZX_adjacent_CNOT {m : ℕ} (c t : Fin (m + 3)) (hadj : t.val = c.val + 1) :
    embedGateZX (.CNOT c t) = embedAdjZX (m + 3) c.val cnotZX := by
  simp only [embedGateZX, ite_eq_left hadj]

/-- For `n = m + 3` and an adjacent CZ (`t = c + 1`), `embedGateZX` is the
    embedded CZ. -/
theorem embedGateZX_adjacent_CZ {m : ℕ} (c t : Fin (m + 3)) (hadj : t.val = c.val + 1) :
    embedGateZX (.CZ c t) = embedAdjZX (m + 3) c.val czZX := by
  simp only [embedGateZX, ite_eq_left hadj]

/-- **Wired-in embedded CNOT denotation.** Composing the previous facts: for an
    adjacent CNOT on `m + 3` wires, the gate `embedGateZX` actually produces
    denotes (heterogeneously, modulo the wire-count rearrangement) the Kronecker
    embedding of the standard CNOT matrix between identity blocks. -/
theorem embedGateZX_adjacent_CNOT_denote {m : ℕ} (c t : Fin (m + 3))
    (hadj : t.val = c.val + 1) (hrange : c.val + 2 ≤ m + 3) :
    HEq (embedGateZX (.CNOT c t)).denote
      (@tensorMatrix c.val c.val (2 + (m + 3 - c.val - 2)) (2 + (m + 3 - c.val - 2))
        (1 : Matrix (Fin (2 ^ c.val)) (Fin (2 ^ c.val)) ℂ)
        (@tensorMatrix 2 2 (m + 3 - c.val - 2) (m + 3 - c.val - 2)
          ((↑(Real.sqrt 2) : ℂ)⁻¹ • cnot)
          (1 : Matrix (Fin (2 ^ (m + 3 - c.val - 2))) (Fin (2 ^ (m + 3 - c.val - 2))) ℂ))) := by
  rw [embedGateZX_adjacent_CNOT c t hadj]
  have h := embedAdjZX_denote (n := m + 3) (i := c.val) cnotZX hrange
  rw [cnotZX_denote] at h
  exact h

/-! ### Wired-in reverse-adjacent and far-apart branches

`embedGateZX` now routes the remaining two-qubit cases (control above target,
and `|c - t| ≥ 2`) through `swapCnotZX` / `embedFarZX` instead of the `wireN`
identity stub.  These reduction lemmas expose which branch fires, and the
denotation lemmas push `swapCnotZX_denote` / `embedFarZX_denote` through. -/

/-- For a *reverse-adjacent* CNOT (`c = t + 1`), `embedGateZX` selects the
    swap-conjugated CNOT embedded at the lower wire `t`. -/
theorem embedGateZX_reverse_CNOT {m : ℕ} (c t : Fin (m + 3)) (hrev : c.val = t.val + 1) :
    embedGateZX (.CNOT c t) = embedAdjZX (m + 3) t.val swapCnotZX := by
  have h1 : ¬ (t.val = c.val + 1) := by omega
  simp only [embedGateZX, ite_eq_right h1, ite_eq_left hrev]

/-- For a *far-apart* CNOT (`c + 1 < t`), `embedGateZX` selects the swap-network
    routing `embedFarZX`. -/
theorem embedGateZX_far_CNOT {m : ℕ} (c t : Fin (m + 3)) (hfar : c.val + 1 < t.val) :
    embedGateZX (.CNOT c t) = embedFarZX (m + 3) c.val (t.val - c.val - 1) cnotZX := by
  have h1 : ¬ (t.val = c.val + 1) := by omega
  have h2 : ¬ (c.val = t.val + 1) := by omega
  simp only [embedGateZX, ite_eq_right h1, ite_eq_right h2, ite_eq_left hfar]

/-- For a *reverse-adjacent* CZ (`c = t + 1`), `embedGateZX` reuses the symmetric
    `czZX` embedded at the lower wire `t` (CZ is control/target invariant). -/
theorem embedGateZX_reverse_CZ {m : ℕ} (c t : Fin (m + 3)) (hrev : c.val = t.val + 1) :
    embedGateZX (.CZ c t) = embedAdjZX (m + 3) t.val czZX := by
  have h1 : ¬ (t.val = c.val + 1) := by omega
  simp only [embedGateZX, ite_eq_right h1, ite_eq_left hrev]

/-- For a *far-apart* CZ with control below target (`c + 1 < t`). -/
theorem embedGateZX_far_CZ_lo {m : ℕ} (c t : Fin (m + 3)) (hfar : c.val + 1 < t.val) :
    embedGateZX (.CZ c t) = embedFarZX (m + 3) c.val (t.val - c.val - 1) czZX := by
  have h1 : ¬ (t.val = c.val + 1) := by omega
  have h2 : ¬ (c.val = t.val + 1) := by omega
  simp only [embedGateZX, ite_eq_right h1, ite_eq_right h2, ite_eq_left hfar]

/-- For a *far-apart* CZ with control above target (`t + 1 < c`). -/
theorem embedGateZX_far_CZ_hi {m : ℕ} (c t : Fin (m + 3)) (hfar : t.val + 1 < c.val) :
    embedGateZX (.CZ c t) = embedFarZX (m + 3) t.val (c.val - t.val - 1) czZX := by
  have h1 : ¬ (t.val = c.val + 1) := by omega
  have h2 : ¬ (c.val = t.val + 1) := by omega
  have h3 : ¬ (c.val + 1 < t.val) := by omega
  simp only [embedGateZX, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hfar]

/-- **Wired-in reverse-adjacent CNOT denotation.** The control-above-target CNOT
    denotes (heterogeneously) the Kronecker embedding of the reverse-CNOT matrix
    `cnotReversed` (up to `(√2)⁻¹`) between identity blocks at the lower wire. -/
theorem embedGateZX_reverse_CNOT_denote {m : ℕ} (c t : Fin (m + 3))
    (hrev : c.val = t.val + 1) (hrange : t.val + 2 ≤ m + 3) :
    HEq (embedGateZX (.CNOT c t)).denote
      (@tensorMatrix t.val t.val (2 + (m + 3 - t.val - 2)) (2 + (m + 3 - t.val - 2))
        (1 : Matrix (Fin (2 ^ t.val)) (Fin (2 ^ t.val)) ℂ)
        (@tensorMatrix 2 2 (m + 3 - t.val - 2) (m + 3 - t.val - 2)
          ((↑(Real.sqrt 2) : ℂ)⁻¹ • cnotReversed)
          (1 : Matrix (Fin (2 ^ (m + 3 - t.val - 2))) (Fin (2 ^ (m + 3 - t.val - 2))) ℂ))) := by
  rw [embedGateZX_reverse_CNOT c t hrev]
  have h := embedAdjZX_denote (n := m + 3) (i := t.val) swapCnotZX hrange
  rw [swapCnotZX_denote] at h
  exact h

/-- **Wired-in far-apart CNOT denotation.** The far CNOT denotes the adjacent-CNOT
    embedding conjugated by the routing permutation `P = routeChain` — a
    similarity transform (`P · E · P⁻¹`), the correct far-apart semantics. -/
theorem embedGateZX_far_CNOT_denote {m : ℕ} (c t : Fin (m + 3))
    (hfar : c.val + 1 < t.val) :
    (embedGateZX (.CNOT c t)).denote =
      (routeChain (m + 3) (c.val + 1) (t.val - c.val - 1)).denote
        * (embedAdjZX (m + 3) c.val cnotZX).denote
        * (routeChainRev (m + 3) (c.val + 1) (t.val - c.val - 1)).denote := by
  rw [embedGateZX_far_CNOT c t hfar, embedFarZX_denote]

/-- **Wired-in far-apart CZ denotation (control below target).** -/
theorem embedGateZX_far_CZ_lo_denote {m : ℕ} (c t : Fin (m + 3))
    (hfar : c.val + 1 < t.val) :
    (embedGateZX (.CZ c t)).denote =
      (routeChain (m + 3) (c.val + 1) (t.val - c.val - 1)).denote
        * (embedAdjZX (m + 3) c.val czZX).denote
        * (routeChainRev (m + 3) (c.val + 1) (t.val - c.val - 1)).denote := by
  rw [embedGateZX_far_CZ_lo c t hfar, embedFarZX_denote]

/-- The two-qubit tensor lift is available through `compose_tensor_distrib`
    (bifunctoriality of `⊗ᵈ` over `⊚`), already proven in `ZXCalculus`: a layer
    of two single-qubit gates side by side denotes the Kronecker product of the
    two generators, hence agrees with the embedded circuit unitary up to the
    product of the two (nonzero) per-gate scalars. We expose the structural law
    here as the entry point for the `n`-qubit extension. -/
theorem tensor_generators_equiv
    {m₁ n₁ m₂ n₂ : ℕ}
    {A A' : ZXDiagram m₁ n₁} {B B' : ZXDiagram m₂ n₂}
    (hA : A ≃zx A') (hB : B ≃zx B') :
    (A ⊗ᵈ B) ≃zx (A' ⊗ᵈ B') :=
  tensor_congr hA hB

/-! ## Phase 2 (n-qubit) — functorial assembly of the whole circuit

The single-qubit `circuitToZX_denote_equiv` assembles a circuit's ZX denotation
from per-gate generators.  The same functoriality holds for any `n`: `denote`
turns sequential composition into matrix multiplication, so the translation of an
`n`-wire circuit denotes the right-to-left product of its per-gate embeddings.

For `n ≥ 3` the per-gate factor `(embedGateZX g).denote` is the embedded gate
matrix of the covered two-qubit set (adjacent / reverse-adjacent / far-apart CNOT
and CZ — see the `embedGateZX_*_denote` lemmas above), not the `wireN` identity,
so the assembly constrains multi-qubit circuits. -/

/-- The `n`-qubit composite denotation of a translated circuit, assembled
    functorially from the per-gate embeddings, in the order `denote` multiplies
    them (`gate g c` contributes `circuitMatrixN c * (embedGateZX g).denote`). -/
def circuitMatrixN {n : ℕ} : Circuit n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | .empty     => 1
  | .gate g c  => circuitMatrixN c * (embedGateZX g).denote
  | .seq c₁ c₂ => circuitMatrixN c₂ * circuitMatrixN c₁

/-- **n-qubit functorial assembly.** For *any* circuit on `n` wires, the ZX
    translation `circuitToZX c` denotes the right-to-left product of the per-gate
    embeddings `circuitMatrixN c`.  This is the `n`-qubit generalisation of the
    single-qubit `circuitToZX_denote_equiv` assembly; each factor is a
    embedded gate matrix for the covered gate set (via `embedGateZX_*_denote`).

    What remains to reach a full `(circuitToZX c).denote ≃ circuitUnitary c`
    statement is purely the *per-gate identification* of each far-apart factor
    `routeChainRev.denote · E · routeChain.denote` (`embedFarZX_denote`) with the
    standard far-apart gate unitary — i.e. the swap-permutation relabeling theory;
    the assembly itself is complete. -/
theorem circuitToZX_denote_factor {n : ℕ} (c : Circuit n) :
    (circuitToZX c).denote = circuitMatrixN c := by
  induction c with
  | empty => simp only [circuitToZX, circuitMatrixN, wireN_denote]
  | gate g c ih =>
    show (circuitToZX c).denote * (embedGateZX g).denote
        = circuitMatrixN c * (embedGateZX g).denote
    rw [ih]
  | seq c₁ c₂ ih₁ ih₂ =>
    show (circuitToZX c₂).denote * (circuitToZX c₁).denote
        = circuitMatrixN c₂ * circuitMatrixN c₁
    rw [ih₁, ih₂]

/-- The per-gate factor for an adjacent CNOT is exactly its embedding
    `(embedGateZX (.CNOT c t)).denote` — a concrete witness that `circuitMatrixN`
    carries gate matrices (not `wireN` stubs) on multi-qubit circuits;
    its closed form is `embedGateZX_adjacent_CNOT_denote`. -/
theorem circuitMatrixN_gate {n : ℕ} (g : Gate n) (rest : Circuit n) :
    circuitMatrixN (.gate g rest) = circuitMatrixN rest * (embedGateZX g).denote :=
  rfl

/-! ## Phase 3 (n-qubit) — per-gate bridge to the real `gateEmbedding`

By `embedAdjZX_eq_embedGate2`, the ZX denotation of an adjacent two-qubit gate
equals — up to the ZX scalar — the `gateEmbedding` used by the circuit-unitary
semantics (`unitaryDenote`).  The per-gate factors of `circuitMatrixN` are
therefore the real gate unitaries up to a nonzero scalar. -/

/-- The ZX `czMatrix` (`diag(1,1,1,-1)`) is the real `QCircuit.czGate`. -/
theorem czMatrix_eq_czGate : czMatrix = QCircuit.czGate := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **Adjacent CNOT bridges to the real semantics.** The ZX translation of an
    adjacent CNOT denotes `(√2)⁻¹` times the `gateEmbedding (.CNOT c t)`
    used by `unitaryDenote`. -/
theorem embedGateZX_adjacent_CNOT_gateEmbedding {m : ℕ} (c t : Fin (m + 3))
    (hadj : t.val = c.val + 1) :
    (embedGateZX (.CNOT c t)).denote
      = (↑(Real.sqrt 2) : ℂ)⁻¹ • gateEmbedding (.CNOT c t) := by
  have hne : c ≠ t := by rintro rfl; omega
  rw [embedGateZX_adjacent_CNOT c t hadj, embedAdjZX_eq_embedGate2 c t cnotZX hadj,
    cnotZX_denote, embedGate2_smul]
  congr 1
  simp only [gateEmbedding, dite_eq_right hne]

/-- **Adjacent CZ bridges to the real semantics.** The ZX translation of an
    adjacent CZ denotes `(i·(√2)⁻¹)` times the `gateEmbedding (.CZ c t)`. -/
theorem embedGateZX_adjacent_CZ_gateEmbedding {m : ℕ} (c t : Fin (m + 3))
    (hadj : t.val = c.val + 1) :
    (embedGateZX (.CZ c t)).denote
      = (Complex.I * (↑(Real.sqrt 2) : ℂ)⁻¹) • gateEmbedding (.CZ c t) := by
  have hne : c ≠ t := by rintro rfl; omega
  rw [embedGateZX_adjacent_CZ c t hadj, embedAdjZX_eq_embedGate2 c t czZX hadj,
    czZX_denote, czMatrix_eq_czGate, embedGate2_smul]
  congr 1
  simp only [gateEmbedding, dite_eq_right hne]

open CatCrypt.Quantum.Optimization.SwapConj

/-- `swap · cnotReversed · swap = cnot`: undoing the role-swap turns the
    reverse-CNOT 4×4 back into the standard CNOT. -/
theorem swap_cnotReversed_swap :
    Programs.Qubit.swap * cnotReversed * Programs.Qubit.swap = Programs.Qubit.cnot := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Programs.Qubit.swap, Programs.Qubit.cnot, cnotReversed, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.of_apply]

/-- `swap · czGate · swap = czGate`: CZ is invariant under the role-swap. -/
theorem swap_czGate_swap :
    Programs.Qubit.swap * QCircuit.czGate * Programs.Qubit.swap = QCircuit.czGate := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Programs.Qubit.swap, QCircuit.czGate, Matrix.mul_apply,
      Fin.sum_univ_four, Matrix.of_apply]

/-- **Reverse-adjacent CNOT bridges to the real semantics.** Control-above-target
    CNOT (`c = t + 1`) denotes `(√2)⁻¹` times the `gateEmbedding`. The
    role-swap (`embedGate2_swap_pair`) maps the embedded `cnotReversed` at `(t,c)`
    back to the standard `cnot` at `(c,t)`. -/
theorem embedGateZX_reverse_CNOT_gateEmbedding {m : ℕ} (c t : Fin (m + 3))
    (hrev : c.val = t.val + 1) :
    (embedGateZX (.CNOT c t)).denote
      = (↑(Real.sqrt 2) : ℂ)⁻¹ • gateEmbedding (.CNOT c t) := by
  have hne : c ≠ t := by rintro rfl; omega
  rw [embedGateZX_reverse_CNOT c t hrev, embedAdjZX_eq_embedGate2 t c swapCnotZX hrev,
    swapCnotZX_denote, embedGate2_smul]
  congr 1
  rw [embedGate2_swap_pair hne cnotReversed, swap_cnotReversed_swap]
  simp only [gateEmbedding, dite_eq_right hne]

/-- **Reverse-adjacent CZ bridges to the real semantics.** Control-above-target
    CZ (`c = t + 1`) denotes `(i·(√2)⁻¹)` times the `gateEmbedding`; CZ is
    role-swap invariant. -/
theorem embedGateZX_reverse_CZ_gateEmbedding {m : ℕ} (c t : Fin (m + 3))
    (hrev : c.val = t.val + 1) :
    (embedGateZX (.CZ c t)).denote
      = (Complex.I * (↑(Real.sqrt 2) : ℂ)⁻¹) • gateEmbedding (.CZ c t) := by
  have hne : c ≠ t := by rintro rfl; omega
  rw [embedGateZX_reverse_CZ c t hrev, embedAdjZX_eq_embedGate2 t c czZX hrev,
    czZX_denote, czMatrix_eq_czGate, embedGate2_smul]
  congr 1
  rw [embedGate2_swap_pair hne QCircuit.czGate, swap_czGate_swap]
  simp only [gateEmbedding, dite_eq_right hne]

open CatCrypt.Quantum.Optimization.RoutingPerm

/-- The 4×4 `swapMatrix` is the `Programs.Qubit.swap` gate. -/
theorem swapMatrix_eq_qubitSwap :
    (swapMatrix : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ) = Programs.Qubit.swap := rfl

/-- The adjacent-swap embedding `swapAdjZX n k` denotes the qubit-permutation
    matrix of the position transposition `swapBitPerm k k1` (for `k1 = k + 1`). -/
theorem swapAdjZX_qubitPermUnitary {n : ℕ} (k k1 : Fin n) (hk1 : k1.val = k.val + 1) :
    (swapAdjZX n k.val).denote = (qubitPermUnitary (swapBitPerm k k1)).val := by
  have hne : k ≠ k1 := by rintro rfl; omega
  rw [show swapAdjZX n k.val = embedAdjZX n k.val .swap from rfl,
    embedAdjZX_eq_embedGate2 k k1 .swap hk1,
    show (.swap : ZXDiagram 2 2).denote = swapMatrix from rfl, swapMatrix_eq_qubitSwap,
    embedGate2_swap_eq_perm hne]

/-- **Single-swap relabel.** Conjugating the adjacent embedding of a two-qubit
    gate `embedGate2 n a ⟨j⟩ G` by the adjacent swap `swapAdjZX n j` moves the
    moving leg from `j` to `j+1` (the control leg `a < j` is untouched). -/
private theorem single_swap_relabel {n : ℕ} (a : Fin n) (G : Matrix (Fin 4) (Fin 4) ℂ)
    (j : ℕ) (hj1 : j + 1 < n) (haj : a.val < j) :
    (swapAdjZX n j).denote
      * embedGate2 n a ⟨j, by omega⟩ G (by apply Fin.ne_of_val_ne; simp; omega)
      * (swapAdjZX n j).denote
      = embedGate2 n a ⟨j + 1, by omega⟩ G (by apply Fin.ne_of_val_ne; simp; omega) := by
  set jF : Fin n := ⟨j, by omega⟩ with hjF
  set j1F : Fin n := ⟨j + 1, hj1⟩ with hj1F
  have hjj1 : j1F.val = jF.val + 1 := by simp [hjF, hj1F]
  have hsa : Equiv.swap jF j1F a = a := by
    apply Equiv.swap_apply_of_ne_of_ne <;> (apply Fin.ne_of_val_ne; simp [hjF, hj1F]; omega)
  have hsj : Equiv.swap jF j1F jF = j1F := Equiv.swap_apply_left _ _
  have hswapden : (swapAdjZX n j).denote = (qubitPermUnitary (swapBitPerm jF j1F)).val := by
    have := swapAdjZX_qubitPermUnitary jF j1F hjj1
    simpa [hjF] using this
  have hinv : (swapBitPerm jF j1F)⁻¹ = swapBitPerm jF j1F := by
    rw [← swapBitPerm_symm jF j1F]; rfl
  have hrel := embedGate2_relabel jF j1F G (i := a) (j := jF)
    (by apply Fin.ne_of_val_ne; simp [hjF]; omega)
    (by rw [hsa, hsj]; apply Fin.ne_of_val_ne; simp [hj1F]; omega)
  rw [hinv] at hrel
  rw [hswapden, ← hrel]
  congr 1

/-- **Routing conjugation moves the moving leg.** Conjugating the adjacent
    embedding `embedGate2 n a ⟨j⟩ G` (control `a < j`) by the routing permutation
    `routeChain n j gap` (and its reverse) relabels the moving leg from `j` to
    `j + gap`, giving the far-apart embedding `embedGate2 n a ⟨j + gap⟩ G`. -/
private theorem routeChain_conj_embedGate2 {n : ℕ} (a : Fin n) (G : Matrix (Fin 4) (Fin 4) ℂ) :
    ∀ (j gap : ℕ) (hjg : j + gap < n) (haj : a.val < j),
      (routeChain n j gap).denote
        * embedGate2 n a ⟨j, by omega⟩ G (by apply Fin.ne_of_val_ne; simp; omega)
        * (routeChainRev n j gap).denote
        = embedGate2 n a ⟨j + gap, hjg⟩ G (by apply Fin.ne_of_val_ne; simp; omega) := by
  intro j gap
  induction gap generalizing j with
  | zero =>
    intro hjg haj
    simp only [routeChain, routeChainRev, wireN_denote, mul_one, one_mul]
    congr 1
  | succ s ih =>
    intro hjg haj
    have hstep : (routeChain n j (s + 1)).denote
        = (routeChain n (j + 1) s).denote * (swapAdjZX n j).denote := rfl
    have hstepr : (routeChainRev n j (s + 1)).denote
        = (swapAdjZX n j).denote * (routeChainRev n (j + 1) s).denote := rfl
    have hssr := single_swap_relabel a G j (by omega) haj
    have hih := ih (j + 1) (by omega) (by omega)
    -- The inductive hypothesis lands at index `(j+1)+s`; the goal is at `j+(s+1)`.
    have hidx : ((⟨(j + 1) + s, by omega⟩ : Fin n)) = (⟨j + (s + 1), hjg⟩ : Fin n) := by
      simp only [Fin.mk.injEq]; omega
    rw [hstep, hstepr]
    -- regroup `((RC * S) * E) * (S * RCR)` into `RC * (S * E * S) * RCR`
    rw [show (routeChain n (j + 1) s).denote * (swapAdjZX n j).denote
            * embedGate2 n a ⟨j, by omega⟩ G (by apply Fin.ne_of_val_ne; simp; omega)
            * ((swapAdjZX n j).denote * (routeChainRev n (j + 1) s).denote)
          = (routeChain n (j + 1) s).denote
            * ((swapAdjZX n j).denote
                * embedGate2 n a ⟨j, by omega⟩ G (by apply Fin.ne_of_val_ne; simp; omega)
                * (swapAdjZX n j).denote)
            * (routeChainRev n (j + 1) s).denote from by
        simp only [Matrix.mul_assoc]]
    rw [hssr, hih]
    congr 1

/-- **Far-apart CNOT bridges to the real semantics.** A CNOT with control below
    target and at least one wire between them (`c.val + 1 < t.val`) denotes
    `(√2)⁻¹` times the `gateEmbedding (.CNOT c t)`: the routing network
    conjugates the adjacent embedding onto the far pair. -/
theorem embedGateZX_far_CNOT_gateEmbedding {m : ℕ} (c t : Fin (m + 3)) (hfar : c.val + 1 < t.val) :
    (embedGateZX (.CNOT c t)).denote = (↑(Real.sqrt 2) : ℂ)⁻¹ • gateEmbedding (.CNOT c t) := by
  have hne : c ≠ t := by rintro rfl; omega
  have hct : (c.val + 1) + (t.val - c.val - 1) < m + 3 := by omega
  have hadj : (⟨c.val + 1, by omega⟩ : Fin (m + 3)).val = c.val + 1 := rfl
  rw [embedGateZX_far_CNOT_denote c t hfar,
    embedAdjZX_eq_embedGate2 c ⟨c.val + 1, by omega⟩ cnotZX hadj,
    cnotZX_denote, embedGate2_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hconj := routeChain_conj_embedGate2 c cnot (c.val + 1) (t.val - c.val - 1) hct
    (by simp)
  rw [hconj]
  simp only [gateEmbedding, dite_eq_right hne]
  congr 1
  apply Fin.ext
  show c.val + 1 + (t.val - c.val - 1) = t.val
  omega

/-- **Far-apart CZ bridges to the real semantics (control below target).** A CZ
    with control below target and at least one wire between them
    (`c.val + 1 < t.val`) denotes `(i·(√2)⁻¹)` times the
    `gateEmbedding (.CZ c t)`. -/
theorem embedGateZX_far_CZ_lo_gateEmbedding {m : ℕ} (c t : Fin (m + 3))
    (hfar : c.val + 1 < t.val) :
    (embedGateZX (.CZ c t)).denote
      = (Complex.I * (↑(Real.sqrt 2) : ℂ)⁻¹) • gateEmbedding (.CZ c t) := by
  have hne : c ≠ t := by rintro rfl; omega
  have hct : (c.val + 1) + (t.val - c.val - 1) < m + 3 := by omega
  have hadj : (⟨c.val + 1, by omega⟩ : Fin (m + 3)).val = c.val + 1 := rfl
  rw [embedGateZX_far_CZ_lo_denote c t hfar,
    embedAdjZX_eq_embedGate2 c ⟨c.val + 1, by omega⟩ czZX hadj,
    czZX_denote, czMatrix_eq_czGate, embedGate2_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hconj := routeChain_conj_embedGate2 c QCircuit.czGate (c.val + 1) (t.val - c.val - 1) hct
    (by simp)
  rw [hconj]
  simp only [gateEmbedding, dite_eq_right hne]
  congr 1
  apply Fin.ext
  show c.val + 1 + (t.val - c.val - 1) = t.val
  omega

/-! ## Phase 4 (single-qubit) — the bridge `embedSingleZX → embedGate1`

The single-qubit analogue of `embedAdjZX_eq_embedGate2`.  `embedSingleZX n i d`
places a 1-qubit diagram `d` at wire `i`, denoting the Kronecker embedding
`I_{2^i} ⊗ (d ⊗ I_{2^(n-i-1)})`.  This equals the matrix-level single-qubit gate
embedding `embedGate1 n i d.denote`. -/

/-- **Embedded single-qubit denotation.** `embedSingleZX n i d` denotes —
    heterogeneously, modulo the wire-count rearrangement `n ↦ i + (1 + (n-i-1))`
    — the Kronecker embedding `I_{2^i} ⊗ (denote d ⊗ I_{2^(n-i-1)})`. -/
theorem embedSingleZX_denote {n i : ℕ} (d : ZXDiagram 1 1) (h : i + 1 ≤ n) :
    HEq (embedSingleZX n i d).denote
      (tensorMatrix (1 : Matrix (Fin (2 ^ i)) (Fin (2 ^ i)) ℂ)
        (tensorMatrix d.denote
          (1 : Matrix (Fin (2 ^ (n - i - 1))) (Fin (2 ^ (n - i - 1))) ℂ))) := by
  unfold embedSingleZX
  rw [dite_eq_left h]
  refine HEq.trans (b := denote (ZXDiagram.tensor (wireN i)
      (ZXDiagram.tensor d (wireN (n - i - 1))))) ?_ ?_
  · rw [denote_castZX]
    simp only [eqRec_eq_cast, cast_cast]
    exact cast_heq _ _
  · show HEq (tensorMatrix (denote (wireN i))
        (denote (ZXDiagram.tensor d (wireN (n - i - 1))))) _
    rw [wireN_denote]
    show HEq (tensorMatrix (1 : Matrix (Fin (2 ^ i)) (Fin (2 ^ i)) ℂ)
        (tensorMatrix d.denote (denote (wireN (n - i - 1))))) _
    rw [wireN_denote]

/-- For a single qubit `i`, the gate bit `gbit n i v` is the middle 1-bit
    Kronecker block index `(v % 2 ^ (pos n i + 1)) / 2 ^ pos n i`. -/
private theorem gbit_adjacent {n : ℕ} (i : Fin n) (v : ℕ) :
    (gbit n i v).val = (v % 2 ^ (pos n i + 1)) / 2 ^ pos n i := by
  rw [gbit_val, pow_succ, Nat.mod_mul_right_div_self]

/-- Reducing a nested truncation `(v % 2 ^ (m + 1)) % 2 ^ m = v % 2 ^ m`. -/
private theorem mod_pow_succ_mod_pow {v m : ℕ} :
    (v % 2 ^ (m + 1)) % 2 ^ m = v % 2 ^ m :=
  Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

/-- Core entrywise identity: `embedGate1 n i d` is — heterogeneously, after the
    wire-count rearrangement `n ↦ i + (1 + (n - i - 1))` — the Kronecker embedding
    `I_{2^i} ⊗ (d ⊗ I_{2^(n-i-1)})`. -/
private theorem embedGate1_heq_tensor {n : ℕ} (i : Fin n) (G : Matrix (Fin 2) (Fin 2) ℂ) :
    HEq (embedGate1 n i G)
      (tensorMatrix (1 : Matrix (Fin (2 ^ i.val)) (Fin (2 ^ i.val)) ℂ)
        (@tensorMatrix 1 1 (n - i.val - 1) (n - i.val - 1) G
          (1 : Matrix (Fin (2 ^ (n - i.val - 1))) (Fin (2 ^ (n - i.val - 1))) ℂ))) := by
  have hin := i.isLt
  refine matrix_heq_of_dim (congrArg (2 ^ ·) (show n = i.val + (1 + (n - i.val - 1)) by omega)) ?_
  intro r c
  have hpi : pos n i = n - i.val - 1 := by simp only [pos]; omega
  have hadd : 1 + (n - i.val - 1) = pos n i + 1 := by rw [hpi]; omega
  rw [embedGate1_apply]
  simp only [tensorMatrix_apply, Fin.val_cast, Matrix.one_apply, Fin.mk.injEq, hadd, hpi,
    mod_pow_succ_mod_pow]
  by_cases hM : Match n i r.val c.val
  · rw [ite_eq_left hM]
    obtain ⟨hhi, hlo⟩ := (embedGate1_cond_iff i r.val c.val).mpr hM
    rw [hpi] at hhi hlo
    rw [ite_eq_left hhi, ite_eq_left hlo, one_mul, mul_one]
    congr 1 <;> (apply Fin.ext; simp only [gbit_adjacent, hpi])
  · rw [ite_eq_right hM]
    by_cases hhi : r.val / 2 ^ (n - i.val - 1 + 1) = c.val / 2 ^ (n - i.val - 1 + 1)
    · have hlo : r.val % 2 ^ (n - i.val - 1) ≠ c.val % 2 ^ (n - i.val - 1) := fun hlo =>
        hM ((embedGate1_cond_iff i r.val c.val).mp
          ⟨by rw [hpi]; exact hhi, by rw [hpi]; exact hlo⟩)
      rw [ite_eq_right hlo, mul_zero, mul_zero]
    · rw [ite_eq_right hhi, zero_mul]

/-- **The single-qubit ZX embedding denotes the embedded single-qubit gate.**
    The denotation of the ZX-level single-wire embedding `embedSingleZX n i d`
    equals the matrix-level single-qubit gate embedding `embedGate1 n i d.denote`
    — bridging the ZX semantics to the circuit unitary semantics. -/
theorem embedSingleZX_eq_embedGate1 {n : ℕ} (i : Fin n) (d : ZXDiagram 1 1) :
    (embedSingleZX n i.val d).denote = embedGate1 n i d.denote := by
  have h : i.val + 1 ≤ n := i.isLt
  exact eq_of_heq ((embedSingleZX_denote d h).trans
    (embedGate1_heq_tensor i d.denote).symm)

/-! ## Phase 4 — single-qubit per-gate bridges to the real `gateEmbedding`

For each single-qubit gate on `n = m + 3` wires, the ZX translation
`(embedGateZX g).denote` equals a *nonzero scalar* times the
`gateEmbedding g`.  The scalar is `1` for the diagonal/X generators, `-i` for
`Y`, and `(1+i)/√2` for `H` — exactly the per-gate phases of
`gateToZX1_denote_equiv`. -/

/-- **Single-qubit `H` bridge.** `(√2)⁻¹·(1+i)` times the embedding. -/
theorem embedGateZX_H_gateEmbedding {m : ℕ} (i : Fin (m + 3)) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX (.H i)).denote = c • gateEmbedding (.H i) := by
  refine ⟨(1 + Complex.I) / ↑(Real.sqrt 2), hadamard_phase_ne_zero, ?_⟩
  show (embedSingleZX (m + 3) i.val hadamardBox).denote = _
  rw [embedSingleZX_eq_embedGate1 i hadamardBox, hadamardBox_denote_eq', embedGate1_smul]
  rfl

/-- **Single-qubit `X` bridge.** Strict equality (`c = 1`). -/
theorem embedGateZX_X_gateEmbedding {m : ℕ} (i : Fin (m + 3)) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX (.X i)).denote = c • gateEmbedding (.X i) := by
  refine ⟨1, one_ne_zero, ?_⟩
  show (embedSingleZX (m + 3) i.val pauliXGate).denote = _
  rw [embedSingleZX_eq_embedGate1 i pauliXGate, one_smul,
    show pauliXGate.denote = pauliX from xSpider_pi_eq_pauliX]
  rfl

/-- **Single-qubit `Y` bridge.** Global phase `-i`. -/
theorem embedGateZX_Y_gateEmbedding {m : ℕ} (i : Fin (m + 3)) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX (.Y i)).denote = c • gateEmbedding (.Y i) := by
  refine ⟨-Complex.I, by simp [Complex.I_ne_zero], ?_⟩
  show (embedSingleZX (m + 3) i.val pauliYGate).denote = _
  rw [embedSingleZX_eq_embedGate1 i pauliYGate, pauliYGate_denote_eq, embedGate1_smul]
  rfl

/-- **Single-qubit `Z` bridge.** Strict equality (`c = 1`). -/
theorem embedGateZX_Z_gateEmbedding {m : ℕ} (i : Fin (m + 3)) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX (.Z i)).denote = c • gateEmbedding (.Z i) := by
  refine ⟨1, one_ne_zero, ?_⟩
  show (embedSingleZX (m + 3) i.val pauliZGate).denote = _
  rw [embedSingleZX_eq_embedGate1 i pauliZGate, one_smul,
    show pauliZGate.denote = pauliZ from zSpider_pi_eq_pauliZ]
  rfl

/-- **Single-qubit `T` bridge.** Strict equality (`c = 1`). -/
theorem embedGateZX_T_gateEmbedding {m : ℕ} (i : Fin (m + 3)) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX (.T i)).denote = c • gateEmbedding (.T i) := by
  refine ⟨1, one_ne_zero, ?_⟩
  show (embedSingleZX (m + 3) i.val tGateZX).denote = _
  rw [embedSingleZX_eq_embedGate1 i tGateZX, one_smul,
    show tGateZX.denote = tGate from zSpider_quarter_pi_eq_tGate]
  rfl

/-- **Single-qubit `Tdg` bridge.** Strict equality (`c = 1`). -/
theorem embedGateZX_Tdg_gateEmbedding {m : ℕ} (i : Fin (m + 3)) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX (.Tdg i)).denote = c • gateEmbedding (.Tdg i) := by
  refine ⟨1, one_ne_zero, ?_⟩
  show (embedSingleZX (m + 3) i.val (.zSpider 1 1 (-(Real.pi / 4)))).denote = _
  rw [embedSingleZX_eq_embedGate1 i (.zSpider 1 1 (-(Real.pi / 4))), one_smul,
    show (ZXDiagram.zSpider 1 1 (-(Real.pi / 4))).denote = tDaggerGate from
      zSpider_neg_quarter_pi_eq_tDagger]
  rfl

/-- **Single-qubit `S` bridge.** Strict equality (`c = 1`). -/
theorem embedGateZX_S_gateEmbedding {m : ℕ} (i : Fin (m + 3)) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX (.S i)).denote = c • gateEmbedding (.S i) := by
  refine ⟨1, one_ne_zero, ?_⟩
  show (embedSingleZX (m + 3) i.val sGate).denote = _
  rw [embedSingleZX_eq_embedGate1 i sGate, one_smul,
    show sGate.denote = phaseS from zSpider_half_pi_eq_phaseS]
  rfl

/-- **Single-qubit `Rz θ` bridge.** Strict equality (`c = 1`). -/
theorem embedGateZX_Rz_gateEmbedding {m : ℕ} (i : Fin (m + 3)) (θ : ℝ) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX (.Rz i θ)).denote = c • gateEmbedding (.Rz i θ) := by
  refine ⟨1, one_ne_zero, ?_⟩
  show (embedSingleZX (m + 3) i.val (ZXDiagram.rzGate θ)).denote = _
  rw [embedSingleZX_eq_embedGate1 i (ZXDiagram.rzGate θ), one_smul,
    show (ZXDiagram.rzGate θ).denote = QCircuit.rzGate θ from zSpider_eq_rzGate θ]
  rfl

/-! ## New CNOT far-apart (control above target) bridge

The two-qubit `embedGateZX` set was missing the control-above-target far case
(`t.val + 1 < c.val`).  `embedGateZX` routes it through `embedFarZX` at the lower
wire `t` with the reverse-adjacent `swapCnotZX`. -/

/-- For a *far-apart* CNOT with control above target (`t + 1 < c`),
    `embedGateZX` selects the swap-network routing of `swapCnotZX` at wire `t`. -/
theorem embedGateZX_far_CNOT_hi {m : ℕ} (c t : Fin (m + 3)) (hfar : t.val + 1 < c.val) :
    embedGateZX (.CNOT c t) = embedFarZX (m + 3) t.val (c.val - t.val - 1) swapCnotZX := by
  have h1 : ¬ (t.val = c.val + 1) := by omega
  have h2 : ¬ (c.val = t.val + 1) := by omega
  have h3 : ¬ (c.val + 1 < t.val) := by omega
  simp only [embedGateZX, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left hfar]

/-- **Far-apart CNOT bridges to the real semantics (control above target).** A
    CNOT with control above target and at least one wire between them
    (`t.val + 1 < c.val`) denotes `(√2)⁻¹` times the
    `gateEmbedding (.CNOT c t)`: the routing network conjugates the reverse
    adjacent embedding onto the far pair, and the role-swap turns `cnotReversed`
    back into `cnot`. -/
theorem embedGateZX_far_CNOT_hi_gateEmbedding {m : ℕ} (c t : Fin (m + 3))
    (hfar : t.val + 1 < c.val) :
    (embedGateZX (.CNOT c t)).denote
      = (↑(Real.sqrt 2) : ℂ)⁻¹ • gateEmbedding (.CNOT c t) := by
  have hne : c ≠ t := by rintro rfl; omega
  have hct : (t.val + 1) + (c.val - t.val - 1) < m + 3 := by omega
  have hadj : (⟨t.val + 1, by omega⟩ : Fin (m + 3)).val = t.val + 1 := rfl
  rw [embedGateZX_far_CNOT_hi c t hfar, embedFarZX_denote,
    embedAdjZX_eq_embedGate2 t ⟨t.val + 1, by omega⟩ swapCnotZX hadj,
    swapCnotZX_denote, embedGate2_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hconj := routeChain_conj_embedGate2 t cnotReversed (t.val + 1) (c.val - t.val - 1) hct
    (by simp)
  rw [hconj]
  have hidxne : (⟨t.val + 1 + (c.val - t.val - 1), hct⟩ : Fin (m + 3)) ≠ t := by
    apply Fin.ne_of_val_ne; show t.val + 1 + (c.val - t.val - 1) ≠ t.val; omega
  rw [embedGate2_swap_pair hidxne cnotReversed, swap_cnotReversed_swap]
  simp only [gateEmbedding, dite_eq_right hne]
  congr 1
  apply Fin.ext
  show t.val + 1 + (c.val - t.val - 1) = c.val
  omega

/-- **Wired-in far-apart CZ denotation (control above target).** -/
theorem embedGateZX_far_CZ_hi_denote {m : ℕ} (c t : Fin (m + 3))
    (hfar : t.val + 1 < c.val) :
    (embedGateZX (.CZ c t)).denote =
      (routeChain (m + 3) (t.val + 1) (c.val - t.val - 1)).denote
        * (embedAdjZX (m + 3) t.val czZX).denote
        * (routeChainRev (m + 3) (t.val + 1) (c.val - t.val - 1)).denote := by
  rw [embedGateZX_far_CZ_hi c t hfar, embedFarZX_denote]

/-- **Far-apart CZ bridges to the real semantics (control above target).** A CZ
    with control above target and at least one wire between them
    (`t.val + 1 < c.val`) denotes `(i·(√2)⁻¹)` times the
    `gateEmbedding (.CZ c t)`.  CZ is invariant under the control/target role
    swap, so the embedded `czGate` routed onto the far pair is the same. -/
theorem embedGateZX_far_CZ_hi_gateEmbedding {m : ℕ} (c t : Fin (m + 3))
    (hfar : t.val + 1 < c.val) :
    (embedGateZX (.CZ c t)).denote
      = (Complex.I * (↑(Real.sqrt 2) : ℂ)⁻¹) • gateEmbedding (.CZ c t) := by
  have hne : c ≠ t := by rintro rfl; omega
  have hct : (t.val + 1) + (c.val - t.val - 1) < m + 3 := by omega
  have hadj : (⟨t.val + 1, by omega⟩ : Fin (m + 3)).val = t.val + 1 := rfl
  rw [embedGateZX_far_CZ_hi_denote c t hfar,
    embedAdjZX_eq_embedGate2 t ⟨t.val + 1, by omega⟩ czZX hadj,
    czZX_denote, czMatrix_eq_czGate, embedGate2_smul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hconj := routeChain_conj_embedGate2 t QCircuit.czGate (t.val + 1) (c.val - t.val - 1) hct
    (by simp)
  rw [hconj]
  have hidxne : (⟨t.val + 1 + (c.val - t.val - 1), hct⟩ : Fin (m + 3)) ≠ t := by
    apply Fin.ne_of_val_ne; show t.val + 1 + (c.val - t.val - 1) ≠ t.val; omega
  rw [embedGate2_swap_pair hidxne QCircuit.czGate, swap_czGate_swap]
  simp only [gateEmbedding, dite_eq_right hne]
  congr 1
  apply Fin.ext
  show t.val + 1 + (c.val - t.val - 1) = c.val
  omega

/-! ## Phase 4 — unified per-gate bridge

The single headline per-gate fact: for *every* gate `g` on `n = m + 3` wires, the
ZX translation `(embedGateZX g).denote` equals a nonzero scalar times the
`gateEmbedding g`.  This unifies the single-qubit bridges (Phase 4) and the
two-qubit Stage B bridges (adjacent / reverse / far, both control orientations),
plus the degenerate `c = t` cases. -/

/-- **Unified per-gate bridge.** For any gate `g` on `m + 3` wires, the ZX
    translation denotes a nonzero scalar times the `gateEmbedding g`. -/
theorem embedGateZX_gateEmbedding {m : ℕ} (g : Gate (m + 3)) :
    ∃ c : ℂ, c ≠ 0 ∧ (embedGateZX g).denote = c • gateEmbedding g := by
  cases g with
  | H i => exact embedGateZX_H_gateEmbedding i
  | X i => exact embedGateZX_X_gateEmbedding i
  | Y i => exact embedGateZX_Y_gateEmbedding i
  | Z i => exact embedGateZX_Z_gateEmbedding i
  | T i => exact embedGateZX_T_gateEmbedding i
  | Tdg i => exact embedGateZX_Tdg_gateEmbedding i
  | S i => exact embedGateZX_S_gateEmbedding i
  | Rz i θ => exact embedGateZX_Rz_gateEmbedding i θ
  | RzQ i a => exact embedGateZX_Rz_gateEmbedding i (PiLin.toReal a)
  | CNOT c t =>
    have hsqrt : ((↑(Real.sqrt 2) : ℂ)⁻¹) ≠ 0 := by
      simp only [ne_eq, inv_eq_zero]; exact sqrt2_ne_zero
    rcases lt_trichotomy c.val t.val with hlt | heq | hgt
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hadj | hfar
      · exact ⟨_, hsqrt, embedGateZX_adjacent_CNOT_gateEmbedding c t hadj.symm⟩
      · exact ⟨_, hsqrt, embedGateZX_far_CNOT_gateEmbedding c t hfar⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      have hne1 : ¬ (t.val = c.val + 1) := by omega
      have hne2 : ¬ (c.val = t.val + 1) := by omega
      have hne3 : ¬ (c.val + 1 < t.val) := by omega
      have hne4 : ¬ (t.val + 1 < c.val) := by omega
      have hcc : c = t := Fin.ext heq
      rw [show embedGateZX (.CNOT c t) = wireN (m + 3) from by
          simp only [embedGateZX, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3, ite_eq_right hne4],
        wireN_denote, one_smul]
      simp only [gateEmbedding, dite_eq_left hcc]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with hrev | hfar
      · exact ⟨_, hsqrt, embedGateZX_reverse_CNOT_gateEmbedding c t hrev.symm⟩
      · exact ⟨_, hsqrt, embedGateZX_far_CNOT_hi_gateEmbedding c t hfar⟩
  | CZ c t =>
    have hcz : (Complex.I * (↑(Real.sqrt 2) : ℂ)⁻¹) ≠ 0 := by
      apply mul_ne_zero Complex.I_ne_zero
      simp only [ne_eq, inv_eq_zero]; exact sqrt2_ne_zero
    rcases lt_trichotomy c.val t.val with hlt | heq | hgt
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hadj | hfar
      · exact ⟨_, hcz, embedGateZX_adjacent_CZ_gateEmbedding c t hadj.symm⟩
      · exact ⟨_, hcz, embedGateZX_far_CZ_lo_gateEmbedding c t hfar⟩
    · refine ⟨1, one_ne_zero, ?_⟩
      have hne1 : ¬ (t.val = c.val + 1) := by omega
      have hne2 : ¬ (c.val = t.val + 1) := by omega
      have hne3 : ¬ (c.val + 1 < t.val) := by omega
      have hne4 : ¬ (t.val + 1 < c.val) := by omega
      have hcc : c = t := Fin.ext heq
      rw [show embedGateZX (.CZ c t) = wireN (m + 3) from by
          simp only [embedGateZX, ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3, ite_eq_right hne4],
        wireN_denote, one_smul]
      simp only [gateEmbedding, dite_eq_left hcc]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with hrev | hfar
      · exact ⟨_, hcz, embedGateZX_reverse_CZ_gateEmbedding c t hrev.symm⟩
      · exact ⟨_, hcz, embedGateZX_far_CZ_hi_gateEmbedding c t hfar⟩

/-! ## Stage C — the whole-circuit `n`-qubit bridge to the real unitary semantics

Assembling `circuitToZX_denote_factor` (functorial assembly) with
`embedGateZX_gateEmbedding` (per-gate bridge): the ZX translation of *any*
`n ≥ 3`-wire circuit denotes — up to a single nonzero global-phase scalar — the
circuit's unitary `circuitUnitaryN`, the right-to-left product of the
real `gateEmbedding` matrices used by `unitaryDenote`. -/

/-- The composite `2^n × 2^n` unitary of a circuit, built from the
    `gateEmbedding` matrices in the order `denote` multiplies them. -/
def circuitUnitaryN {n : ℕ} : Circuit n → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | .empty     => 1
  | .gate g c  => circuitUnitaryN c * gateEmbedding g
  | .seq c₁ c₂ => circuitUnitaryN c₂ * circuitUnitaryN c₁

/-- **Stage C (whole-circuit `n`-qubit ZX bridge).** For any circuit on `m + 3`
    wires, the ZX translation `circuitToZX c` denotes the circuit's
    unitary `circuitUnitaryN c` (the product of real `gateEmbedding`s used by
    `unitaryDenote`), up to a single nonzero scalar `d` — the product of the
    per-gate global phases.  This closes the `n`-qubit semantic Circuit↔ZX bridge
    for the full single- and two-qubit gate set. -/
theorem circuitToZX_denote_gateEmbedding {m : ℕ} (c : Circuit (m + 3)) :
    ∃ d : ℂ, d ≠ 0 ∧ (circuitToZX c).denote = d • circuitUnitaryN c := by
  induction c with
  | empty =>
    exact ⟨1, one_ne_zero, by
      simp only [circuitToZX, circuitUnitaryN, one_smul, wireN_denote]⟩
  | gate g c ih =>
    obtain ⟨d, hd, hc⟩ := ih
    obtain ⟨e, he, hg⟩ := embedGateZX_gateEmbedding g
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    show (circuitToZX c).denote * (embedGateZX g).denote
        = (d * e) • (circuitUnitaryN c * gateEmbedding g)
    rw [hc, hg, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  | seq c₁ c₂ ih₁ ih₂ =>
    obtain ⟨d₁, hd₁, hc₁⟩ := ih₁
    obtain ⟨d₂, hd₂, hc₂⟩ := ih₂
    refine ⟨d₂ * d₁, mul_ne_zero hd₂ hd₁, ?_⟩
    show (circuitToZX c₂).denote * (circuitToZX c₁).denote
        = (d₂ * d₁) • (circuitUnitaryN c₂ * circuitUnitaryN c₁)
    rw [hc₁, hc₂, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-! ## Stage D — the `n`-qubit channel bridge

`circuitUnitaryN` is unitary, and `unitaryDenote` is its conjugation channel on
every arity. Combined with the fact that a scalar relating two unitary matrices
has modulus one, an equality of circuit unitaries up to *any* nonzero scalar
already forces equality of the channel semantics, so the Stage C ZX bridge
lands on `unitaryDenote`. -/

/-- The composite unitary-group element of an `n`-qubit circuit, mirroring
    `circuitUnitaryN` but landing in the unitary group (so it can feed
    `unitaryChannel`). -/
def circuitUnitaryGroupN {n : ℕ} :
    Circuit n → Matrix.unitaryGroup (Fin (2 ^ n)) ℂ
  | .empty     => 1
  | .gate g c  => circuitUnitaryGroupN c * gateEmbedding_unitaryGroup g
  | .seq c₁ c₂ => circuitUnitaryGroupN c₂ * circuitUnitaryGroupN c₁

/-- The underlying matrix of `circuitUnitaryGroupN c` is `circuitUnitaryN c`. -/
theorem circuitUnitaryGroupN_val {n : ℕ} (c : Circuit n) :
    ((circuitUnitaryGroupN c : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
        Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = circuitUnitaryN c := by
  induction c with
  | empty => rfl
  | gate g c ih =>
    show ((circuitUnitaryGroupN c * gateEmbedding_unitaryGroup g :
        Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
        Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = _
    rw [UnitaryGroup.mul_val, ih]
    rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    show ((circuitUnitaryGroupN c₂ * circuitUnitaryGroupN c₁ :
        Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
        Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = _
    rw [UnitaryGroup.mul_val, ih₁, ih₂]
    rfl

/-- The composite circuit matrix `circuitUnitaryN c` is unitary. -/
theorem circuitUnitaryN_mem_unitaryGroup {n : ℕ} (c : Circuit n) :
    circuitUnitaryN c ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [← circuitUnitaryGroupN_val c]
  exact (circuitUnitaryGroupN c).2

/-- **Stage D (channel bridge, all arities).** The real unitary semantics of an
    `n`-qubit circuit is the conjugation channel of `circuitUnitaryGroupN c`. -/
theorem unitaryDenote_eq_unitaryChannelN {n : ℕ} (c : Circuit n) :
    unitaryDenote c = unitaryChannel (circuitUnitaryGroupN c) := by
  induction c with
  | empty => exact unitaryChannel_one_eq_qpure.symm
  | gate g c ih =>
    show QComp.qbind (denoteGateU g) (fun _ => unitaryDenote c) = _
    rw [ih]
    show QComp.qbind (unitaryChannel (gateEmbedding_unitaryGroup g))
        (fun _ => unitaryChannel (circuitUnitaryGroupN c)) = _
    rw [unitaryChannel_compose]
    rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    show QComp.qbind (unitaryDenote c₁) (fun _ => unitaryDenote c₂) = _
    rw [ih₁, ih₂, unitaryChannel_compose]
    rfl

/-- If the composite unitaries of two `n`-qubit circuits agree up to a scalar,
    their `unitaryDenote`s are equal. No unit-modulus hypothesis is needed: the
    scalar relates two unitary matrices, so it has modulus one. -/
theorem unitaryDenote_eq_of_circuitUnitaryN_smul {n : ℕ} (c₁ c₂ : Circuit n)
    (s : ℂ) (h : circuitUnitaryN c₁ = s • circuitUnitaryN c₂) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  have hs : s * (starRingEnd ℂ) s = 1 :=
    mul_conj_eq_one_of_unitary_smul s (circuitUnitaryN_mem_unitaryGroup c₁)
      (circuitUnitaryN_mem_unitaryGroup c₂) h
  rw [unitaryDenote_eq_unitaryChannelN, unitaryDenote_eq_unitaryChannelN]
  apply unitaryChannel_eq_of_conjugate
  rw [circuitUnitaryGroupN_val, circuitUnitaryGroupN_val, h,
    conjugate_smul_unit s hs]

/-- **Stage D (the `m + 3` payoff).** ZX equivalence of the translations of two
    circuits on `m + 3` wires implies equality of their real unitary channel
    semantics. -/
theorem unitaryDenote_eq_of_circuitToZX_equiv {m : ℕ} (c₁ c₂ : Circuit (m + 3))
    (h : ZXDiagram.equiv (circuitToZX c₁) (circuitToZX c₂)) :
    unitaryDenote c₁ = unitaryDenote c₂ := by
  obtain ⟨s, _, hden⟩ := h
  obtain ⟨d₁, hd₁, h₁⟩ := circuitToZX_denote_gateEmbedding c₁
  obtain ⟨d₂, _, h₂⟩ := circuitToZX_denote_gateEmbedding c₂
  refine unitaryDenote_eq_of_circuitUnitaryN_smul c₁ c₂ (d₁⁻¹ * (s * d₂)) ?_
  have hkey : d₁ • circuitUnitaryN c₁ = (s * d₂) • circuitUnitaryN c₂ := by
    rw [← h₁, hden, h₂, smul_smul]
  calc circuitUnitaryN c₁ = d₁⁻¹ • (d₁ • circuitUnitaryN c₁) := by
        rw [smul_smul, inv_mul_cancel₀ hd₁, one_smul]
    _ = d₁⁻¹ • ((s * d₂) • circuitUnitaryN c₂) := by rw [hkey]
    _ = (d₁⁻¹ * (s * d₂)) • circuitUnitaryN c₂ := by rw [smul_smul]

/-- A circuit pass on `m + 3` wires whose ZX translation is sound in the ZX
    calculus preserves the real unitary semantics. -/
theorem unitaryCorrectQ_of_circuitToZX_equiv {m : ℕ}
    (pass : Circuit (m + 3) → Circuit (m + 3))
    (h : ∀ c, ZXDiagram.equiv (circuitToZX (pass c)) (circuitToZX c)) :
    UnitaryCorrectQ pass :=
  fun c => (unitaryDenote_eq_of_circuitToZX_equiv (pass c) c (h c)).symm

end CatCrypt.Quantum.Optimization.ZXBridge
