/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QPredSat
public import CatCrypt.Quantum.PhaseTower
public import CatCrypt.Quantum.QPL

/-!
# Deciding entailment of quantum predicate formulas

The exact matrix of a quantum predicate formula over an exact phase ring `F` (a ring with a
primitive `2^lvl`-th root of unity `zeta` and an injective embedding into ℂ, `PhaseRing`), and
the entailment check obtained by running the exact positivity test `psdCheck` on the difference
of two such matrices. The base instance is the cyclotomic field `Z8 = Q(ζ)`, ζ = e^{iπ/4}; the
names ending in `Z8` and the unsuffixed checker names are the applications of the generic
definitions at `Z8`.

Scalars of `QPred` are real numbers, so a formula is evaluated only when its scalars are
rational: `QPredQ n` is the sublanguage of `QPred n` with rational scalars, embedded by
`QPredQ.toQPred`. The gate `RzQ i ⟨0, b⟩`, the rotation `diag(1, e^{iπb})`, evaluates when
`b` is a multiple of `1/2^(lvl-1)` (`phaseOf`); the gate `Rz` and the other `RzQ` evaluate
to `none`.

## Main definitions

* `QPredQ n`, `QPredQ.toQPred` — formulas with rational scalars and their embedding into `QPred`.
* `embed1F`, `embed2F` — one- and two-qubit matrices on the register, built by the index
  formulas of `embedGate1` and `embedGate2`.
* `phaseOf` — the phase `e^{iπb}` as a power of `zeta`, when it lies in `F`.
* `gateF`, `evalF` — the matrix of a gate and of a formula over `F`.
* `tab`, `mulZ`, `psdElimT` — tabulated matrices, the product that skips zero factors, and
  the elimination of `psdCheck` with tabulated Schur complements; each equals the plain operation.
* `checkEntailsF` — the Hermitian test and `psdElimT` on the matrix of the difference, that is
  `psdCheck` of it; `checkEntails` is its application at `Z8`.
* `wpQ` — the syntactic weakest precondition of a `QPL` program, a `QPred`.

## Main results

* `toQPred_injective` — the embedding of `QPredQ` into `QPred`.
* `phaseOf_sound` — `phaseOf F b = some z` gives `toComplex z = e^{iπb}`.
* `evalF_sound` — `evalF F A = some M` gives `toC M = denote A.toQPred`; `evalZ8_sound` at `Z8`.
* `entails_of_checkEntailsF` — `checkEntailsF F A B = true` gives
  `Entails A.toQPred B.toQPred`; `entails_of_checkEntails` at `Z8`.
* `equiv_bell_sum_two`, `entails_bellPlus_parity_two`, `entails_parity_Iq_two` — Example 4.1
  of the paper on two qubits, by `decide +kernel`.
* `entails_grover_two` — one Grover iteration on two qubits.
* `denote_wpQ_gate`, `denote_wpQ_meas`, `denote_wpQ_ret`, `denote_wpQ_fail` — the clauses of
  `wpQPL` on matrices.
* `entails_prepareBell_parity` — the Bell parity predicate is implied by `|00⟩⟨00|` before
  `prepareBell`.
* `entails_rzQ_pi_div_eight` — a rotation by `π/8` fixes `|0⟩⟨0|`, checked over `Z16`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder
open CatCrypt.Quantum CatCrypt.Quantum.QPredSat CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.Programs.Qubit CatCrypt.Quantum.QPL

namespace CatCrypt.Quantum.QPredCheck

open PhaseData

variable {n : ℕ} {F : Type}

/-! ## Roots of unity of the phase ring -/

/-- `rootC (m + j)` raised to `2^j` is `rootC m`. -/
theorem rootC_pow_two_pow (m j : ℕ) : rootC (m + j) ^ 2 ^ j = rootC m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_mul, ← Nat.add_assoc, rootC_succ_sq, ih]

/-- The primitive eighth root of unity `zeta ^ 2^(lvl-3)` of a phase ring. -/
def zeta8F (F : Type) [PhaseData F] : F := zeta ^ 2 ^ (lvl F - 3)

/-- The imaginary unit `ζ₈²` of a phase ring. -/
def iF (F : Type) [PhaseData F] : F := zeta8F F ^ 2

/-- `1/√2 = (ζ₈ - ζ₈³) / 2`, the entry of the Hadamard gate up to sign. -/
def invSqrt2F (F : Type) [PhaseData F] : F := ofRat (1 / 2) * (zeta8F F - zeta8F F ^ 3)

/-- The image of `zeta8F F` is `zetaC = exp(iπ/4)`. -/
theorem toComplex_zeta8F [PhaseRing F] : PhaseRing.toComplex (F := F) (zeta8F F) = zetaC := by
  have hl : lvl F = 3 + (lvl F - 3) := by have := PhaseRing.three_le (F := F); omega
  rw [zeta8F, map_pow, PhaseRing.toComplex_zeta, zetaC_eq_rootC, hl, Nat.add_sub_cancel_left,
    rootC_pow_two_pow]

/-- The image of `iF F` is `Complex.I`. -/
theorem toComplex_iF [PhaseRing F] : PhaseRing.toComplex (F := F) (iF F) = Complex.I := by
  rw [iF, map_pow, toComplex_zeta8F, zetaC_sq]

/-- The image of `invSqrt2F F` is `1/√2`. -/
theorem toComplex_invSqrt2F [PhaseRing F] :
    PhaseRing.toComplex (F := F) (invSqrt2F F) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  rw [invSqrt2F, map_mul, map_sub, map_pow, PhaseRing.toComplex_ofRat, toComplex_zeta8F,
    pow_succ, zetaC_sq]
  apply Complex.ext
  · simp [zetaC]
    field_simp
  · simp [zetaC]

/-- The image of the conjugate of `zeta8F F` is `exp(-iπ/4)`. -/
theorem toComplex_conj_zeta8F [PhaseRing F] :
    PhaseRing.toComplex (F := F) (conj (zeta8F F)) = Complex.exp (-Complex.I * ↑(Real.pi / 4)) := by
  rw [PhaseRing.toComplex_conj, toComplex_zeta8F, zetaC_eq_exp, Complex.star_def,
    ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]
  ring

/-! ## Matrices over a phase ring -/

/-- Matrices on the full register of `n` qubits with entries in `F`. -/
abbrev MatF (F : Type) (n : ℕ) := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) F

/-- Matrices on the full register of `n` qubits with entries in `Z8`. -/
abbrev MatZ (n : ℕ) := MatF Z8 n

/-- Unfolding lemma of `toC`: the entrywise image under `Z8.toComplex`. -/
theorem toC_eq_mapMatrix {k : ℕ} (T : Matrix (Fin k) (Fin k) Z8) :
    toC T = Z8.toComplex.mapMatrix T := rfl

/-- `toC` preserves sums, over any phase ring. -/
theorem toC_addF [PhaseRing F] {k : ℕ} (S T : Matrix (Fin k) (Fin k) F) :
    toC (S + T) = toC S + toC T := by
  ext i j
  simp [toC]

/-- `toC` preserves products, over any phase ring. -/
theorem toC_mulF [PhaseRing F] {k : ℕ} (S T : Matrix (Fin k) (Fin k) F) :
    toC (S * T) = toC S * toC T := by
  ext i j
  simp [toC, Matrix.mul_apply]

/-- `toC` preserves sums. -/
theorem toC_add {k : ℕ} (S T : Matrix (Fin k) (Fin k) Z8) : toC (S + T) = toC S + toC T :=
  toC_addF S T

/-- `toC` preserves products. -/
theorem toC_mul {k : ℕ} (S T : Matrix (Fin k) (Fin k) Z8) : toC (S * T) = toC S * toC T :=
  toC_mulF S T

/-- `toC` preserves the identity matrix, over any phase ring. -/
theorem toC_oneF [PhaseRing F] {k : ℕ} : toC (1 : Matrix (Fin k) (Fin k) F) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [toC, Matrix.one_apply, h]

/-- `toC` preserves the identity matrix. -/
theorem toC_one {k : ℕ} : toC (1 : Matrix (Fin k) (Fin k) Z8) = 1 := toC_oneF

/-- Scaling every entry by a rational constant. -/
def scaleF [PhaseData F] {k : ℕ} (c : ℚ) (M : Matrix (Fin k) (Fin k) F) :
    Matrix (Fin k) (Fin k) F :=
  M.map fun x => ofRat c * x

/-- Scaling every entry of a matrix over `Z8` by a rational constant. -/
def scaleZ8 {k : ℕ} (c : ℚ) (M : Matrix (Fin k) (Fin k) Z8) : Matrix (Fin k) (Fin k) Z8 :=
  scaleF c M

/-- The image of a rational constant of `Z8` is the corresponding complex number. -/
theorem toComplex_ofRat (c : ℚ) : Z8.toComplex (Z8.ofRat c) = ((c : ℝ) : ℂ) := by
  rw [toComplex_ofRat_Z8, Complex.ofReal_ratCast]

/-- `toC` of a scaled matrix. -/
theorem toC_scaleF [PhaseRing F] {k : ℕ} (c : ℚ) (M : Matrix (Fin k) (Fin k) F) :
    toC (scaleF c M) = ((c : ℝ) : ℂ) • toC M := by
  ext i j
  simp [toC, scaleF, PhaseRing.toComplex_ofRat]

/-- `toC` of a scaled matrix over `Z8`. -/
theorem toC_scaleZ8 {k : ℕ} (c : ℚ) (M : Matrix (Fin k) (Fin k) Z8) :
    toC (scaleZ8 c M) = ((c : ℝ) : ℂ) • toC M :=
  toC_scaleF c M

/-- The conjugate transpose of a matrix over a phase ring. -/
def adjF [PhaseData F] {k : ℕ} (M : Matrix (Fin k) (Fin k) F) : Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j => conj (M j i)

/-- The conjugate transpose of a matrix over `Z8`. -/
def adjZ8 {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) : Matrix (Fin k) (Fin k) Z8 := adjF M

/-- `toC` of the conjugate transpose is the conjugate transpose of `toC`. -/
theorem toC_adjF [PhaseRing F] {k : ℕ} (M : Matrix (Fin k) (Fin k) F) :
    toC (adjF M) = (toC M)ᴴ := by
  ext i j
  simp [toC, adjF, PhaseRing.toComplex_conj]

/-- `toC` of the conjugate transpose over `Z8` is the conjugate transpose of `toC`. -/
theorem toC_adjZ8 {k : ℕ} (M : Matrix (Fin k) (Fin k) Z8) : toC (adjZ8 M) = (toC M)ᴴ :=
  toC_adjF M

/-- Tabulation of a matrix: each entry is computed once and stored in a list of lists, so that
    later products read stored entries instead of recomputing the expression that defines them. -/
def tab [Zero F] {k : ℕ} (M : Matrix (Fin k) (Fin k) F) : Matrix (Fin k) (Fin k) F :=
  let l : List (List F) := (List.finRange k).map fun i => (List.finRange k).map fun j => M i j
  Matrix.of fun i j => (l.getD i.val []).getD j.val 0

/-- Tabulation does not change the matrix. -/
theorem tab_eq [Zero F] {k : ℕ} (M : Matrix (Fin k) (Fin k) F) : tab M = M := by
  refine Matrix.ext fun i j => ?_
  simp [tab]

/-- The matrix product, with the sum over the inner index taken along `List.finRange` and the
    products with a zero left factor skipped. -/
def mulZ [CommRing F] [DecidableEq F] {k : ℕ} (A B : Matrix (Fin k) (Fin k) F) :
    Matrix (Fin k) (Fin k) F :=
  Matrix.of fun i j =>
    (List.finRange k).foldr (fun l acc => if A i l = 0 then acc else A i l * B l j + acc) 0

/-- `mulZ` is the matrix product. -/
theorem mulZ_eq [CommRing F] [DecidableEq F] {k : ℕ} (A B : Matrix (Fin k) (Fin k) F) :
    mulZ A B = A * B := by
  refine Matrix.ext fun i j => ?_
  simp only [mulZ, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_def]
  generalize List.finRange k = l
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · rw [h, zero_mul, zero_add]; exact ih
    · rw [ih]

/-- The conjugation `L * M * R`, tabulated after each product. -/
def conj3 [CommRing F] [DecidableEq F] {k : ℕ} (L M R : Matrix (Fin k) (Fin k) F) :
    Matrix (Fin k) (Fin k) F :=
  tab (mulZ (tab (mulZ L M)) R)

/-- Tabulation and `mulZ` do not change the conjugation. -/
theorem conj3_eq [CommRing F] [DecidableEq F] {k : ℕ} (L M R : Matrix (Fin k) (Fin k) F) :
    conj3 L M R = L * M * R := by
  simp only [conj3, tab_eq, mulZ_eq]

/-! ## Embedding of gates -/

/-- A one-qubit matrix `G` on qubit `i` of `n`, by the index formula of `embedGate1`. -/
def embed1F [Zero F] (n : ℕ) (i : Fin n) (G : Matrix (Fin 2) (Fin 2) F) : MatF F n :=
  Matrix.of fun r c =>
    if r.val / 2 ^ (n - 1 - i.val + 1) = c.val / 2 ^ (n - 1 - i.val + 1) ∧
        r.val % 2 ^ (n - 1 - i.val) = c.val % 2 ^ (n - 1 - i.val) then
      G ⟨r.val / 2 ^ (n - 1 - i.val) % 2, Nat.mod_lt _ (by omega)⟩
        ⟨c.val / 2 ^ (n - 1 - i.val) % 2, Nat.mod_lt _ (by omega)⟩
    else 0

/-- A one-qubit matrix over `Z8` on qubit `i` of `n`. -/
def embed1Z8 (n : ℕ) (i : Fin n) (G : Matrix (Fin 2) (Fin 2) Z8) : MatZ n := embed1F n i G

/-- The index formula of `embed1F` is that of `embedGate1`: entrywise equality of the images. -/
theorem toC_embed1F [PhaseRing F] (i : Fin n) (G : Matrix (Fin 2) (Fin 2) F) :
    toC (embed1F n i G) = embedGate1 n i (G.map (PhaseRing.toComplex (F := F))) := by
  ext r c
  simp only [toC, embed1F, embedGate1, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

/-- The index formula of `embed1Z8` is that of `embedGate1`. -/
theorem toC_embed1Z8 (i : Fin n) (G : Matrix (Fin 2) (Fin 2) Z8) :
    toC (embed1Z8 n i G) = embedGate1 n i (G.map Z8.toComplex) :=
  toC_embed1F i G

/-- A two-qubit matrix `G` on qubits `i` and `j`, by the index formula of `embedGate2`. -/
def embed2F [Zero F] (n : ℕ) (i j : Fin n) (G : Matrix (Fin 4) (Fin 4) F) : MatF F n :=
  Matrix.of fun r c =>
    let r_val := r.val
    let c_val := c.val
    let bit (v : ℕ) (k : Fin n) : Fin 2 :=
      ⟨(v / (2 ^ (n - 1 - k.val))) % 2, Nat.mod_lt _ (by omega)⟩
    let r_i := bit r_val i
    let r_j := bit r_val j
    let c_i := bit c_val i
    let c_j := bit c_val j
    let other_bits_match :=
      ∀ k : Fin n, k ≠ i → k ≠ j → bit r_val k = bit c_val k
    let r_2q : Fin 4 := ⟨r_i.val * 2 + r_j.val, by omega⟩
    let c_2q : Fin 4 := ⟨c_i.val * 2 + c_j.val, by omega⟩
    if other_bits_match then G r_2q c_2q else 0

/-- A two-qubit matrix over `Z8` on qubits `i` and `j`. -/
def embed2Z8 (n : ℕ) (i j : Fin n) (G : Matrix (Fin 4) (Fin 4) Z8) : MatZ n := embed2F n i j G

/-- The index formula of `embed2F` is that of `embedGate2`: entrywise equality of the images. -/
theorem toC_embed2F [PhaseRing F] (i j : Fin n) (G : Matrix (Fin 4) (Fin 4) F) (h : i ≠ j) :
    toC (embed2F n i j G) = embedGate2 n i j (G.map (PhaseRing.toComplex (F := F))) h := by
  ext r c
  simp only [toC, embed2F, embedGate2, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp

/-- The index formula of `embed2Z8` is that of `embedGate2`. -/
theorem toC_embed2Z8 (i j : Fin n) (G : Matrix (Fin 4) (Fin 4) Z8) (h : i ≠ j) :
    toC (embed2Z8 n i j G) = embedGate2 n i j (G.map Z8.toComplex) h :=
  toC_embed2F i j G h

/-! ## Gate matrices over a phase ring -/

/-- A one-qubit matrix from its four entries. -/
def mat2 (a b c d : F) : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![a, b], ![c, d]]

/-- The Hadamard gate over `F`. -/
def hadamardF (F : Type) [PhaseData F] : Matrix (Fin 2) (Fin 2) F :=
  mat2 (invSqrt2F F) (invSqrt2F F) (invSqrt2F F) (-invSqrt2F F)

/-- The Pauli X gate over `F`. -/
def pauliXF (F : Type) [PhaseData F] : Matrix (Fin 2) (Fin 2) F := mat2 0 1 1 0

/-- The Pauli Y gate over `F`, with `i = ζ₈²`. -/
def pauliYF (F : Type) [PhaseData F] : Matrix (Fin 2) (Fin 2) F := mat2 0 (-iF F) (iF F) 0

/-- The Pauli Z gate over `F`. -/
def pauliZF (F : Type) [PhaseData F] : Matrix (Fin 2) (Fin 2) F := mat2 1 0 0 (-1)

/-- The phase gate S over `F`: `diag(1, ζ₈²)`. -/
def phaseSF (F : Type) [PhaseData F] : Matrix (Fin 2) (Fin 2) F := mat2 1 0 0 (iF F)

/-- The T gate over `F`: `diag(1, ζ₈)`. -/
def tGateF (F : Type) [PhaseData F] : Matrix (Fin 2) (Fin 2) F := mat2 1 0 0 (zeta8F F)

/-- The T-dagger gate over `F`: `diag(1, ζ₈⁻¹)`. -/
def tDaggerF (F : Type) [PhaseData F] : Matrix (Fin 2) (Fin 2) F := mat2 1 0 0 (conj (zeta8F F))

/-- The rotation `diag(1, z)` over `F`. -/
def phaseGateF [PhaseData F] (z : F) : Matrix (Fin 2) (Fin 2) F := mat2 1 0 0 z

/-- The CNOT gate over `F`. -/
def cnotF (F : Type) [PhaseData F] : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]]

/-- The controlled-Z gate over `F`. -/
def czF (F : Type) [PhaseData F] : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]]

/-- The projector `|0⟩⟨0|` over `F`; reducible, so that `simp` reads its entries through
`mat2`. -/
@[reducible] def proj0F (F : Type) [PhaseData F] : Matrix (Fin 2) (Fin 2) F := mat2 1 0 0 0

/-- The projector `|1⟩⟨1|` over `F`; reducible, so that `simp` reads its entries through
`mat2`. -/
@[reducible] def proj1F (F : Type) [PhaseData F] : Matrix (Fin 2) (Fin 2) F := mat2 0 0 0 1

/-- The outcome projector of a measurement over `F`. -/
@[reducible] def projBF (F : Type) [PhaseData F] (m : Bool) : Matrix (Fin 2) (Fin 2) F :=
  if m then proj1F F else proj0F F

/-- The matrix unit `|i⟩⟨j|` over `F`. -/
def ketF (F : Type) [PhaseData F] (i j : Bool) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun a b => if a = (if i then 1 else 0) ∧ b = (if j then 1 else 0) then 1 else 0

/-- `1/√2` in `Z8`. -/
def invSqrt2 : Z8 := invSqrt2F Z8

/-- The Hadamard gate over `Z8`. -/
def hadamardZ : Matrix (Fin 2) (Fin 2) Z8 := hadamardF Z8

/-- The Pauli X gate over `Z8`. -/
def pauliXZ : Matrix (Fin 2) (Fin 2) Z8 := pauliXF Z8

/-- The Pauli Y gate over `Z8`. -/
def pauliYZ : Matrix (Fin 2) (Fin 2) Z8 := pauliYF Z8

/-- The Pauli Z gate over `Z8`. -/
def pauliZZ : Matrix (Fin 2) (Fin 2) Z8 := pauliZF Z8

/-- The phase gate S over `Z8`. -/
def phaseSZ : Matrix (Fin 2) (Fin 2) Z8 := phaseSF Z8

/-- The T gate over `Z8`. -/
def tGateZ : Matrix (Fin 2) (Fin 2) Z8 := tGateF Z8

/-- The T-dagger gate over `Z8`. -/
def tDaggerZ : Matrix (Fin 2) (Fin 2) Z8 := tDaggerF Z8

/-- The CNOT gate over `Z8`. -/
def cnotZ : Matrix (Fin 4) (Fin 4) Z8 := cnotF Z8

/-- The controlled-Z gate over `Z8`. -/
def czZ : Matrix (Fin 4) (Fin 4) Z8 := czF Z8

/-- The projector `|0⟩⟨0|` over `Z8`. -/
def proj0Z : Matrix (Fin 2) (Fin 2) Z8 := proj0F Z8

/-- The projector `|1⟩⟨1|` over `Z8`. -/
def proj1Z : Matrix (Fin 2) (Fin 2) Z8 := proj1F Z8

/-- The outcome projector of a measurement over `Z8`. -/
def projBZ (m : Bool) : Matrix (Fin 2) (Fin 2) Z8 := if m then proj1Z else proj0Z

/-- The matrix unit `|i⟩⟨j|` over `Z8`. -/
def ketZ (i j : Bool) : Matrix (Fin 2) (Fin 2) Z8 := ketF Z8 i j

/-- The image of `ζ` is `zetaC`. -/
lemma toComplex_zeta : Z8.toComplex Z8.zeta = zetaC := by
  simp [Z8.toComplex_apply, Z8.toComplexFun, Z8.zeta]

/-- The image of `ζ²` is `Complex.I`. -/
lemma toComplex_I : Z8.toComplex ⟨0, 0, 1, 0⟩ = Complex.I := by
  simp [Z8.toComplex_apply, Z8.toComplexFun, zetaC_sq]

/-- The image of `invSqrt2` is `1/√2`. -/
lemma toComplex_invSqrt2 : Z8.toComplex invSqrt2 = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
  toComplex_invSqrt2F (F := Z8)

/-- The image of the conjugate of `ζ` is `exp(-iπ/4)`. -/
lemma toComplex_conj_zeta :
    Z8.toComplex (Z8.conj Z8.zeta) = Complex.exp (-Complex.I * ↑(Real.pi / 4)) := by
  rw [Z8.toComplex_conj, toComplex_zeta, zetaC_eq_exp, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]
  ring

/-- The image of `hadamardF F` is `hadamard`. -/
lemma hadamardF_map [PhaseRing F] :
    (hadamardF F).map (PhaseRing.toComplex (F := F)) = hadamard := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hadamardF, mat2, hadamard, toComplex_invSqrt2F]

/-- The image of `pauliXF F` is `pauliX`. -/
lemma pauliXF_map [PhaseRing F] : (pauliXF F).map (PhaseRing.toComplex (F := F)) = pauliX := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliXF, mat2, pauliX]

/-- The image of `pauliYF F` is `pauliY`. -/
lemma pauliYF_map [PhaseRing F] : (pauliYF F).map (PhaseRing.toComplex (F := F)) = pauliY := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliYF, mat2, pauliY, toComplex_iF]

/-- The image of `pauliZF F` is `pauliZ`. -/
lemma pauliZF_map [PhaseRing F] : (pauliZF F).map (PhaseRing.toComplex (F := F)) = pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliZF, mat2, pauliZ]

/-- The image of `phaseSF F` is `phaseS`. -/
lemma phaseSF_map [PhaseRing F] : (phaseSF F).map (PhaseRing.toComplex (F := F)) = phaseS := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [phaseSF, mat2, phaseS, toComplex_iF]

/-- The image of `tGateF F` is `tGate`. -/
lemma tGateF_map [PhaseRing F] : (tGateF F).map (PhaseRing.toComplex (F := F)) = tGate := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [tGateF, mat2, tGate, toComplex_zeta8F, zetaC_eq_exp, mul_comm]

/-- The image of `tDaggerF F` is `tDaggerGate`. -/
lemma tDaggerF_map [PhaseRing F] :
    (tDaggerF F).map (PhaseRing.toComplex (F := F)) = tDaggerGate := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tDaggerF, mat2, tDaggerGate, toComplex_conj_zeta8F]

/-- The image of `cnotF F` is `cnot`. -/
lemma cnotF_map [PhaseRing F] : (cnotF F).map (PhaseRing.toComplex (F := F)) = cnot := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [cnotF, cnot]

/-- The image of `czF F` is `czGate`. -/
lemma czF_map [PhaseRing F] : (czF F).map (PhaseRing.toComplex (F := F)) = czGate := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [czF, czGate]

/-- The image of `projBF F m` is `QPred.projB m`. -/
lemma projBF_map [PhaseRing F] (m : Bool) :
    (projBF F m).map (PhaseRing.toComplex (F := F)) = QPred.projB m := by
  cases m <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [projBF, proj0F, proj1F, mat2, QPred.projB, proj0, proj1]

/-- The image of `ketF F i j` is `QPred.ket i j`. -/
lemma ketF_map [PhaseRing F] (i j : Bool) :
    (ketF F i j).map (PhaseRing.toComplex (F := F)) = QPred.ket i j := by
  cases i <;> cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [ketF, QPred.ket]

/-- The image of `phaseGateF z` is `rzGate θ` when `z` maps to `exp(iθ)`. -/
lemma phaseGateF_map [PhaseRing F] (z : F) (θ : ℝ)
    (hz : PhaseRing.toComplex (F := F) z = Complex.exp (Complex.I * θ)) :
    (phaseGateF z).map (PhaseRing.toComplex (F := F)) = rzGate θ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [phaseGateF, mat2, rzGate, hz]

/-- The image of `hadamardZ` is `hadamard`. -/
lemma hadamardZ_map : hadamardZ.map Z8.toComplex = hadamard := hadamardF_map (F := Z8)

/-- The image of `pauliXZ` is `pauliX`. -/
lemma pauliXZ_map : pauliXZ.map Z8.toComplex = pauliX := pauliXF_map (F := Z8)

/-- The image of `pauliYZ` is `pauliY`. -/
lemma pauliYZ_map : pauliYZ.map Z8.toComplex = pauliY := pauliYF_map (F := Z8)

/-- The image of `pauliZZ` is `pauliZ`. -/
lemma pauliZZ_map : pauliZZ.map Z8.toComplex = pauliZ := pauliZF_map (F := Z8)

/-- The image of `phaseSZ` is `phaseS`. -/
lemma phaseSZ_map : phaseSZ.map Z8.toComplex = phaseS := phaseSF_map (F := Z8)

/-- The image of `tGateZ` is `tGate`. -/
lemma tGateZ_map : tGateZ.map Z8.toComplex = tGate := tGateF_map (F := Z8)

/-- The image of `tDaggerZ` is `tDaggerGate`. -/
lemma tDaggerZ_map : tDaggerZ.map Z8.toComplex = tDaggerGate := tDaggerF_map (F := Z8)

/-- The image of `cnotZ` is `cnot`. -/
lemma cnotZ_map : cnotZ.map Z8.toComplex = cnot := cnotF_map (F := Z8)

/-- The image of `czZ` is `czGate`. -/
lemma czZ_map : czZ.map Z8.toComplex = czGate := czF_map (F := Z8)

/-- The image of `projBZ m` is `QPred.projB m`. -/
lemma projBZ_map (m : Bool) : (projBZ m).map Z8.toComplex = QPred.projB m := by
  cases m
  · exact projBF_map (F := Z8) false
  · exact projBF_map (F := Z8) true

/-- The image of `ketZ i j` is `QPred.ket i j`. -/
lemma ketZ_map (i j : Bool) : (ketZ i j).map Z8.toComplex = QPred.ket i j :=
  ketF_map (F := Z8) i j

/-! ## Phases -/

/-- The phase `exp(iπb)` as a power of `zeta`, when `b` is a multiple of `1/2^(lvl-1)`;
`none` otherwise. -/
def phaseOf (F : Type) [PhaseData F] (b : ℚ) : Option F :=
  let m := b * 2 ^ (lvl F - 1)
  if m.den = 1 then some (zeta ^ (m.num % 2 ^ lvl F).toNat) else none

/-- **Soundness of `phaseOf`**: its value maps to `exp(iπb)`. -/
theorem phaseOf_sound [PhaseRing F] (b : ℚ) (z : F) (h : phaseOf F b = some z) :
    PhaseRing.toComplex (F := F) z = Complex.exp (Complex.I * (((b : ℝ) * Real.pi : ℝ) : ℂ)) := by
  simp only [phaseOf] at h
  split_ifs at h with hd
  cases h
  have hL : 1 ≤ lvl F := by have := PhaseRing.three_le (F := F); omega
  obtain ⟨L, hL'⟩ : ∃ L, lvl F = L + 1 := ⟨lvl F - 1, by omega⟩
  rw [hL'] at hd ⊢
  simp only [Nat.add_sub_cancel] at hd ⊢
  set m := b * 2 ^ L with hm
  have hnum : (m.num : ℚ) = m := Rat.intCast_num_of_den_eq_one hd
  have hpos : (0 : ℤ) < 2 ^ (L + 1) := by positivity
  set k := (m.num % 2 ^ (L + 1)).toNat with hkdef
  have hk : (k : ℤ) = m.num % 2 ^ (L + 1) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpos.ne')
  set q := m.num / 2 ^ (L + 1) with hq
  have hdiv : m.num = k + 2 ^ (L + 1) * q := by
    rw [hk]
    exact (Int.emod_add_mul_ediv _ _).symm
  have hbq : b = ((k : ℚ) + 2 ^ (L + 1) * q) / 2 ^ L := by
    have h2 : (2 : ℚ) ^ L ≠ 0 := by positivity
    rw [eq_div_iff h2, ← hm, ← hnum, hdiv]
    push_cast
    ring
  have hbC : (b : ℂ) = ((k : ℂ) + 2 ^ (L + 1) * q) / 2 ^ L := by
    rw [hbq]
    push_cast
    ring
  have key : Complex.I * (((b : ℝ) * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I / ((2 ^ (L + 1) : ℕ) : ℂ)) +
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    rw [hbC]
    field_simp
    ring
  rw [map_pow, PhaseRing.toComplex_zeta, hL', rootC, ← Complex.exp_natCast_mul, key, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The matrix of a gate over `F`: `RzQ i ⟨0, b⟩` is `diag(1, e^{iπb})` when `phaseOf`
gives the phase; `none` for `Rz` and for the other `RzQ`. -/
def gateF (F : Type) [PhaseData F] : Gate n → Option (MatF F n)
  | .H i => some (embed1F n i (hadamardF F))
  | .X i => some (embed1F n i (pauliXF F))
  | .Y i => some (embed1F n i (pauliYF F))
  | .Z i => some (embed1F n i (pauliZF F))
  | .T i => some (embed1F n i (tGateF F))
  | .Tdg i => some (embed1F n i (tDaggerF F))
  | .S i => some (embed1F n i (phaseSF F))
  | .CNOT i j => some (if i = j then 1 else embed2F n i j (cnotF F))
  | .CZ i j => some (if i = j then 1 else embed2F n i j (czF F))
  | .Rz _ _ => none
  | .RzQ i a => if a.a = 0 then (phaseOf F a.b).map fun z => embed1F n i (phaseGateF z) else none

/-- A gate with a matrix over `F` has the matrix `gateEmbedding`. -/
theorem gateF_sound [PhaseRing F] (g : Gate n) (G : MatF F n) (h : gateF F g = some G) :
    toC G = gateEmbedding g := by
  cases g with
  | RzQ i a =>
    simp only [gateF] at h
    split_ifs at h with ha
    rcases hp : phaseOf F a.b with _ | z <;> rw [hp] at h <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    have hr : PiLin.toReal a = (a.b : ℝ) * Real.pi := by simp [PiLin.toReal, ha]
    rw [toC_embed1F, phaseGateF_map z _ (phaseOf_sound a.b z hp), gateEmbedding, hr]
  | Rz i θ => simp [gateF] at h
  | CNOT i j =>
    simp only [gateF, Option.some.injEq] at h
    subst h
    simp only [gateEmbedding]
    split_ifs with hij
    · exact toC_oneF
    · simp [toC_embed2F _ _ _ hij, cnotF_map]
  | CZ i j =>
    simp only [gateF, Option.some.injEq] at h
    subst h
    simp only [gateEmbedding]
    split_ifs with hij
    · exact toC_oneF
    · simp [toC_embed2F _ _ _ hij, czF_map]
  | _ =>
    simp only [gateF, Option.some.injEq] at h
    subst h
    simp only [gateEmbedding, toC_embed1F, hadamardF_map, pauliXF_map, pauliYF_map,
      pauliZF_map, phaseSF_map, tGateF_map, tDaggerF_map]

/-- The matrix of a gate over `Z8`. -/
def gateZ8 : Gate n → Option (MatZ n) := gateF Z8

/-- A gate with a matrix over `Z8` has the matrix `gateEmbedding`. -/
theorem gateZ8_sound (g : Gate n) (G : MatZ n) (h : gateZ8 g = some G) :
    toC G = gateEmbedding g :=
  gateF_sound g G h

/-! ## Formulas with rational scalars -/

/-- Quantum predicate formulas with rational scalars: the syntax of `QPred` with `smul` over
    `ℚ`. -/
inductive QPredQ (n : ℕ) : Type where
  | zero : Fin n → QPredQ n
  | one : Fin n → QPredQ n
  | smul : ℚ → QPredQ n → QPredQ n
  | add : QPredQ n → QPredQ n → QPredQ n
  | tensor : QPredQ n → QPredQ n → QPredQ n
  | shift : Bool → Bool → Fin n → QPredQ n → QPredQ n
  | gate : Gate n → QPredQ n → QPredQ n
  | meas : Bool → Fin n → QPredQ n → QPredQ n

namespace QPredQ

/-- The embedding of rational-scalar formulas into `QPred`. -/
def toQPred : QPredQ n → QPred n
  | zero q => .zero q
  | one q => .one q
  | smul c A => .smul (c : ℝ) A.toQPred
  | add A B => .add A.toQPred B.toQPred
  | tensor A B => .tensor A.toQPred B.toQPred
  | shift i j q A => .shift i j q A.toQPred
  | gate g A => .gate g A.toQPred
  | meas m q A => .meas m q A.toQPred

/-- The difference `A - B`. -/
def sub (A B : QPredQ n) : QPredQ n := add A (smul (-1) B)

/-- The embedding commutes with the difference. -/
theorem toQPred_sub (A B : QPredQ n) : (sub A B).toQPred = QPred.sub A.toQPred B.toQPred := by
  simp [sub, toQPred, QPred.sub]

/-- The embedding of `QPredQ` into `QPred` is injective. -/
theorem toQPred_injective : Function.Injective (toQPred : QPredQ n → QPred n) := by
  intro A
  induction A with
  | zero q => intro B h; cases B <;> simp_all [toQPred]
  | one q => intro B h; cases B <;> simp_all [toQPred]
  | smul c A ih => intro B h; cases B <;> simp_all [toQPred]; grind
  | add A B ihA ihB => intro C h; cases C <;> simp_all [toQPred]; grind
  | tensor A B ihA ihB => intro C h; cases C <;> simp_all [toQPred]; grind
  | shift i j q A ih => intro B h; cases B <;> simp_all [toQPred]; grind
  | gate g A ih => intro B h; cases B <;> simp_all [toQPred]; grind
  | meas m q A ih => intro B h; cases B <;> simp_all [toQPred]; grind

/-- A nomial as a formula with rational scalars. -/
def ofNomial : QPred.Nomial n → QPredQ n
  | .zero q => zero q
  | .one q => one q
  | .shift i j q N => shift i j q (ofNomial N)
  | .tensor N M => tensor (ofNomial N) (ofNomial M)
  | .gate g N => gate g (ofNomial N)
  | .meas m q N => meas m q (ofNomial N)

/-- The embedding of `ofNomial N` is the formula of `N`. -/
theorem toQPred_ofNomial : ∀ N : QPred.Nomial n, (ofNomial N).toQPred = N.toQPred
  | .zero q => rfl
  | .one q => rfl
  | .shift i j q N => by simp [ofNomial, toQPred, QPred.Nomial.toQPred, toQPred_ofNomial N]
  | .tensor N M => by
    simp [ofNomial, toQPred, QPred.Nomial.toQPred, toQPred_ofNomial N, toQPred_ofNomial M]
  | .gate g N => by simp [ofNomial, toQPred, QPred.Nomial.toQPred, toQPred_ofNomial N]
  | .meas m q N => by simp [ofNomial, toQPred, QPred.Nomial.toQPred, toQPred_ofNomial N]

end QPredQ

/-! ## Exact evaluation -/

/-- The exact matrix of a formula over `F`, `none` when a gate has no matrix over `F`. -/
def evalF (F : Type) [PhaseData F] [DecidableEq F] : QPredQ n → Option (MatF F n)
  | .zero q => some (embed1F n q (proj0F F))
  | .one q => some (embed1F n q (proj1F F))
  | .smul c A => (evalF F A).map fun M => tab (scaleF c M)
  | .add A B => (evalF F A).bind fun M => (evalF F B).map fun N => tab (M + N)
  | .tensor A B => (evalF F A).bind fun M => (evalF F B).map fun N => tab (mulZ M N)
  | .shift i j q A =>
    (evalF F A).map fun M => conj3 (embed1F n q (ketF F i j)) M (embed1F n q (ketF F j i))
  | .gate g A => (gateF F g).bind fun G => (evalF F A).map fun M => conj3 (adjF G) M G
  | .meas m q A =>
    (evalF F A).map fun M => conj3 (embed1F n q (projBF F m)) M (embed1F n q (projBF F m))

/-- **Soundness of the exact evaluation**: the complex matrix of `evalF F A` is the denotation
    of `A`. -/
theorem evalF_sound [PhaseRing F] [DecidableEq F] : ∀ (A : QPredQ n) (M : MatF F n),
    evalF F A = some M → toC M = QPred.denote A.toQPred
  | .zero q, M, h => by
    simp only [evalF, Option.some.injEq] at h
    subst h
    rw [toC_embed1F, show (proj0F F).map (PhaseRing.toComplex (F := F)) = QPred.projB false from
      projBF_map false]
    simp [QPredQ.toQPred, QPred.denote, QPred.projB_false]
  | .one q, M, h => by
    simp only [evalF, Option.some.injEq] at h
    subst h
    rw [toC_embed1F, show (proj1F F).map (PhaseRing.toComplex (F := F)) = QPred.projB true from
      projBF_map true]
    simp [QPredQ.toQPred, QPred.denote, QPred.projB_true]
  | .smul c A, M, h => by
    rcases hA : evalF F A with _ | M'
    · simp [evalF, hA] at h
    · simp only [evalF, hA, Option.map_some, Option.some.injEq] at h
      subst h
      rw [tab_eq, toC_scaleF, evalF_sound A M' hA]
      rfl
  | .add A B, M, h => by
    rcases hA : evalF F A with _ | MA <;> rcases hB : evalF F B with _ | MB <;>
      simp only [evalF, hA, hB, Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [tab_eq, toC_addF, evalF_sound A MA hA, evalF_sound B MB hB]
    rfl
  | .tensor A B, M, h => by
    rcases hA : evalF F A with _ | MA <;> rcases hB : evalF F B with _ | MB <;>
      simp only [evalF, hA, hB, Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [tab_eq, mulZ_eq, toC_mulF, evalF_sound A MA hA, evalF_sound B MB hB]
    rfl
  | .shift i j q A, M, h => by
    rcases hA : evalF F A with _ | M' <;>
      simp only [evalF, hA, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h
    subst h
    rw [conj3_eq, toC_mulF, toC_mulF, toC_embed1F, toC_embed1F, ketF_map, ketF_map,
      evalF_sound A M' hA]
    rfl
  | .gate g A, M, h => by
    rcases hG : gateF F g with _ | G <;> rcases hA : evalF F A with _ | M' <;>
      simp only [evalF, hG, hA, Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some, reduceCtorEq, Option.some.injEq] at h
    subst h
    rw [conj3_eq, toC_mulF, toC_mulF, toC_adjF, gateF_sound g G hG, evalF_sound A M' hA]
    rfl
  | .meas m q A, M, h => by
    rcases hA : evalF F A with _ | M' <;>
      simp only [evalF, hA, Option.map_none, Option.map_some, reduceCtorEq,
        Option.some.injEq] at h
    subst h
    rw [conj3_eq, toC_mulF, toC_mulF, toC_embed1F, projBF_map, evalF_sound A M' hA]
    rfl

/-- The exact matrix of a formula over `Z8`. -/
def evalZ8 : QPredQ n → Option (MatZ n) := evalF Z8

/-- **Soundness of the exact evaluation** over `Z8`. -/
theorem evalZ8_sound (A : QPredQ n) (M : MatZ n) (h : evalZ8 A = some M) :
    toC M = QPred.denote A.toQPred :=
  evalF_sound A M h

/-! ## The entailment check -/

/-- Exact LDL elimination with the Schur complement tabulated at each step; it computes
    `psdElim`. -/
def psdElimT [PhaseData F] [DecidableEq F] : (k : ℕ) → (Fin k → Fin k → F) → Bool
  | 0, _ => true
  | k + 1, T =>
    match sign (T 0 0) with
    | .pos =>
      psdElimT k (tab (Matrix.of fun i j => T 0 0 * T i.succ j.succ - T i.succ 0 * T 0 j.succ))
    | .zero =>
      decide (∀ j : Fin k, T 0 j.succ = 0) &&
        psdElimT k (tab (Matrix.of fun i j => T i.succ j.succ))
    | .neg => false

/-- The tabulated elimination agrees with `psdElim`. -/
theorem psdElimT_eq [PhaseData F] [DecidableEq F] :
    ∀ (k : ℕ) (T : Fin k → Fin k → F), psdElimT k T = psdElim k T
  | 0, _ => rfl
  | k + 1, T => by
    unfold psdElimT
    rw [psdElim.eq_def]
    cases hs : sign (T 0 0)
    · simp only [hs, tab_eq]; congr 1; exact psdElimT_eq k _
    · simp only [hs]
    · simp only [hs, tab_eq]; exact psdElimT_eq k _

/-- The check of `A ⇒ B` over `F`: the exact matrix of `B - A` is Hermitian and passes the
    elimination, which is `psdCheck` with tabulated Schur complements. -/
def checkEntailsF (F : Type) [PhaseData F] [DecidableEq F] (A B : QPredQ n) : Bool :=
  match evalF F (QPredQ.sub B A) with
  | some M => hermCheck M && psdElimT (2 ^ n) M
  | none => false

/-- **Soundness of the check**: a passing check gives `A ⇒ B` in the Löwner order, with no
    well-formedness hypothesis. -/
theorem entails_of_checkEntailsF [PhaseRing F] [DecidableEq F] {A B : QPredQ n}
    (h : checkEntailsF F A B = true) : QPred.Entails A.toQPred B.toQPred := by
  unfold checkEntailsF at h
  rcases hE : evalF F (QPredQ.sub B A) with _ | M
  · simp [hE] at h
  · rw [hE] at h
    have hc : psdCheck (2 ^ n) M = true :=
      (congrArg (fun b => hermCheck M && b) (psdElimT_eq (2 ^ n) M).symm).trans h
    have hs := (psdCheck_sound _ M hc).2
    have he := evalF_sound _ M hE
    rw [QPredQ.toQPred_sub] at he
    unfold QPred.Entails QPred.Positive
    rw [← he]
    exact hs

/-- The check of `A ⇒ B` over `Z8`. -/
def checkEntails (A B : QPredQ n) : Bool := checkEntailsF Z8 A B

/-- **Soundness of the check** over `Z8`. -/
theorem entails_of_checkEntails {A B : QPredQ n} (h : checkEntails A B = true) :
    QPred.Entails A.toQPred B.toQPred :=
  entails_of_checkEntailsF h

/-! ## Example 4.1 of the paper on two qubits -/

/-- `D = P₀₀ + P₁₁` with rational scalars. -/
def parityQ (c t : Fin n) : QPredQ n :=
  .add (.tensor (.zero c) (.zero t)) (.tensor (.one c) (.one t))

/-- `I_q = 0_q + 1_q` with rational scalars. -/
def IqQ (q : Fin n) : QPredQ n := .add (.zero q) (.one q)

/-- `E⁺ + E⁻` of Example 4.1 with rational scalars. -/
def bellSumQ (c t : Fin n) : QPredQ n :=
  .add (.ofNomial (QPred.bellPlus c t)) (.ofNomial (QPred.bellMinus c t))

/-- The embedding of `parityQ` is `QPred.parity`. -/
theorem toQPred_parityQ (c t : Fin n) : (parityQ c t).toQPred = QPred.parity c t := by
  simp [parityQ, QPredQ.toQPred, QPred.parity]

/-- The embedding of `IqQ` is `QPred.Iq`. -/
theorem toQPred_IqQ (q : Fin n) : (IqQ q).toQPred = QPred.Iq q := by
  simp [IqQ, QPredQ.toQPred, QPred.Iq]

/-- The embedding of `bellSumQ` is the sum of the two Bell-state predicates. -/
theorem toQPred_bellSumQ (c t : Fin n) :
    (bellSumQ c t).toQPred = .add (QPred.bellPlus c t).toQPred (QPred.bellMinus c t).toQPred := by
  simp only [bellSumQ, QPredQ.toQPred, QPredQ.toQPred_ofNomial]

/-- **Example 4.1** on two qubits, by the exact check: `E⁺ + E⁻ ≡ D`. -/
theorem equiv_bell_sum_two :
    QPred.Equiv (.add (QPred.bellPlus (0 : Fin 2) 1).toQPred (QPred.bellMinus 0 1).toQPred)
      (QPred.parity 0 1) := by
  have h₁ := entails_of_checkEntails (A := bellSumQ (0 : Fin 2) 1) (B := parityQ 0 1)
    (by decide +kernel)
  have h₂ := entails_of_checkEntails (A := parityQ (0 : Fin 2) 1) (B := bellSumQ 0 1)
    (by decide +kernel)
  rw [toQPred_bellSumQ, toQPred_parityQ] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **Example 4.1** on two qubits, by the exact check: `E⁺ ⇒ D`. -/
theorem entails_bellPlus_parity_two :
    QPred.Entails (QPred.bellPlus (0 : Fin 2) 1).toQPred (QPred.parity 0 1) := by
  have h := entails_of_checkEntails (A := QPredQ.ofNomial (QPred.bellPlus (0 : Fin 2) 1))
    (B := parityQ 0 1) (by decide +kernel)
  rwa [QPredQ.toQPred_ofNomial, toQPred_parityQ] at h

/-- **Example 4.1** on two qubits, by the exact check: `D ⇒ I ⊗ I`. -/
theorem entails_parity_Iq_two :
    QPred.Entails (QPred.parity (0 : Fin 2) 1) (.tensor (QPred.Iq 0) (QPred.Iq 1)) := by
  have h := entails_of_checkEntails (A := parityQ (0 : Fin 2) 1)
    (B := .tensor (IqQ 0) (IqQ 1)) (by decide +kernel)
  rwa [toQPred_parityQ, QPredQ.toQPred, toQPred_IqQ, toQPred_IqQ] at h

/-! ## Weakest preconditions -/

/-- The zero formula, `0 · 0_0`. It needs a qubit to exist. -/
def zeroQ [NeZero n] : QPred n := .smul 0 (.zero 0)

/-- The syntactic weakest precondition of a `QPL` program at an outcome-indexed
    postcondition: `gate g k` is `U_g† (wp k) U_g`, `meas i kt kf` is the sum of the
    measurements of outcomes `true` and `false` of the two weakest preconditions, `fail` is
    the zero formula. -/
def wpQ [NeZero n] {α : Type} : QPL n α → (α → QPred n) → QPred n
  | .ret a, Q => Q a
  | .gate g k, Q => .gate g (wpQ k Q)
  | .meas i kt kf, Q => .add (.meas true i (wpQ kt Q)) (.meas false i (wpQ kf Q))
  | .fail, _ => zeroQ

section WP

variable [NeZero n] {α : Type}

/-- The zero formula denotes the zero matrix. -/
theorem denote_zeroQ : QPred.denote (zeroQ : QPred n) = 0 := by
  simp [zeroQ, QPred.denote]

/-- `ret` case of `wpQPL` on matrices. -/
theorem denote_wpQ_ret (a : α) (Q : α → QPred n) :
    QPred.denote (wpQ (.ret a) Q) = QPred.denote (Q a) := by
  simp [wpQ]

/-- `fail` case of `wpQPL` on matrices. -/
theorem denote_wpQ_fail (Q : α → QPred n) :
    QPred.denote (wpQ (.fail : QPL n α) Q) = 0 := by
  simp [wpQ, denote_zeroQ]

/-- Gate case of `wpQPL` on matrices: `U_g† M U_g`. -/
theorem denote_wpQ_gate (g : Gate n) (k : QPL n α) (Q : α → QPred n) :
    QPred.denote (wpQ (.gate g k) Q) =
      (gateEmbedding g)ᴴ * QPred.denote (wpQ k Q) * gateEmbedding g := by
  simp [wpQ, QPred.denote]

/-- Measurement case of `wpQPL` on matrices: the sum over the outcomes `b` of
    `P_b M_b P_b` with `P_b` the projector of qubit `i` onto `|b⟩`. -/
theorem denote_wpQ_meas (i : Fin n) (kt kf : QPL n α) (Q : α → QPred n) :
    QPred.denote (wpQ (.meas i kt kf) Q) =
      ∑ b : Bool, embedGate1 n i (QPred.projB b) *
        QPred.denote (wpQ (if b then kt else kf) Q) * embedGate1 n i (QPred.projB b) := by
  rw [Fintype.sum_bool]
  simp [wpQ, QPred.denote]

/-- The outcome projector `QPred.projB` is the projector `qubitProj` of `QPL`. -/
theorem projB_eq_qubitProj (b : Bool) : QPred.projB b = QPL.qubitProj b := by
  cases b <;> ext a c <;> fin_cases a <;> fin_cases c <;>
    simp [QPred.projB, QPL.qubitProj, proj0, proj1]

/-- The weakest precondition on rational-scalar formulas. -/
def wpQQ {α : Type} : QPL n α → (α → QPredQ n) → QPredQ n
  | .ret a, Q => Q a
  | .gate g k, Q => .gate g (wpQQ k Q)
  | .meas i kt kf, Q => .add (.meas true i (wpQQ kt Q)) (.meas false i (wpQQ kf Q))
  | .fail, _ => .smul 0 (.zero 0)

/-- `wpQQ` embeds to `wpQ`. -/
theorem toQPred_wpQQ : ∀ (p : QPL n α) (Q : α → QPredQ n),
    (wpQQ p Q).toQPred = wpQ p fun a => (Q a).toQPred
  | .ret a, Q => by simp [wpQQ, wpQ]
  | .gate g k, Q => by simp [wpQQ, wpQ, QPredQ.toQPred, toQPred_wpQQ k Q]
  | .meas i kt kf, Q => by simp [wpQQ, wpQ, QPredQ.toQPred, toQPred_wpQQ kt Q, toQPred_wpQQ kf Q]
  | .fail, Q => by simp [wpQQ, wpQ, QPredQ.toQPred, zeroQ]

end WP

/-- **Weakest precondition of `prepareBell`**: the Bell parity predicate is implied by
    `|00⟩⟨00|`, by the exact check. -/
theorem entails_prepareBell_parity :
    QPred.Entails (.tensor (.zero 0) (.zero 1))
      (wpQ QPL.prepareBell fun _ => QPred.parity (0 : Fin 2) 1) := by
  have h := entails_of_checkEntails (A := .tensor (.zero 0) (.zero (1 : Fin 2)))
    (B := wpQQ QPL.prepareBell fun _ => parityQ 0 1) (by decide +kernel)
  rwa [QPredQ.toQPred, toQPred_wpQQ] at h

/-! ## One Grover iteration on two qubits -/

/-- One Grover iteration on two qubits with the oracle `CZ`: Hadamards, the oracle, and the
    diffusion `H H X X CZ X X H H`. -/
def grover2 : QPL 2 Unit :=
  .gate (.H 0) (.gate (.H 1) (.gate (.CZ 0 1)
    (.gate (.H 0) (.gate (.H 1) (.gate (.X 0) (.gate (.X 1) (.gate (.CZ 0 1)
    (.gate (.X 0) (.gate (.X 1) (.gate (.H 0) (.gate (.H 1) (.ret ()))))))))))))

/-- One Grover iteration finds the marked item: `|00⟩⟨00|` entails the pullback of
    `|11⟩⟨11|` through the program. -/
theorem entails_grover_two :
    QPred.Entails (.tensor (.zero 0) (.zero 1))
      (wpQ grover2 fun _ => QPred.tensor (.one (0 : Fin 2)) (.one 1)) := by
  have h := entails_of_checkEntails (A := .tensor (.zero 0) (.zero (1 : Fin 2)))
    (B := wpQQ grover2 fun _ => .tensor (.one 0) (.one 1)) (by decide +kernel)
  rwa [QPredQ.toQPred, toQPred_wpQQ] at h

/-- The converse entailment fails: `|11⟩⟨11|` does not entail the pullback of `|11⟩⟨11|`. -/
theorem checkEntails_grover_two_converse :
    checkEntails (.tensor (.one (0 : Fin 2)) (.one 1))
      (wpQQ grover2 fun _ => .tensor (.one 0) (.one 1)) = false := by
  decide +kernel

/-! ## Phases beyond the eighth roots of unity -/

example : phaseOf Z8 (1 / 4) = some (zeta ^ 1) := by decide +kernel
example : phaseOf Z8 (1 / 8) = none := by decide +kernel
example : phaseOf Z16 (1 / 8) = some (zeta ^ 1) := by decide +kernel
example : phaseOf Z32 (-1 / 16) = some (zeta ^ 31) := by decide +kernel

/-- A rotation by `π/8` fixes `|0⟩⟨0|`, checked over `Z16`. -/
theorem entails_rzQ_pi_div_eight :
    QPred.Entails (QPred.zero (0 : Fin 1)) (.gate (.RzQ 0 ⟨0, 1 / 8⟩) (.zero 0)) :=
  entails_of_checkEntailsF (F := Z16) (A := .zero 0) (B := .gate (.RzQ 0 ⟨0, 1 / 8⟩) (.zero 0))
    (by decide +kernel)

end CatCrypt.Quantum.QPredCheck
