/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.GottesmanKnill

/-!
# Pauli polynomials and the decision of their identities

Signed Pauli strings `iᵏ X(x) Z(z)` are closed under products: moving `Z(z)` past `X(x')`
contributes the sign `(-1)^{z · x'}`, so `iᵏ X(x) Z(z) · iᵏ' X(x') Z(z')` is the string with
phase `k + k' + 2 z · x'` and bits `x + x'`, `z + z'`. They are closed under conjugation by the
Clifford gates `H`, `S`, `CNOT`, `X`, `Y`, `Z` and `CZ`: the last four are products of the first
three (`Z = S S`, `X = H Z H`, `Y = i X Z`, `CZ(c, t) = H_t CNOT(c, t) H_t`), and conjugation by a
product is the composite of the conjugations.

A Pauli polynomial is a list of Pauli strings with Gaussian-rational coefficients. Its matrix is
the sum of the scaled matrices of its strings. Products and Clifford conjugation act on the list,
and two polynomials have the same matrix when the collection of like strings of their difference
leaves only zero coefficients, a decidable condition on the lists. The identities of the
relational predicates of qubit protocols (the qubit quantum equality `(3 + XX + YY + ZZ)/4`,
the Bell projector `(1 + XX)(1 − ZZ)/4`, the computational-basis projectors `(1 ± Z)/2`) are
decided this way by `pauli_poly`, without computing matrix entries.

## Main definitions

* `PauliStr.mul` — the product of two Pauli strings.
* `IsClifford g`, `PauliStr.conjCliff g` — the Clifford gates and their conjugation update.
* `PauliPoly n` — Pauli polynomials; `PauliPoly.mat`, `PauliPoly.mul`, `PauliPoly.collect`,
  `PauliPoly.conjCircuit`.
* `PauliPoly.zProj`, `PauliPoly.qeq`, `PauliPoly.bell` — the basic predicates.

## Main results

* `PauliStr.mat_mul` — `(P.mul Q).mat = P.mat * Q.mat`.
* `conj_cliff` — `U_g P U_g† = (P.conjCliff g).mat` for every Clifford gate.
* `PauliPoly.mat_mul`, `PauliPoly.mat_collect`, `PauliPoly.mat_conjCircuit`.
* `PauliPoly.mat_eq_of_isZero` — the decision procedure is sound; `pauli_poly` applies it.
* `qeq_mul_qeq_two`, `qeq_mul_bell_two` — the two-qubit quantum equality is a projector and
  contains the Bell state.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.GateUnitarity
open CatCrypt.Quantum.Programs.Qubit
open CatCrypt.Quantum.ControlledGates
open CatCrypt.Quantum.QFT (listMatrix listMatrix_nil listMatrix_cons)

noncomputable section

namespace CatCrypt.Quantum.GottesmanKnill

variable {n : ℕ}

/-! ## Products of Pauli strings -/

/-- `Z_q^a` moves past `X(x)` with the sign `(-1)^{a · x_q}`. -/
theorem Zq_pow_mul_pwX (q : Fin n) (a : ZMod 2) (x : Fin n → ZMod 2) :
    Zq q ^ a.val * pw Xq x
      = Complex.I ^ (2 * ((a.val * (x q).val : ℕ) : ZMod 4)).val • (pw Xq x * Zq q ^ a.val) := by
  have hc : Commute (Zq q ^ a.val) (pw Xq (Function.update x q 0)) :=
    (commute_pw _ fun i hi =>
      commute_embedGate1 (Or.inl (update_zero_ne hi).symm)).pow_left _
  rw [pwX_split x q, ← mul_assoc, hc.eq, mul_assoc, Zq_pow_mul_Xq_pow, Matrix.mul_smul,
    ← mul_assoc]

/-- The sign exponent `z · x` of moving `Z(z)` past `X(x)`, over a list of qubits. -/
def zxDot (z x : Fin n → ZMod 2) (l : List (Fin n)) : ℕ :=
  (l.map fun i => (z i).val * (x i).val).sum

theorem zxDot_cons (z x : Fin n → ZMod 2) (i : Fin n) (l : List (Fin n)) :
    zxDot z x (i :: l) = (z i).val * (x i).val + zxDot z x l := by
  simp [zxDot]

/-- `Z(z)` moves past `X(x)` with the sign `(-1)^{z · x}`, over a list of qubits. -/
theorem prodZ_mul_pwX (z x : Fin n → ZMod 2) : ∀ l : List (Fin n),
    (l.map fun i => Zq i ^ (z i).val).prod * pw Xq x
      = Complex.I ^ (2 * ((zxDot z x l : ℕ) : ZMod 4)).val
          • (pw Xq x * (l.map fun i => Zq i ^ (z i).val).prod)
  | [] => by simp [zxDot]
  | i :: l => by
    simp only [List.map_cons, List.prod_cons, zxDot_cons]
    rw [mul_assoc, prodZ_mul_pwX z x l, Matrix.mul_smul, ← mul_assoc, Zq_pow_mul_pwX,
      Matrix.smul_mul, smul_smul, ← I_pow_val_add, mul_assoc]
    congr 3
    push_cast
    ring

/-- The product of two Pauli strings. -/
def PauliStr.mul (P Q : PauliStr n) : PauliStr n :=
  ⟨P.ph + Q.ph + 2 * ((zxDot P.z Q.x (List.finRange n) : ℕ) : ZMod 4), P.x + Q.x, P.z + Q.z⟩

/-- **The product of Pauli strings** is the Pauli string of `PauliStr.mul`. -/
theorem PauliStr.mat_mul (P Q : PauliStr n) : (P.mul Q).mat = P.mat * Q.mat := by
  have key : pw Zq P.z * pw Xq Q.x
      = Complex.I ^ (2 * ((zxDot P.z Q.x (List.finRange n) : ℕ) : ZMod 4)).val
          • (pw Xq Q.x * pw Zq P.z) :=
    prodZ_mul_pwX P.z Q.x _
  have h2 : (pw Xq P.x * pw Zq P.z) * (pw Xq Q.x * pw Zq Q.z)
      = Complex.I ^ (2 * ((zxDot P.z Q.x (List.finRange n) : ℕ) : ZMod 4)).val
          • (pw Xq P.x * pw Xq Q.x * (pw Zq P.z * pw Zq Q.z)) := by
    calc _ = pw Xq P.x * (pw Zq P.z * pw Xq Q.x) * pw Zq Q.z := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [key, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  simp only [PauliStr.mat, PauliStr.mul]
  rw [pw_add commute_Xq Xq_mul_self, pw_add commute_Zq Zq_mul_self, I_pow_val_add, I_pow_val_add,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, h2, smul_smul]

/-! ## Clifford gates -/

/-- `g` is a Clifford gate of the simulator: `H`, `S`, `X`, `Y`, `Z`, or `CNOT`, `CZ` on two
    distinct qubits. -/
def IsClifford : Gate n → Prop
  | .H _ | .S _ | .X _ | .Y _ | .Z _ => True
  | .CNOT c t | .CZ c t => c ≠ t
  | _ => False

/-- The conjugation update of a Clifford gate: `H`, `S` and `CNOT` by `conjGate`, and the
    others through their decompositions `Z = S S`, `X = H Z H`, `Y = i X Z`,
    `CZ(c, t) = H_t CNOT(c, t) H_t` (the update of a product applies the right factor first). -/
def PauliStr.conjCliff : Gate n → PauliStr n → PauliStr n
  | .Z q, P => (P.conjGate (.S q)).conjGate (.S q)
  | .X q, P => ((((P.conjGate (.H q)).conjGate (.S q)).conjGate (.S q))).conjGate (.H q)
  | .Y q, P => (((((((P.conjGate (.S q)).conjGate (.S q)).conjGate (.H q)).conjGate (.S q)).conjGate
      (.S q)).conjGate (.H q)))
  | .CZ c t, P => ((P.conjGate (.H t)).conjGate (.CNOT c t)).conjGate (.H t)
  | g, P => P.conjGate g

/-- Conjugation by a product is the composite of the conjugations. -/
theorem conj_mul (A B M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (A * B) * M * (A * B)ᴴ = A * (B * M * Bᴴ) * Aᴴ := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Conjugation by an embedded gate matrix of the `H`, `S`, `CNOT` fragment. -/
theorem conj_embed {g : Gate n} (hg : IsHSC g) (P : PauliStr n) :
    gateEmbedding g * P.mat * (gateEmbedding g)ᴴ = (P.conjGate g).mat :=
  conj_gate hg P

theorem pauliY_eq : pauliY = Complex.I • (pauliX * pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, pauliX, pauliZ]

/-- Conjugation by a unit multiple of a matrix is conjugation by the matrix. -/
theorem conj_smul_of_unit {c : ℂ} (hc : star c * c = 1)
    (A M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (c • A) * M * (c • A)ᴴ = A * M * Aᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_comm, hc, one_smul]

theorem gateEmbedding_Z (q : Fin n) :
    gateEmbedding (Gate.Z q) = gateEmbedding (Gate.S q) * gateEmbedding (Gate.S q) := by
  show embedGate1 n q pauliZ = embedGate1 n q phaseS * embedGate1 n q phaseS
  rw [embedGate1_mul, phaseS_sq_eq_pauliZ]

theorem gateEmbedding_X (q : Fin n) :
    gateEmbedding (Gate.X q)
      = gateEmbedding (Gate.H q) * (gateEmbedding (Gate.Z q) * gateEmbedding (Gate.H q)) := by
  show embedGate1 n q pauliX = embedGate1 n q hadamard * (embedGate1 n q pauliZ
    * embedGate1 n q hadamard)
  rw [embedGate1_mul, embedGate1_mul, ← Matrix.mul_assoc, hadamard_pauliZ_hadamard]

theorem gateEmbedding_Y (q : Fin n) :
    gateEmbedding (Gate.Y q)
      = Complex.I • (gateEmbedding (Gate.X q) * gateEmbedding (Gate.Z q)) := by
  show embedGate1 n q pauliY = Complex.I • (embedGate1 n q pauliX * embedGate1 n q pauliZ)
  rw [embedGate1_mul, ← embedGate1_smul, pauliY_eq]

theorem gateEmbedding_CZ {c t : Fin n} (hct : c ≠ t) :
    gateEmbedding (Gate.CZ c t)
      = gateEmbedding (Gate.H t) * (gateEmbedding (Gate.CNOT c t) * gateEmbedding (Gate.H t)) := by
  have h := hadamard_czGate_hadamard hct
  have hH := embedGate1_hadamard_mul_self (n := n) t
  show (if h : c = t then 1 else embedGate2 n c t czGate h) = embedGate1 n t hadamard
    * ((if h : c = t then 1 else embedGate2 n c t cnot h) * embedGate1 n t hadamard)
  rw [dite_eq_right hct, dite_eq_right hct, ← h]
  simp only [← Matrix.mul_assoc, hH, Matrix.one_mul]
  rw [Matrix.mul_assoc, hH, Matrix.mul_one]

/-- **Clifford conjugation.** `U_g P U_g† = (P.conjCliff g).mat` for every Clifford gate. -/
theorem conj_cliff {g : Gate n} (hg : IsClifford g) (P : PauliStr n) :
    gateEmbedding g * P.mat * (gateEmbedding g)ᴴ = (P.conjCliff g).mat := by
  have hS : ∀ (q : Fin n) (Q : PauliStr n), gateEmbedding (Gate.S q) * Q.mat
      * (gateEmbedding (Gate.S q))ᴴ = (Q.conjGate (Gate.S q)).mat := fun q Q =>
    conj_gate (g := Gate.S q) trivial Q
  have hH : ∀ (q : Fin n) (Q : PauliStr n), gateEmbedding (Gate.H q) * Q.mat
      * (gateEmbedding (Gate.H q))ᴴ = (Q.conjGate (Gate.H q)).mat := fun q Q =>
    conj_gate (g := Gate.H q) trivial Q
  have hZ : ∀ (q : Fin n) (Q : PauliStr n), gateEmbedding (Gate.Z q) * Q.mat
      * (gateEmbedding (Gate.Z q))ᴴ = (Q.conjCliff (Gate.Z q)).mat := fun q Q => by
    rw [gateEmbedding_Z, conj_mul, hS, hS]
    rfl
  have hX : ∀ (q : Fin n) (Q : PauliStr n), gateEmbedding (Gate.X q) * Q.mat
      * (gateEmbedding (Gate.X q))ᴴ = (Q.conjCliff (Gate.X q)).mat := fun q Q => by
    rw [gateEmbedding_X, conj_mul, conj_mul, hH, hZ, hH]
    rfl
  cases g with
  | H q => exact hH q P
  | S q => exact hS q P
  | CNOT c t => exact conj_gate (g := Gate.CNOT c t) hg P
  | Z q => exact hZ q P
  | X q => exact hX q P
  | Y q =>
    have hI : star Complex.I * Complex.I = 1 := by
      rw [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
    rw [gateEmbedding_Y, conj_smul_of_unit hI, conj_mul, hZ, hX]
    rfl
  | CZ c t =>
    rw [gateEmbedding_CZ hg, conj_mul, conj_mul, hH, conj_gate (g := Gate.CNOT c t) hg, hH]
    rfl
  | T _ | Tdg _ | Rz _ _ | RzQ _ _ => exact hg.elim

/-- The conjugation update of a circuit, gate by gate (head gate first). -/
def PauliStr.conjCliffCircuit (P : PauliStr n) (C : List (Gate n)) : PauliStr n :=
  C.foldl (fun P g => P.conjCliff g) P

/-- **Gottesman–Knill for Clifford circuits.** -/
theorem gottesman_knill_cliff : ∀ (C : List (Gate n)) (P : PauliStr n), (∀ g ∈ C, IsClifford g) →
    listMatrix C * P.mat * (listMatrix C)ᴴ = (P.conjCliffCircuit C).mat
  | [], P, _ => by simp [PauliStr.conjCliffCircuit, listMatrix_nil]
  | g :: C, P, h => by
    rw [listMatrix_cons, Matrix.conjTranspose_mul]
    calc listMatrix C * gateEmbedding g * P.mat * ((gateEmbedding g)ᴴ * (listMatrix C)ᴴ)
        = listMatrix C * (gateEmbedding g * P.mat * (gateEmbedding g)ᴴ) * (listMatrix C)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = ((P.conjCliff g).conjCliffCircuit C).mat := by
          rw [conj_cliff (h g List.mem_cons_self),
            gottesman_knill_cliff C _ fun g' hg' => h g' (List.mem_cons_of_mem g hg')]

/-! ## Gaussian rationals -/

/-- The complex number `a + b i` of a pair of rationals. -/
def gaussC (c : ℚ × ℚ) : ℂ := (c.1 : ℂ) + (c.2 : ℂ) * Complex.I

/-- The product of Gaussian rationals. -/
def gaussMul (c d : ℚ × ℚ) : ℚ × ℚ := (c.1 * d.1 - c.2 * d.2, c.1 * d.2 + c.2 * d.1)

/-- The sum of Gaussian rationals. -/
def gaussAdd (c d : ℚ × ℚ) : ℚ × ℚ := (c.1 + d.1, c.2 + d.2)

/-- The power `iᵏ` as a Gaussian rational. -/
def iPowQ (k : ZMod 4) : ℚ × ℚ :=
  match k.val with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | _ => (0, -1)

theorem gaussC_mul (c d : ℚ × ℚ) : gaussC (gaussMul c d) = gaussC c * gaussC d := by
  simp only [gaussC, gaussMul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem gaussC_add (c d : ℚ × ℚ) : gaussC (gaussAdd c d) = gaussC c + gaussC d := by
  simp only [gaussC, gaussAdd]
  push_cast
  ring

theorem gaussC_iPowQ (k : ZMod 4) : gaussC (iPowQ k) = Complex.I ^ k.val := by
  fin_cases k
  · show gaussC (1, 0) = Complex.I ^ 0
    simp [gaussC]
  · show gaussC (0, 1) = Complex.I ^ 1
    simp [gaussC]
  · show gaussC (-1, 0) = Complex.I ^ 2
    simp [gaussC, Complex.I_sq]
  · show gaussC (0, -1) = Complex.I ^ 3
    simp [gaussC, pow_succ]

/-! ## Pauli polynomials -/

/-- A Pauli polynomial: a list of Gaussian-rational coefficients and Pauli strings. -/
abbrev PauliPoly (n : ℕ) := List ((ℚ × ℚ) × PauliStr n)

namespace PauliPoly

/-- The matrix of a Pauli polynomial: the sum of its scaled strings. -/
def mat (p : PauliPoly n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (p.map fun t => gaussC t.1 • t.2.mat).sum

@[simp] theorem mat_nil : mat ([] : PauliPoly n) = 0 := rfl

@[simp] theorem mat_cons (t : (ℚ × ℚ) × PauliStr n) (p : PauliPoly n) :
    mat (t :: p) = gaussC t.1 • t.2.mat + mat p := by
  simp [mat]

@[simp] theorem mat_append (p q : PauliPoly n) : mat (p ++ q) = mat p + mat q := by
  simp [mat]

/-- The product of Pauli polynomials. -/
def mul (p q : PauliPoly n) : PauliPoly n :=
  p.flatMap fun s => q.map fun t => (gaussMul s.1 t.1, s.2.mul t.2)

theorem mat_map_mul (s : (ℚ × ℚ) × PauliStr n) (q : PauliPoly n) :
    mat (q.map fun t => (gaussMul s.1 t.1, s.2.mul t.2)) = (gaussC s.1 • s.2.mat) * mat q := by
  induction q with
  | nil => simp
  | cons t q ih =>
    simp only [List.map_cons, mat_cons, ih, PauliStr.mat_mul, gaussC_mul, mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (gaussC t.1)]

/-- **Products.** -/
theorem mat_mul (p q : PauliPoly n) : (mul p q).mat = p.mat * q.mat := by
  induction p with
  | nil => simp [mul]
  | cons s p ih =>
    simp only [mul, List.flatMap_cons, mat_append, mat_cons, add_mul] at ih ⊢
    rw [mat_map_mul, ih]

/-- A scalar multiple of a Pauli polynomial. -/
def smul (c : ℚ × ℚ) (p : PauliPoly n) : PauliPoly n := p.map fun t => (gaussMul c t.1, t.2)

theorem mat_smul (c : ℚ × ℚ) (p : PauliPoly n) : (smul c p).mat = gaussC c • p.mat := by
  induction p with
  | nil => simp [smul]
  | cons t p ih =>
    simp only [smul, List.map_cons, mat_cons] at ih ⊢
    rw [ih, gaussC_mul, smul_add, smul_smul]

/-- The conjugate of a Pauli polynomial by a Clifford circuit, string by string. -/
def conjCircuit (p : PauliPoly n) (C : List (Gate n)) : PauliPoly n :=
  p.map fun t => (t.1, t.2.conjCliffCircuit C)

/-- **Clifford conjugation.** -/
theorem mat_conjCircuit (p : PauliPoly n) {C : List (Gate n)} (hC : ∀ g ∈ C, IsClifford g) :
    listMatrix C * p.mat * (listMatrix C)ᴴ = (conjCircuit p C).mat := by
  induction p with
  | nil => simp [conjCircuit]
  | cons t p ih =>
    simp only [conjCircuit, List.map_cons, mat_cons] at ih ⊢
    rw [Matrix.mul_add, Matrix.add_mul, ih, Matrix.mul_smul, Matrix.smul_mul,
      gottesman_knill_cliff C t.2 hC]

/-! ## Collection of like strings -/

/-- The bits of a Pauli string, as lists. -/
def key (P : PauliStr n) : List (ZMod 2) × List (ZMod 2) := (List.ofFn P.x, List.ofFn P.z)

/-- Add the term `c P` to a polynomial, merging it into a string with the same bits. -/
def addTerm (c : ℚ × ℚ) (P : PauliStr n) : PauliPoly n → PauliPoly n
  | [] => [(c, P)]
  | (d, Q) :: r =>
    if key P = key Q then (gaussAdd (gaussMul c (iPowQ (P.ph - Q.ph))) d, Q) :: r
    else (d, Q) :: addTerm c P r

/-- Strings with the same bits differ by their phase. -/
theorem mat_eq_of_key_eq {P Q : PauliStr n} (h : key P = key Q) :
    P.mat = Complex.I ^ (P.ph - Q.ph).val • Q.mat := by
  have hx : P.x = Q.x := List.ofFn_injective (congrArg Prod.fst h)
  have hz : P.z = Q.z := List.ofFn_injective (congrArg Prod.snd h)
  simp only [PauliStr.mat, hx, hz, smul_smul, ← I_pow_val_add, sub_add_cancel]

theorem mat_addTerm (c : ℚ × ℚ) (P : PauliStr n) (p : PauliPoly n) :
    (addTerm c P p).mat = gaussC c • P.mat + p.mat := by
  induction p with
  | nil => simp [addTerm]
  | cons t r ih =>
    obtain ⟨d, Q⟩ := t
    by_cases h : key P = key Q
    · simp only [addTerm, h, ite_true, mat_cons, gaussC_add, gaussC_mul, gaussC_iPowQ,
        add_smul, mul_smul, ← mat_eq_of_key_eq h, add_assoc]
    · simp only [addTerm, h, ite_false, mat_cons, ih]
      abel

/-- The collection of the like strings of a polynomial. -/
def collect (p : PauliPoly n) : PauliPoly n := p.foldr (fun t acc => addTerm t.1 t.2 acc) []

theorem mat_collect (p : PauliPoly n) : (collect p).mat = p.mat := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    show (addTerm t.1 t.2 (collect p)).mat = _
    rw [mat_addTerm, ih, mat_cons]

/-- All coefficients of the collected polynomial vanish. -/
def isZero (p : PauliPoly n) : Bool := (collect p).all fun t => decide (t.1 = (0, 0))

theorem mat_eq_zero_of_coeff_eq_zero : ∀ {l : PauliPoly n}, (∀ t ∈ l, t.1 = (0, 0)) → l.mat = 0
  | [], _ => rfl
  | t :: r, hall => by
    rw [mat_cons, hall t List.mem_cons_self,
      mat_eq_zero_of_coeff_eq_zero fun u hu => hall u (List.mem_cons_of_mem t hu)]
    simp [gaussC]

theorem mat_eq_zero_of_isZero {p : PauliPoly n} (h : isZero p = true) : p.mat = 0 := by
  rw [← mat_collect]
  exact mat_eq_zero_of_coeff_eq_zero fun t ht => by simpa using List.all_eq_true.mp h t ht

/-- **Soundness of the decision procedure.** Two Pauli polynomials have the same matrix when
    the collection of their difference has only zero coefficients. -/
theorem mat_eq_of_isZero {p q : PauliPoly n} (h : isZero (p ++ smul (-1, 0) q) = true) :
    p.mat = q.mat := by
  have h0 := mat_eq_zero_of_isZero h
  rw [mat_append, mat_smul] at h0
  have h1 : gaussC ((-1 : ℚ), (0 : ℚ)) = -1 := by simp [gaussC]
  rw [h1, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

/-! ## Predicates of qubit protocols -/

/-- The identity string. -/
def idStr : PauliStr n := ⟨0, 0, 0⟩

/-- The string `X_i X_j`. -/
def xxStr (i j : Fin n) : PauliStr n := ⟨0, Pi.single i 1 + Pi.single j 1, 0⟩

/-- The string `Z_i Z_j`. -/
def zzStr (i j : Fin n) : PauliStr n := ⟨0, 0, Pi.single i 1 + Pi.single j 1⟩

/-- The string `Y_i Y_j = −X_i X_j Z_i Z_j` (for `i ≠ j`). -/
def yyStr (i j : Fin n) : PauliStr n :=
  ⟨2, Pi.single i 1 + Pi.single j 1, Pi.single i 1 + Pi.single j 1⟩

/-- The computational-basis projector `(1 ± Z_i)/2` of qubit `i` onto `|b⟩`. -/
def zProj (i : Fin n) (b : Bool) : PauliPoly n :=
  [((1 / 2, 0), idStr), ((if b then -1 / 2 else 1 / 2, 0), ⟨0, 0, Pi.single i 1⟩)]

/-- The quantum equality of qubits `i` and `j`: `(3 + X_i X_j + Y_i Y_j + Z_i Z_j)/4`, the
    projector onto the symmetric subspace of the two qubits. -/
def qeq (i j : Fin n) : PauliPoly n :=
  [((3 / 4, 0), idStr), ((1 / 4, 0), xxStr i j), ((1 / 4, 0), yyStr i j),
    ((1 / 4, 0), zzStr i j)]

/-- The Bell projector `(1 + X_i X_j)(1 + Z_i Z_j)/4` onto `(|00⟩ + |11⟩)/√2`. -/
def bell (i j : Fin n) : PauliPoly n :=
  mul [((1 / 2, 0), idStr), ((1 / 2, 0), xxStr i j)] [((1 / 2, 0), idStr), ((1 / 2, 0), zzStr i j)]

end PauliPoly

end CatCrypt.Quantum.GottesmanKnill

end

/-- `pauli_poly` proves an identity `p.mat = q.mat` of Pauli polynomials on a concrete number
of qubits: the collection of the like strings of `p - q` has only zero coefficients
(`PauliPoly.mat_eq_of_isZero`), which the kernel decides. -/
macro "pauli_poly" : tactic =>
  `(tactic| exact CatCrypt.Quantum.GottesmanKnill.PauliPoly.mat_eq_of_isZero (by decide +kernel))

noncomputable section

namespace CatCrypt.Quantum.GottesmanKnill

/-- The two-qubit quantum equality is a projector. -/
theorem qeq_mul_qeq_two : (PauliPoly.mul (PauliPoly.qeq (0 : Fin 2) 1) (PauliPoly.qeq 0 1)).mat
    = (PauliPoly.qeq (0 : Fin 2) 1).mat := by
  pauli_poly

/-- The Bell state is symmetric: the Bell projector lies below the quantum equality. -/
theorem qeq_mul_bell_two : (PauliPoly.mul (PauliPoly.qeq (0 : Fin 2) 1) (PauliPoly.bell 0 1)).mat
    = (PauliPoly.bell (0 : Fin 2) 1).mat := by
  pauli_poly

end CatCrypt.Quantum.GottesmanKnill
