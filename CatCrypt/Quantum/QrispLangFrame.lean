/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Quantum.QrispLang
public import CatCrypt.Quantum.ActsOn

/-!
# The frame rule of the Qrisp-like language

The denotation of a program acts only on its footprint, and the gate list it elaborates to
acts only on the footprint and the pool. A matrix `F` acting on other qubits therefore
commutes with the program, which gives the frame rule for the weakest precondition
`Q ↦ Uᴴ * Q * U`: `Uᴴ * (F * Q) * U = F * (Uᴴ * Q * U)`.

For the denotation the rule needs no typing hypothesis and `F` may act on pool qubits. For
the elaborated gate list there are two forms: outright when `F` avoids the footprint and the
pool, and between clean-pool projectors when `F` avoids the footprint only.

## Main definitions

This file has no definitions; the predicate is `QubitSupport.ActsOn`.

## Main results

* `actsOn_den` — the denotation of every program acts only on its footprint.
* `actsOn_elabGates` — the elaborated gate list of a program that passes the typing
  judgement acts only on the footprint and the pool.
* `commute_den_of_actsOn` — a matrix acting off the footprint commutes with the denotation.
* `frame_den`, `conj_den_eq` — the frame rule for the denotation, and `Uᴴ * F * U = F` for
  a well-typed program.
* `frame_elabGates`, `conj_elabGates_eq` — the same for the elaborated gate list and a
  matrix acting off the footprint and the pool.
* `frame_elabGates_clean`, `conj_elabGates_clean` — the same on the clean pool for a matrix
  acting off the footprint.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open Matrix
open CatCrypt.Quantum CatCrypt.Quantum.QCircuit
open CatCrypt.Quantum.ControlledGates CatCrypt.Quantum.AndAncilla CatCrypt.Quantum.AndLadder
open CatCrypt.Quantum.QRegister CatCrypt.Quantum.QubitSupport
open CatCrypt.Quantum.QFT (listMatrix)

noncomputable section

namespace CatCrypt.Quantum.QrispLang

variable {n : ℕ}

/-! ## Programs act on their footprint -/

/-- **The denotation acts only on the footprint.** -/
theorem actsOn_den (p : QProg n) : ActsOn (fp p) (den p) :=
  fun _ hq => commOn_den hq

/-- **The elaborated gate list acts only on the footprint and the pool.** -/
theorem actsOn_elabGates {p : QProg n} {anc : List (Fin n)} (h : wt p anc = true) :
    ActsOn (fp p ++ anc) (listMatrix (elabGates p anc)) :=
  actsOn_listMatrix fun _ hq => avoids_elabGates p anc h
    (fun h' => hq (List.mem_append_left _ h')) fun h' => hq (List.mem_append_right _ h')

/-- A matrix acting on qubits outside the footprint commutes with the denotation. -/
theorem commute_den_of_actsOn {T : List (Fin n)} {F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {p : QProg n} (hF : ActsOn T F) (hT : ∀ q ∈ T, q ∉ fp p) : Commute F (den p) :=
  hF.commute (actsOn_den p) hT

/-! ## The frame rule for the denotation -/

/-- **Frame rule for the denotation.** A matrix `F` acting on qubits outside the footprint
    of `p` moves out of the weakest precondition of `p`. -/
theorem frame_den {T : List (Fin n)} {F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {p : QProg n}
    (hF : ActsOn T F) (hT : ∀ q ∈ T, q ∉ fp p) (Q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (den p)ᴴ * (F * Q) * den p = F * ((den p)ᴴ * Q * den p) :=
  hF.frame (actsOn_den p) hT Q

/-- **Conjugation by a well-typed program fixes the frame.** -/
theorem conj_den_eq {T : List (Fin n)} {F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {p : QProg n}
    {anc : List (Fin n)} (h : WellTyped anc p) (hF : ActsOn T F)
    (hT : ∀ q ∈ T, q ∉ fp p) : (den p)ᴴ * F * den p = F :=
  hF.conj_eq (actsOn_den p) hT (Matrix.mem_unitaryGroup_iff'.mp (elab_sound p anc h).2)

/-! ## The frame rule for the elaborated gate list -/

/-- **Frame rule for the elaboration.** A matrix `F` acting on qubits outside the footprint
    and the pool moves out of the weakest precondition of the elaborated gate list. -/
theorem frame_elabGates {T : List (Fin n)} {F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} {p : QProg n}
    {anc : List (Fin n)} (h : wt p anc = true) (hF : ActsOn T F)
    (hT : ∀ q ∈ T, q ∉ fp p ++ anc) (Q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (listMatrix (elabGates p anc))ᴴ * (F * Q) * listMatrix (elabGates p anc)
      = F * ((listMatrix (elabGates p anc))ᴴ * Q * listMatrix (elabGates p anc)) :=
  hF.frame (actsOn_elabGates h) hT Q

/-- Conjugation by the elaborated gate list fixes a matrix acting on qubits outside the
    footprint and the pool. -/
theorem conj_elabGates_eq {T : List (Fin n)} {F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {p : QProg n} {anc : List (Fin n)} (h : wt p anc = true) (hF : ActsOn T F)
    (hT : ∀ q ∈ T, q ∉ fp p ++ anc) :
    (listMatrix (elabGates p anc))ᴴ * F * listMatrix (elabGates p anc) = F :=
  hF.conj_eq (actsOn_elabGates h) hT (listMatrix_conjTranspose_mul _)

/-- On the clean pool, conjugation by the elaborated gate list is conjugation by the
    denotation. -/
theorem conj_elabGates_cleanProj {p : QProg n} {anc : List (Fin n)} (h : WellTyped anc p)
    (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    cleanProj anc * ((listMatrix (elabGates p anc))ᴴ * X * listMatrix (elabGates p anc))
        * cleanProj anc
      = cleanProj anc * ((den p)ᴴ * X * den p) * cleanProj anc := by
  have hs := (elab_sound p anc h).1
  have hL : cleanProj anc * (listMatrix (elabGates p anc))ᴴ = cleanProj anc * (den p)ᴴ := by
    have := congrArg Matrix.conjTranspose hs
    rwa [conjTranspose_mul, conjTranspose_mul, (isPred_cleanProj anc).2] at this
  calc cleanProj anc * ((listMatrix (elabGates p anc))ᴴ * X * listMatrix (elabGates p anc))
        * cleanProj anc
      = cleanProj anc * (listMatrix (elabGates p anc))ᴴ * X
          * (listMatrix (elabGates p anc) * cleanProj anc) := by simp only [mul_assoc]
    _ = cleanProj anc * (den p)ᴴ * X * (den p * cleanProj anc) := by rw [hL, hs]
    _ = cleanProj anc * ((den p)ᴴ * X * den p) * cleanProj anc := by simp only [mul_assoc]

/-- **Frame rule for the elaboration on the clean pool.** A matrix `F` acting on qubits
    outside the footprint, possibly on pool qubits, moves out of the weakest precondition of
    the elaborated gate list between clean-pool projectors; the remaining precondition is
    that of the denotation. -/
theorem frame_elabGates_clean {T : List (Fin n)} {F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {p : QProg n} {anc : List (Fin n)} (h : WellTyped anc p) (hF : ActsOn T F)
    (hT : ∀ q ∈ T, q ∉ fp p) (Q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    cleanProj anc * ((listMatrix (elabGates p anc))ᴴ * (F * Q) * listMatrix (elabGates p anc))
        * cleanProj anc
      = cleanProj anc * (F * ((den p)ᴴ * Q * den p)) * cleanProj anc := by
  rw [conj_elabGates_cleanProj h, frame_den hF hT]

/-- On the clean pool, conjugation by the elaborated gate list fixes a matrix acting on
    qubits outside the footprint. -/
theorem conj_elabGates_clean {T : List (Fin n)} {F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {p : QProg n} {anc : List (Fin n)} (h : WellTyped anc p) (hF : ActsOn T F)
    (hT : ∀ q ∈ T, q ∉ fp p) :
    cleanProj anc * ((listMatrix (elabGates p anc))ᴴ * F * listMatrix (elabGates p anc))
        * cleanProj anc
      = cleanProj anc * F * cleanProj anc := by
  rw [conj_elabGates_cleanProj h, conj_den_eq h hF hT]

end CatCrypt.Quantum.QrispLang
