/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.Crypto.Bridges.IrisBridge.QuantumPathWP
public import CatCrypt.Quantum.QPLTotal
public import CatCryptCore.Quantum.QHLDuality

/-!
# Total correctness and the upper-bound triple from the separation-logic triple

On the full register, a separation-logic triple `qslTriple` whose pre- and
postconditions are the support assertions of projector-valued effects `P` and `Q a`
gives the partial-correctness triple `qPartial P (denote p) Q`
(`QReg.qPartial_denote_of_qslTriple`). This file derives the other two triples of
Ying (2011) from it.

## Main results

* `QReg.qTotal_denote_of_qslTriple` — for a program without `fail`, the triple gives
  the total-correctness triple `qTotal P (denote p) Q`, since the denotation is
  trace preserving.
* `QReg.qHoare_orthosupp_denote_of_qslTriple` — for every program, the triple gives
  the upper-bound triple `qHoare Pᗮ (denote p) (a ↦ (Q a)ᗮ)` at the orthosupplements.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.IrisBridge.QReg

open CatCrypt.Quantum CatCrypt.Quantum.QPL

variable {n : ℕ} {α : Type}

/-- **Total correctness from the separation-logic triple.** On the full register, for
a program without `fail`, a triple whose pre- and postconditions are the support
assertions of projector-valued effects `P` and `Q a` gives `qTotal P (denote p) Q`. -/
theorem qTotal_denote_of_qslTriple [Fintype α] (P : QHL.Effect (2 ^ n))
    (hP : P.val * P.val = P.val) (Q : α → QHL.Effect (2 ^ n))
    (hQ : ∀ a, (Q a).val * (Q a).val = (Q a).val) (p : QPL n α)
    (hp : Deferral.noFail p)
    (h : qslTriple (ownSt Finset.univ (ofFull fun M => P.val * M = M)) p
      (fun a => ownSt Finset.univ (ofFull fun σ => (Q a).val * σ = σ))) :
    QHLTotal.qTotal P p.denote Q :=
  (QHLDuality.qTotal_iff_qPartial_of_tp fun ρ _ =>
      congrArg Complex.re (denote_tp_of_noFail p hp ρ)).2
    (qPartial_denote_of_qslTriple P hP Q hQ p h)

/-- **The upper-bound triple at the orthosupplements.** On the full register, for every
program, a triple whose pre- and postconditions are the support assertions of
projector-valued effects `P` and `Q a` gives `qHoare Pᗮ (denote p) (a ↦ (Q a)ᗮ)`. -/
theorem qHoare_orthosupp_denote_of_qslTriple [Fintype α] (P : QHL.Effect (2 ^ n))
    (hP : P.val * P.val = P.val) (Q : α → QHL.Effect (2 ^ n))
    (hQ : ∀ a, (Q a).val * (Q a).val = (Q a).val) (p : QPL n α)
    (h : qslTriple (ownSt Finset.univ (ofFull fun M => P.val * M = M)) p
      (fun a => ownSt Finset.univ (ofFull fun σ => (Q a).val * σ = σ))) :
    QHL.qHoare (EffectModule.orthosupp P) p.denote fun a => EffectModule.orthosupp (Q a) :=
  QHLDuality.qPartial_iff_qHoare_orthosupp.1 (qPartial_denote_of_qslTriple P hP Q hQ p h)

end CatCrypt.Crypto.IrisBridge.QReg
