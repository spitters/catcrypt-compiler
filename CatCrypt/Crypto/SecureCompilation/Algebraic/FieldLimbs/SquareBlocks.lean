/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Solinas
public import CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont4

/-!
# Square blocks with each cross product formed once

Square blocks over 64-bit limbs for the two reductions of `FieldLimbs.Solinas`
(`p = 2^k - c`, every limb count) and `FieldLimbs.Mont4` (Montgomery form, four limbs).
Both take the double-length square from `Mont.sqrNK`, which forms each cross product
`x_i · x_j` (`i < j`) once, doubles their sum by one carry chain and adds the diagonal
squares by a second. On `n` limbs the square forms `n (n + 1) / 2` double-word products
where the product `Mont.prodNK` forms `n²`; the reductions are those of the
multiplication blocks.

## Main definitions

* `Solinas.redSK`: the reduction of a `2n`-limb list modulo `2^k - c`, two folds and
  one conditional subtraction.
* `Solinas.sqrSK`, `Solinas.sqrDblBlk`: the square modulo `2^k - c` and its block.
* `Mont4.sqrBlk`: the four-limb Montgomery square block.

## Main results

* `Solinas.redSK_denote`, `Solinas.sqrSK_denote`: the values of the list operations.
* `Solinas.sqrDblBlk_denote`, `Mont4.sqrBlk_denote`: on the encoding of `x`, the blocks
  give the encoding of `x * x`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Solinas

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Curve25519
  (w64 MC Pres Pres.comp nv)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont
  (Rn retN retN_denote nv_take csubPCK csubPCK_denote csub_eq_mod)
open CatCrypt.Crypto.Optimizer.ModReduceSelect
  (solinasFold solinasFold_mod solinasFold_lt)

variable {n : Nat} (S : SolinasParams n)

/-- Reduction modulo `p = 2^k - c` of the `2n`-limb list `T`: two Solinas folds and one
    conditional subtraction on the low `n + 1` limbs. -/
def redSK {Γ : Ctxt jasminDialect} {ts : List JasminTy} (T : List (Var Γ w64))
    (K : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  foldK S.k S.c (2 * n) T fun r₁ T₁ =>
  foldK S.k S.c (2 * n) T₁ fun r₂ T₂ =>
  csubPCK (lp S) (T₂.take (n + 1)) fun r₃ out =>
  K (fun v => r₃ (r₂ (r₁ v))) out

/-- On a `2n`-limb list of value below `2^k · 2^k`, `redSK` gives the residue modulo `p`
    on `n` limbs. -/
theorem redSK_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy} (T : List (Var Γ w64))
    (K : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hT : T.length = 2 * n)
    (hTv : nv W T < 2 ^ S.k * 2 ^ S.k)
    (hK : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = n →
      nv W' out = nv W T % p S → (K r out).denote W' = G) :
    (redSK S T K).denote W = G := by
  have hn := n_pos S
  have hkge := S.k_ge
  have hkle := S.k_le
  have hcl := S.c_lt
  have hc3 := c_add_three_lt S
  have hcc := S.cc_lt
  have hkB := two_pow_k_le S
  have hpB := p_lt S
  have hc_le : S.c ≤ 2 ^ S.k := by omega
  have hB2 : 2 ^ (64 * n) * 2 ^ 64 ≤ 2 ^ (64 * (2 * n)) := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : S.k / 64 < 2 * n := by omega
  have hpS : p S + S.c = 2 ^ S.k := by simp only [p]; omega
  have hf1 : solinasFold ⟨S.k, S.c⟩ (nv W T) < 2 ^ S.k * (S.c + 1) := by
    have := solinasFold_lt ⟨S.k, S.c⟩ (v := nv W T) (M := 2 ^ S.k) hTv
    grind
  have hf1' : solinasFold ⟨S.k, S.c⟩ (nv W T) < 2 ^ (64 * (2 * n)) := by
    have : 2 ^ S.k * (S.c + 1) ≤ 2 ^ (64 * n) * 2 ^ 64 := Nat.mul_le_mul hkB (by omega)
    omega
  refine foldK_denote S.k S.c (2 * n) T _ W G hT S.k_ge hq S.c_lt hf1' ?_
  intro Δ₁ r₁ T₁ W₁ h₁ hT₁ hT₁v
  have hf2 : solinasFold ⟨S.k, S.c⟩ (nv W₁ T₁) < (S.c + 1) * S.c + 2 ^ S.k :=
    solinasFold_lt ⟨S.k, S.c⟩ (by rw [hT₁v]; exact hf1)
  have h2p : solinasFold ⟨S.k, S.c⟩ (nv W₁ T₁) < 2 * p S := by
    have e : S.c * (S.c + 3) = (S.c + 1) * S.c + 2 * S.c := by ring
    omega
  have hf2' : solinasFold ⟨S.k, S.c⟩ (nv W₁ T₁) < 2 ^ (64 * (2 * n)) := by omega
  refine foldK_denote S.k S.c (2 * n) T₁ _ W₁ G hT₁ S.k_ge hq S.c_lt hf2' ?_
  intro Δ₂ r₂ T₂ W₂ h₂ hT₂ hT₂v
  have hB1 := Mont.two_pow_succ n
  have htake : nv W₂ (T₂.take (n + 1)) = nv W₂ T₂ :=
    nv_take W₂ T₂ (n + 1) (by omega) (by rw [hT₂v, hB1]; omega)
  refine csubPCK_denote (lp S) _ _ W₂ G ?_ ?_ ?_
  · simp [hT₂]; omega
  · change _ < p S + _
    rw [htake, hT₂v]
    omega
  · intro Δ₃ r₃ out W₃ h₃ hout hv
    have hmod := csub_eq_mod (lp S) (solinasFold ⟨S.k, S.c⟩ (nv W₁ T₁)) h2p
    have m1 : solinasFold ⟨S.k, S.c⟩ (nv W₁ T₁) % p S = nv W T % p S := by
      rw [hT₁v]
      exact (solinasFold_mod ⟨S.k, S.c⟩ hc_le _).trans (solinasFold_mod ⟨S.k, S.c⟩ hc_le _)
    have hval : nv W₃ out = nv W T % p S := by
      rw [hv, htake, hT₂v]
      exact hmod.trans m1
    exact hK _ out W₃ (Pres.comp (Pres.comp h₁ h₂) h₃) hout hval

/-- Squaring modulo `p` on `n` limbs: the square `Mont.sqrNK` on `2n` limbs and the
    reduction `redSK`. -/
def sqrSK {Γ : Ctxt jasminDialect} {ts : List JasminTy} (xs : List (Var Γ w64))
    (K : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts) : MC Γ ts :=
  Mont.sqrNK xs fun r₁ T => redSK S T fun r₂ out => K (fun v => r₂ (r₁ v)) out

/-- On `n` limbs of value below `p`, `sqrSK` gives the square modulo `p`. -/
theorem sqrSK_denote {Γ : Ctxt jasminDialect} {ts : List JasminTy} (xs : List (Var Γ w64))
    (K : ∀ {Δ : Ctxt jasminDialect}, Ctxt.Hom Γ Δ → List (Var Δ w64) → MC Δ ts)
    (W : Valuation Γ) (G : ListDenote ts) (hxs : xs.length = n) (hx : nv W xs < p S)
    (hK : ∀ {Δ : Ctxt jasminDialect} (r : Ctxt.Hom Γ Δ) (out : List (Var Δ w64))
      (W' : Valuation Δ), Pres r W W' → out.length = n →
      nv W' out = nv W xs * nv W xs % p S → (K r out).denote W' = G) :
    (sqrSK S xs K).denote W = G := by
  have hk : nv W xs < 2 ^ S.k := by grind
  refine Mont.sqrNK_denote xs _ W G hxs fun r₁ T W₁ h₁ hT hTv => ?_
  refine redSK_denote S T _ W₁ G (by omega) (by rw [hTv]; exact Nat.mul_lt_mul'' hk hk) ?_
  intro Δ r₂ out W₂ h₂ hout hv
  exact hK _ out W₂ (Pres.comp h₁ h₂) hout (by rw [hv, hTv])

section Blocks

variable {Γ : Ctxt jasminDialect}

/-- The squaring block over the limb list `xs`, with each cross product formed once. -/
def sqrDblBlk (xs : List (Var Γ w64)) : MC Γ (Rn n) :=
  sqrSK S xs fun _ out => retN n out

/-- On the encoding of `x`, the squaring block gives the encoding of `x * x`. -/
theorem sqrDblBlk_denote (W : Valuation Γ) (xs : List (Var Γ w64)) (hxs : xs.length = n)
    (x : ZMod (p S)) (hx : nv W xs = x.val) :
    (sqrDblBlk S xs).denote W = enc S (x * x) := by
  refine sqrSK_denote S _ _ W _ hxs (by rw [hx]; exact ZMod.val_lt x) ?_
  intro Δ r out W' _ hout hv
  rw [retN_denote _ out W' hout, hv, hx, enc, ZMod.val_mul]

end Blocks

end CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Solinas

namespace CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont4

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.Ctxt
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Curve25519 (w64 MC nv R4)

variable (P : Mont4Prime) {Γ : Ctxt jasminDialect}

/-- The Montgomery squaring block over the limbs `x₀ … x₃`: `Mont.sqrBlk` at four limbs. -/
def sqrBlk (x₀ x₁ x₂ x₃ : Var Γ w64) : MC Γ R4 :=
  Mont.sqrBlk P [x₀, x₁, x₂, x₃]

/-- On the Montgomery form of `x`, the squaring block gives the Montgomery form of
    `x * x`. -/
theorem sqrBlk_denote (W : Valuation Γ) (x₀ x₁ x₂ x₃ : Var Γ w64) (x : ZMod P.p)
    (hx : nv W [x₀, x₁, x₂, x₃] = (x * R P).val) :
    (sqrBlk P x₀ x₁ x₂ x₃).denote W = enc P (x * x) := by
  rw [enc_eq]
  exact Mont.sqrBlk_denote P W _ rfl x hx

end CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont4
