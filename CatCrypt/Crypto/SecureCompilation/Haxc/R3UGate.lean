/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeMont

/-!
# The names of the linked functions of a translated module are no inner heads

A reduce-multiply head (`montTag?`) contains `#`, and so does a field head; `linkNameOk`
refuses every name containing `#` (`exitScalarRes`). So the name of each linked function of a
module that `haxToNF` translates is no head answered inside the call tree (`innerHead`).

## Main results

* `mem_hash_of_montTag?`: a reduce-multiply head contains `#`.
* `innerHead_of_linkNameOk`: a name passing `linkNameOk` is no inner head.
* `haxToNF_eq_some_innerHead`: at a module `haxToNF` translates, no linked function has an
  inner head as name.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.R3UGate

open CatCrypt.Crypto.SecureCompilation.VIR.NFDialect
open CatCrypt.Crypto.Hax.ImpToNF (entryCtx)
open CatCrypt.Crypto.Hax (HaxModule)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFToRoute (abiEntry)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFMontify (montTag?)
open CatCrypt.Crypto.SecureCompilation.Haxc.NFProgCallTreeMont (innerHead)

/-- A reduce-multiply head contains `#`. -/
theorem mem_hash_of_montTag? {f : String} {q : Nat} (h : montTag? f = some q) :
    '#' ∈ f.toList := by
  unfold montTag? at h
  split at h
  · rename_i cs hcs
    rw [hcs]
    split at h
    · rename_i hm
      unfold _root_.Hax.FieldTag.fieldTagChars? at hm
      split at hm
      · rename_i hd
        have hne : (_root_.Hax.FieldTag.splitTag cs).2 ≠ [] := by
          intro h0
          rw [h0] at hd
          simp [_root_.Hax.FieldTag.digitsOk] at hd
        rw [_root_.Hax.FieldTag.splitTag_eq cs hne]
        simp
      · cases hm
    · cases h
  · cases h

/-- **A name passing `linkNameOk` is no inner head**: it is neither a reduce-multiply head
    nor a field head, since both contain `#`. -/
theorem innerHead_of_linkNameOk {f : String} (h : linkNameOk f = true) : innerHead f = false := by
  have hF := fieldHeadB_of_linkNameOk h
  cases hm : montTag? f with
  | none => simp [innerHead, hm, hF]
  | some q =>
      exfalso
      have hh := mem_hash_of_montTag? hm
      simp only [linkNameOk, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
        beq_eq_false_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨h0, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
      simp [CatCrypt.Crypto.Hax.exitScalarRes, CatCrypt.Crypto.Hax.exitScalarCall,
        String.contains_char_eq, hh] at h0

/-- **No linked function of a translated module has an inner head as name**: the hypothesis
    `hin` of `NFCallTreeGoodCheck.r3FA_of_shape_goodBodies` and of the theorems of
    `Haxc/NFCallTreeR3Handlers.lean` and `Haxc/NFCallTreeR3Linked.lean`, from a result of
    `haxToNF`. -/
theorem haxToNF_eq_some_innerHead {σ : AbiLayout} {m : HaxModule}
    {q : Σ t : NfTy, CatCrypt.Crypto.SecureCompilation.VIR.NFProg nfDialect
      (entryCtx (abiEntry σ)) [t]}
    (hq : haxToNF σ m = some q) : ∀ l ∈ m.linked, innerHead l.name = false :=
  fun l hl => innerHead_of_linkNameOk ((haxToNF_eq_some hq).2.2.1 l hl)

end CatCrypt.Crypto.SecureCompilation.Haxc.R3UGate
