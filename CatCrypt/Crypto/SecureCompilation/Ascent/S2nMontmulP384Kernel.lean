/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module
public import CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafMeets
public import CatCrypt.Crypto.SecureCompilation.Ascent.S2nMontmulP384Linked
-- the body of `String.toUpper`, which `Init.Data.String.Modify` does not expose
import all Init.Data.String.Modify

/-!
# `bignum_montmul_p384` of s2n-bignum as a linked kernel

The code of `montmulP384Kernel` is the `bignum_montmul_p384` of s2n-bignum in a red-zone frame,
imported and certified by ascent. Its record meets its contract and is a linked kernel, as an
instance of the theorems for a leaf kernel on arrays of `n` words at `n = 6`.

## Main results

* `montmulP384_meets`: the code meets the contract of its record.
* `montmulP384_linked`: the record is a `LinkedKernel`.
-/

@[expose] public section

set_option autoImplicit false
set_option exponentiation.threshold 600

namespace CatCrypt.Crypto.SecureCompilation.Ascent.S2nMontmulP384Kernel

open CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafSpec
open CatCrypt.Crypto.SecureCompilation.X86Backend.AscendedLeafMeets
open CatCrypt.Crypto.SecureCompilation.Ascent.S2nMontmulP384Linked
open CatCrypt.Crypto.SecureCompilation.Haxc (ArgKind valKind)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall (LinkedKernel)
open CatCrypt.Crypto.Hax (insArrArgs)

/-- **The code of `bignum_montmul_p384` meets the contract of its record.** The code is that of
    s2n-bignum, imported and certified by ascent (`montmulP384_calleeSpec`). -/
theorem montmulP384_meets : montmulP384Kernel.Meets :=
  leafRecord_meets montmulP384_decode montmulP384_calleeSpec (by decide)

/-- The meaning returns values only on three arrays of six words. -/
theorem montmulP384Sem_kinds : ∀ vals v, montmulP384Sem vals = some v →
    vals.map valKind = montmulP384Params.map fun _ => ArgKind.words 6 := by
  intro vals v h
  unfold montmulP384Sem at h
  have hk := @valKind_of_arrNat 6
  grind [Option.bind_eq_some_iff, montmulP384Params]

/-- The parameters the region back half reads off the layout of the kernel. -/
def montmulP384Ins : List (String × ArgKind) :=
  [("RDI", .words 6), ("RSI", .words 6), ("RDX", .words 6)]

/-- The upper-case register names of the parameters, with their kinds, are `montmulP384Ins`. -/
theorem montmulP384_ins :
    (montmulP384Params.map fun p => ((p.2.drop 1).toString).toUpper).mapIdx
      (fun i a => (a, match insArrArgs (montmulP384Params.map fun _ => ArgKind.words 6) i with
        | some m => ArgKind.words m
        | none => .scalar)) = montmulP384Ins := by
  simp [montmulP384Params, montmulP384Ins, insArrArgs, String.toUpper, ← String.toList_inj,
    String.toList_map, String.toList_copy_drop]

/-- **`bignum_montmul_p384` is a linked kernel** of the out shape, with the destination `RDI`.
    The code is that of s2n-bignum, imported and certified by ascent. -/
theorem montmulP384_linked : LinkedKernel montmulP384Kernel :=
  leafRecord_linked montmulP384_meets (by decide) (by decide) montmulP384Sem_kinds
    montmulP384_ins (pn := "RDI") (by decide) (by decide) (by decide) (by decide)

end CatCrypt.Crypto.SecureCompilation.Ascent.S2nMontmulP384Kernel
