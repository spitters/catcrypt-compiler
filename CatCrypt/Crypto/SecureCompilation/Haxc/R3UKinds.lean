/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.LinkedKernel

/-!
# The data of linked kernels at their parameter kinds

The data `LinkedFn.calleeData` of a linked kernel (`LinkedKernel`) of either shape, a word
result in a register (`KernelShape.ins`) or the words of a destination array (`KernelShape.out`),
has general-purpose argument names, the array positions of the parameter kinds `linkedKinds` of
the kernel, and an out result of length `n` exactly when the result type of the kernel is an
array of `n` words (`arrLen?`). Parameters may be words, integers or arrays of words.

## Main results

* `calleeData_gp_of_kernels`: the argument names of every data of the linked functions of a
  module of linked kernels are general-purpose names.
* `LinkedKernel.calleeData_kinds`: the array positions and the result length of the data of a
  linked kernel are those of its parameter kinds and its result type.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.R3UKinds

open CatCrypt.Crypto.SecureCompilation.Haxc.RegionLinkCall
open CatCrypt.Crypto.SecureCompilation.Haxc (CalleeData linkedKinds arrLen?)
open CatCrypt.Crypto.Hax (HaxModule LinkedFn)

/-- **The argument names of the data of linked kernels are general-purpose names.** At every
    data `LinkedFn.calleeData` of the linked functions of a module whose linked functions are
    linked kernels, every argument name passes `gpOk`: the layout of either shape gives it. -/
theorem calleeData_gp_of_kernels {m : HaxModule} (hk : ∀ l ∈ m.linked, LinkedKernel l) :
    ∀ c ∈ m.linked.filterMap LinkedFn.calleeData,
      ∀ a ∈ c.args, X86Backend.DecodePrinted.gpOk a = true := by
  intro c hc a ha
  obtain ⟨l, hl, hlc⟩ := List.mem_filterMap.mp hc
  rw [← CalleeData.ins_map_fst] at ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  rcases ((hk l hl).code c hlc).1 with ⟨hL, -⟩ | ⟨po, n, hL, -⟩
  · exact hL.ins_gp p hp
  · exact hL.ins_gp p hp

/-- **The array positions and the result length of the data of a linked kernel.** The array
    positions of the data `c` of a linked kernel `l` are those of its parameter kinds
    `linkedKinds l`, and `c` has an out result of length `n` exactly when the result type of
    `l` is an array of `n` words. -/
theorem LinkedKernel.calleeData_kinds {l : LinkedFn} (K : LinkedKernel l) {c : CalleeData}
    (hc : l.calleeData = some c) :
    c.arrArgs = CatCrypt.Crypto.Hax.insArrArgs (linkedKinds l)
      ∧ (match c.res with | .out n _ => some n | .reg _ => none) = arrLen? l.res := by
  refine ⟨?_, ?_⟩
  · rw [(LinkedFn.calleeData_eq hc).2.2.2.2.2.2.2.2.2.2.2, K.kinds c hc]
  · rcases (K.code c hc).1 with ⟨hL, hres⟩ | ⟨po, n, hL, hres⟩
    · obtain ⟨⟨r, hr⟩, -⟩ := regCallee_facts hc hL.result
      rw [hr, hres]
    · obtain ⟨kd, hcr, -⟩ := outCallee_facts hc hL rfl
      rw [hcr, hres]

end CatCrypt.Crypto.SecureCompilation.Haxc.R3UKinds
