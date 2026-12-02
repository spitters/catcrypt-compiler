/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaCore
import CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaPrinted
import CatCrypt.Crypto.SecureCompilation.Haxc.FieldDomNameAlloc
import CatCrypt.Crypto.SecureCompilation.X86Backend.PhysImgSideAlloc
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionAllocMapDom

/-!
# The slot map of the region route without frame-array names

The allocation `lfundefPhysAbiOfVirtCert` of a call-free body writes no frame-array name
`fa.<o>.<n>` (`faB`), when no argument register is one (`FrameNoFaCore`: the operands `OpN`,
the lowerings, the expansion `physExpand` and `noFa_regionAllocFn`). On the region route without
a callee the allocated function of `RegionPhysImgGate.regionAllocFn` therefore has no
frame-array name, and the slot map with frame arrays at its first printed body is `slotArrOf`.

## Main results

* `slotArrR_printed'` — `FrameNoFaPrinted.slotArrR_printed` without its hypothesis on the
  allocated function.
* `slotArrR_printed''` — `slotArrR_printed'` at the export names of the direct route.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAlloc

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions

/-! ## The region route -/

section Route

open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotArrOf)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (slotArrR)

/-- **The slot map with frame arrays at the first printed body of the region route is
    `slotArrOf`.** For the allocated program `P` of `regionLprogC` without a callee, of a
    program without `call` and without frame roots that passes `regionExportableB`, at a
    result other than one
    register, names whose argument registers are no frame-array names and an export `r` that
    the webs pass leaves unchanged, and the first body `b` of its printed program,
    `slotArrR σ nm b = slotArrOf σ nm`. -/
theorem slotArrR_printed' (a : AbiNames) {Γ : Ctxt jasminDialect} {ts : List JasminTy}
    (p : NFProg jasminDialect Γ ts) (hp : regionExportableB p = true)
    (hc : p.callFree = true) (ex : List String) {r : Exported} {fd0 : Lfundef}
    (hr : exportR Γ.length a.fname p Γ.length 0 = some r)
    (hfd : exportRLfundef a.fname p = some fd0) (hts : ∀ w, ts ≠ [.reg w])
    (hwe : regionWebs ex r = r) (habi : ∀ x ∈ a.abiArgs, faB x = false)
    {P : Lprog} {cert : List (String × String)}
    (hP : regionLprogC a p none ex noSplit = some (P, cert))
    (hnil : RegionAllocMapAlign.NoFrameRootsC a p ex)
    {b : Lcmd} (hb : firstBody (printedLprog P) = some b)
    (σ : AbiLayout) (nm : String → String) :
    slotArrR σ nm b = slotArrOf σ nm :=
  FrameNoFaPrinted.slotArrR_printed a p ex hr hfd hts hwe hP hnil hb
    (noFa_regionAllocFn a p hp hc hr hts fd0 habi) σ nm

/-- **`slotArrR_printed'` at the export names of the direct route**, without a hypothesis on
    the argument registers. -/
theorem slotArrR_printed'' (fname : String) (σ0 : AbiLayout) {Γ : Ctxt jasminDialect}
    {ts : List JasminTy} (p : NFProg jasminDialect Γ ts) (hp : regionExportableB p = true)
    (hc : p.callFree = true) (ex : List String) {r : Exported} {fd0 : Lfundef}
    (hr : exportR Γ.length (nfAbiNames fname σ0).fname p Γ.length 0 = some r)
    (hfd : exportRLfundef (nfAbiNames fname σ0).fname p = some fd0) (hts : ∀ w, ts ≠ [.reg w])
    (hwe : regionWebs ex r = r) {P : Lprog} {cert : List (String × String)}
    (hP : regionLprogC (nfAbiNames fname σ0) p none ex noSplit = some (P, cert))
    (hnil : RegionAllocMapAlign.NoFrameRootsC (nfAbiNames fname σ0) p ex)
    {b : Lcmd} (hb : firstBody (printedLprog P) = some b)
    (σ : AbiLayout) (nm : String → String) :
    slotArrR σ nm b = slotArrOf σ nm :=
  slotArrR_printed' _ p hp hc ex hr hfd hts hwe (faB_abiArgs_nfAbiNames fname σ0) hP hnil hb σ nm

end Route

end CatCrypt.Crypto.SecureCompilation.Haxc.FrameNoFaAlloc
