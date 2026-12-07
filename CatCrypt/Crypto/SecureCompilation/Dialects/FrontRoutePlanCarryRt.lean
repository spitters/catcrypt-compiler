/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Dialects.FrontRoutePlan

/-!
# The carry-selecting runtime-trip route of `compileLoop`

`FrontRoutePlan.compileLoop` at the pair `(.carrySelect, .runtime count)` is the runtime-trip
loop node `ComL.forLoopNRt` over the update the carry-selecting body front produces.
`compileLoop_carrySelect_runtime_of_front` states this as an equation, so a consumer that
knows the front's output rewrites with it and does not unfold the combinator behind the route.
-/

set_option autoImplicit false

@[expose] public section

namespace CatCrypt.Crypto.SecureCompilation.Dialects.FrontRoutePlan

open CatCrypt.Crypto.SecureCompilation.CryptoSSA
open CatCrypt.Crypto.SecureCompilation.LowCTToCryptoSSA
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy mapCtx)
open CatCrypt.Crypto.SecureCompilation.Dialects.TranslateDialectRolledLoop
open CatCrypt.Crypto.Jasmin.LowCT (LowCT)

/-- **The carry-select runtime route.** When the carry-selecting body front compiles the body to
`update`, `compileLoop` at `(.carrySelect, .runtime count)` is the runtime-trip loop node over
`update` returning the loop result. -/
theorem compileLoop_carrySelect_runtime_of_front {Γouter : Ctxt jasminDialect}
    {accCTy : CryptoTy} {invCTys : Ctx}
    (count : Ctxt.Var Γouter (JasminTy.reg 64))
    (vmBody : VarMap (accCTy :: .sword 64 :: invCTys)) (accName : String) (body : LowCT)
    (init : Ctxt.Var Γouter (mapTy accCTy))
    (invs : HVector (fun ty => Ctxt.Var Γouter ty) (invCTys.map mapTy))
    {update : Com jasminDialect (mapCtx (accCTy :: .sword 64 :: invCTys)) (mapTy accCTy)}
    (hupd : frontLoopBodyJC (accCTy := accCTy) vmBody accName body = some update) :
    compileLoop .carrySelect (.runtime count) vmBody accName body init invs
      = some (ComL.forLoopNRt update count init invs (.ret .here)) := by
  simp only [compileLoop]
  unfold TranslateDialectRuntimeLoopCarrySelect.rolledForLoopNRtC
  rw [hupd]

end CatCrypt.Crypto.SecureCompilation.Dialects.FrontRoutePlan
