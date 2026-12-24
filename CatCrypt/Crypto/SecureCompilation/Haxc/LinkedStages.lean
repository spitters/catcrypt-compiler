/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.ComposeV1
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionDiag
import CatCrypt.Crypto.SecureCompilation.Haxc.LinkRestoreRegs
import CatCrypt.Crypto.SecureCompilation.Haxc.RegionROGate

/-!
# The stages of `compileA` at linked callees, evaluated one by one

`compileA` (`Haxc/ComposeV1.lean`) on a module with linked functions is `pairStage`, the
front `haxEntry.chainNF`, `regionExportableB`, `narrowPrep` and the back half
`regionBack` at the data `LinkedFn.calleeData` of the linked
functions. `stagesReport` evaluates the conjuncts of this composite in the order in which
`compileA` evaluates them, at the same arguments, and prints on standard error one line per
conjunct with its value and its time in milliseconds (`IO.monoMsNow`). The name of a stage is
printed and flushed before the stage is evaluated, so a stage that does not end is named by the
last line. The report stops at the first conjunct that is `false` or `none`, after the
reason `RegionDiag` gives for it where there is one. On a program with a `call` the read-only
check `regionROTB` (`Haxc/RegionROGate.lean`), which is a hypothesis of the keep theorems and no
conjunct of `compileA`, is printed beside them and does not enter the result, as is the
callee-saved restore check `restoreCallB` (`Haxc/LinkRestoreRegs.lean`) when every stage holds.

The order is that of `regionBack`: the export `exportR`, the callee table `regionCallee`,
the allocation `regionLprogC`, the printed body `firstBody (regionPrinted P)`, the bytes
`calleeBytes` (at a table the checks `calleeLinkB`), then the read-only check on a program with a
`call`, which is no part of the gate, and the gate: `regionGateOkB`, the conjuncts of `regionCoB` with the seventeen
checks of `calleeChecksB` in the place of `calleeBodyBT`, and `calleeCtB`. When the check
`calleeSegB` is `false`, its parts and the first refused pair of entry and exit
(`RegionDiag.ownedWhy`) are printed.

## Main definitions

* `stage`: one timed and flushed line of the report.
* `calleeChecksReport`: the checks of `calleeChecksB` at the arguments of `calleeBodyBT`.
* `regionCoReport`: the conjuncts of `regionCoB` at a callee table.
* `imageReport`: the conjuncts of the image check `renImageB`.
* `ctReport`: the conjuncts of the constant-time check at a callee table.
* `backReport`: the stages of `regionBack`.
* `stagesReport`: the stages of `compileA` on a module at a layout.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.LinkedStages

open CatCrypt.Crypto.SecureCompilation
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.Hax (HaxModule LinkedFn)
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode (regionGateExp regionGateOkB)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionSep
open CatCrypt.Crypto.SecureCompilation.X86Backend.CalleeSegCheck
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCT (succOk)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodedCTCall (checkCertX checkAtX)
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRO (roKeepCB)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionArrKeep (regionROB)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotRen fuseRegs renB loopNames)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (frameNames frameMark)
open CatCrypt.Crypto.SecureCompilation.X86Backend.IdxInvCheck (boundFacts)
open CatCrypt.Crypto.SecureCompilation.VIR.LprogCallCut (sites cutAt)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTVChecked (ownedCheckMCIn)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (slotArrR)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemMem (LinstrRM)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage (physImgB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrCells (cellBody)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrFrame (frameOkB)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (entryB rsOf unren)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCellFold (Slots)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageStraightCells (slotArrC)
open CatCrypt.Crypto.SecureCompilation.X86Backend.IdxInvCheck (idxInvCheckB idxAnnot)
open CatCrypt.Crypto.SecureCompilation.X86Backend.OwnedLprogTVChecked (ownedCheckMC)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemWidthN (operandName)

/-- **One line of the report**: the prefix `pre` and the name `nm` printed and flushed on
    standard error, then `f ()` evaluated, then its rendering `sh` and the milliseconds of
    the evaluation; the value is returned. -/
@[noinline] def stage {α : Type} (pre nm : String) (f : Unit → α) (sh : α → String) : IO α := do
  let e ← IO.getStderr
  e.putStr s!"{pre}{nm}: "
  e.flush
  let t0 ← IO.monoMsNow
  let v ← IO.lazyPure f
  let s := sh v
  let t1 ← IO.monoMsNow
  e.putStrLn s!"{s} [{t1 - t0} ms]"
  e.flush
  return v

/-- A Boolean stage of the report (`stage` at `toString`). -/
def check (pre nm : String) (f : Unit → Bool) : IO Bool := stage pre nm f toString

/-- An optional stage of the report, rendered as `some` or `none`. -/
def opt {α : Type} (pre nm : String) (f : Unit → Option α) : IO (Option α) :=
  stage pre nm f fun o => if o.isSome then "some" else "none"

/-- A line of the report giving the reason `s` for the last refused stage, when `s` is not
    empty. -/
def why (pre s : String) : IO Unit := do
  unless s.isEmpty do
    let e ← IO.getStderr
    e.putStrLn s!"{pre}  reason: {s}"
    e.flush

/-- The reason the check `calleeChecksB 01` is `false`: the first of the conditions it joins that
    fails, with the function it fails at. The empty string when it holds. -/
def keepPoolWhy (T : CalleeTab) : String :=
  if !decide T.names.Nodup then "the names of the linked functions are not distinct"
  else
    match T.fns.find? fun c => !X86Backend.Callee.keepPoolB c.sig T.pool with
    | some c => s!"{c.name}: the signature does not pass keepPoolB at the pool of the table"
    | none =>
        match T.fns.find? fun c => !c.argsSysvB with
        | some c => s!"{c.name}: the argument registers of a linked function are not a prefix \
          of the System V registers"
        | none => ""

/-- The reason the check `calleeChecksB 08` is `false` at the dead names `E`: at each refused call
    of `body`, the arguments that are dead before it, the names the call may change that are live
    after it, or the operands that `callParamsAtB` refuses. -/
def deadWhy (T : CalleeTab) (sl : String → Option (String × Nat)) (E : Nat → List String)
    (body : Lcmd) : String :=
  let site := siteFn T.lookup sl body
  "; ".intercalate <| (List.range body.length).filterMap fun p =>
    (body[p]?).bind fun bi => match bi.li_i with
    | .Lcall _ (f, _) =>
        let a := (site p).2.filter fun a => (E p).contains a
        let r := (X86Backend.ImageAddrCall.deadOut T.outOf f (site p).1 (E p) ++
          X86Backend.ImageAddrCall.exemptC (T.sigOf f)).filter fun r => !(E (p + 1)).contains r
        let o := match T.lookup f with
          | some c =>
              let ops := c.siteArgs sl body p
              if callParamsAtB c sl body p then "" else
                s!" operands {ops} refused, destination {outDestB c ops}"
          | none => " unknown symbol"
        if a.isEmpty && r.isEmpty && o.isEmpty then none
        else
          let code := ((body.take p).drop (p - 24)).map fun i => RegionDiag.instrStr i.li_i
          some s!"call at {p}: dead arguments {a}, live after the call {r}{o}, after the code \
            {" | ".intercalate code}"
    | _ => none

/-- **The checks of `calleeBodyBT` one by one**: the seventeen conjuncts of `calleeChecksB` at
    the arguments `calleeBodyBT σ nm T sl outs body ref fn` passes, numbered as in its
    definition, stopping at the first `false` one. At a `false` check `calleeSegB` (14), its
    parts follow: the shadow lists of the reference `ref` and of the image (14a), the register
    operands of the shadow lists (14b), and the first pair of entry and exit among
    `none :: sites` that `ownedCheckMCIn` refuses with `RegionDiag.ownedWhy` on its two cut
    programs (14c). The value is that of `calleeBodyBT`. -/
def calleeChecksReport (pre : String) (σ : AbiLayout) (nm : String → String) (T : CalleeTab)
    (sl : String → Option (String × Nat)) (outs : List String) (body : Lcmd)
    (ref : List LinstrRM) (fn : String) : IO Bool := do
  let img := X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl body) body
  let D := deadTab img outs
  let fin := freshLabel (ref ++ img)
  let P := T.tab
  let c (k : String) (f : Unit → Bool) : IO Bool := check pre s!"calleeChecksB {k}" f
  unless ← c "01 keepPool" (fun _ => decide T.names.Nodup
      && (T.fns.all fun c => X86Backend.Callee.keepPoolB c.sig T.pool)
      && T.fns.all (·.argsSysvB)) do
    why pre (keepPoolWhy T)
    return false
  unless ← c "02 code" (fun _ => calleeCodeBT T sl body) do return false
  unless ← c "03 callSyms" (fun _ => callSymsB (fun g => T.names.contains g) ref) do
    return false
  unless ← c "04 decode" (fun _ => (decodeSites T.lookup sl body).isSome) do return false
  unless ← c "05 cutRef" (fun _ => calleeCutB P fin ref) do return false
  unless ← c "06 cutImg" (fun _ => calleeCutB P fin img) do return false
  unless ← c "07 callSites" (fun _ => X86Backend.ImageAddrCall.callSitesB sl body) do
    return false
  unless ← c "08 dead" (fun _ => calleeDeadBT T sl D.dead body) do
    why pre (deadWhy T sl D.dead body)
    return false
  unless ← c "09 callFlags" (fun _ => X86Backend.ImageAddrCall.callFlagsB D body) do
    return false
  unless ← c "10 condLive" (fun _ => X86Backend.ImageAddrCall.condLiveB D body) do
    return false
  unless ← c "11 deadSeg" (fun _ => X86Backend.ImageAddrCall.deadSegB D img) do return false
  unless ← c "12 entryDead" (fun _ => !D.live 0) do return false
  let bf := boundFacts σ nm
  unless ← c "13 idxInv" (fun _ => X86Backend.CheckedIsaCall.idxInvCheckPB P bf
      (X86Backend.CheckedIsaCall.idxAnnotP P bf ref) ref) do
    why pre (RegionDiag.idxWhyP P bf (X86Backend.CheckedIsaCall.idxAnnotP P bf ref) ref)
    return false
  let ins := insTab ref outs
  let arr := T.arrPos
  unless ← c "14 calleeSeg" (fun _ => calleeSegB P arr fn fin ins outs ref img) do
    let _ ← stage pre "calleeSegB sites of ref" (fun _ => (sites P ref).length) toString
    let _ ← c "14a shadow lists equal" (fun _ =>
      (sites P ref).map (shadowAt ref) == (sites P img).map (shadowAt img))
    let _ ← c "14b register operands" (fun _ => (sites P ref).all fun p =>
      (shadowAt ref p).all fun q => q.2.2 == (regsOf q.2.2).map LOperand.reg)
    let es := none :: (sites P ref).map some
    let pair? ← stage pre "14c first refused (e, x)" (fun _ =>
      es.findSome? fun e => (es.find? fun x =>
        !ownedCheckMCIn (ins e) (segOutsAt arr ref ins outs x) (cutAt fn fin ref e x)
          (cutAt fn fin img (siteMap P ref img e) (siteMap P ref img x))).map (e, ·))
      fun o => match o with
        | some (e, x) => s!"e={e} x={x}"
        | none => "none"
    if let some (e, x) := pair? then
      why pre (RegionDiag.ownedWhy (segOutsAt arr ref ins outs x) (cutAt fn fin ref e x)
        (cutAt fn fin img (siteMap P ref img e) (siteMap P ref img x)))
    return false
  unless ← c "15 stackRoom" (fun _ => X86Backend.CalleeStackRoom.stackRoomB σ body T.frame) do
    return false
  unless ← c "16 frameNonneg" (fun _ => X86Backend.ImageAddrCall.frameNonnegB body T.frame) do
    return false
  let bits ← c "17 bitsDead" (fun _ =>
    X86Backend.ImageAddrCallW.bitsDeadB (frameMark (frameNames body)) D body)
  unless bits do
    why pre (RegionDiag.bitsDeadWhy (frameMark (frameNames body)) D body)
  return bits

/-- **The conjuncts of the image check `renImageB`**, one by one in the order of its definition,
    stopping at the first `false` one: the allocation check `ownedCheckMC` with the reason
    `RegionDiag.ownedWhy`, the bounds invariant `idxInvCheckB` with the reason
    `RegionDiag.idxWhy`, `physImgB`, `calleeImgBT` with the reasons `RegionDiag.callClassWhy` and
    `RegionDiag.callGateWhy` at a callee table, `frameOkB`, `entryB`, `cellsFrameB` and the
    regions of the cell arrays. The value is that of `renImageB`. -/
def imageReport (pre : String) (σ : AbiLayout) (nm : String → String)
    (ps : List (String × String)) (R : Slots) (outs : List String) (body : Lcmd)
    (B : List LinstrRM) (callee : Option CalleeTab) : IO Bool := do
  let sl := slotArrC R (slotRen (slotArrR σ nm body) (renOf ps))
  let img := calleeImgT callee sl (cellBody sl body)
  let F := boundFacts σ nm
  let c (k : String) (f : Unit → Bool) : IO Bool := check pre s!"renImageB {k}" f
  unless ← c "ownedCheckMC" (fun _ => ownedCheckMC outs B img) do
    why pre (RegionDiag.ownedWhy outs B img); return false
  unless ← c "idxInvCheckB" (fun _ => idxInvCheckB F (idxAnnot F B) B) do
    why pre (RegionDiag.idxWhy F (idxAnnot F B) B); return false
  unless ← c "physImgB" (fun _ => physImgB sl (cellBody sl body)) do return false
  unless ← c "calleeImgBT" (fun _ => calleeImgBT callee sl R outs body) do
    let some T := callee | why pre (RegionDiag.imgWhy sl R outs body); return false
    why pre (RegionDiag.callClassWhy T.frame body)
    why pre (RegionDiag.callGateWhy (X86Backend.ImageStraightCells.frameMarkC R body) sl
      (cellBody sl body))
    return false
  unless ← c "frameOkB" (fun _ => frameOkB σ body) do return false
  unless ← c "entryB" (fun _ => entryB σ nm body) do return false
  unless ← c "cellsFrameB" (fun _ => cellsFrameB σ ps R body) do return false
  c "cell arrays" (fun _ => R.all fun p =>
    X86Backend.DecodeGenMem.regLen (rsOf σ) (unren ps p.1) == p.2 && renOf ps (unren ps p.1) == p.1)

open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemExportRewrites (mulxFree) in
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemFuseMulHi (clsB) in
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageCoalesceCfg (coCfgB) in
/-- **The conjuncts of `regionCoB` at the callee table `T`**, one by one in the order of its
    definition: the leading conjunct (the names of `T` pairwise distinct, `commonCallsT?`,
    `regionFreshB`), the instruction classes, `coCfgB`, the fixed entry names, the checks of
    `calleeBodyBT` (`calleeChecksReport`) and the empty cell list, `renB`, the observed and
    returned names, `regionResultB`, `regionMergeB`, `regionNopB`, `regionSitesB`,
    `regionFoldB` and those of `renImageB` (`imageReport`); stopping at the first `false` one,
    with the reason of `RegionDiag.regionCoWhy` where it has one. -/
def regionCoReport (pre : String) (σ : AbiLayout) (nm : String → String) (body : Lcmd)
    (t : JasminTy) (code : List LinstrRM) (res : List LOperand) (cert : List (String × String))
    (T : CalleeTab) (fn : String) : IO Bool := do
  let callee := some T
  let codeC := calleeCodeT callee code
  let cp := regionCopy σ nm t callee codeC res
  let C := regionCoCode σ nm t codeC res cp
  let ρ := canonMemrefName (regionAliasTab σ nm t callee res C)
  let obs := regionCoObs t (regionOut cp res)
  let LA := liveArrTab C obs (calleeAAT callee) (calleeAOT callee)
  let c (k : String) (f : Unit → Bool) : IO Bool := check pre s!"regionCoB {k}" f
  let w (k : String) : IO Unit :=
    why pre (RegionDiag.regionCoWhy k σ nm body t code res cert callee)
  unless ← c "names nodup" (fun _ => decide T.names.Nodup) do return false
  unless ← c "commonCallsT?" (fun _ => (LprogCallCut.commonCallsT? T.common code).isSome) do
    return false
  unless ← c "regionFreshB" (fun _ => regionFreshB σ nm t T code res) do return false
  unless ← c "coClass" (fun _ => C.all fun i => clsB i && mulxFree i) do
    w "coClass"; return false
  unless ← c "coCfgB" (fun _ =>
      coCfgB ρ C (tabAt LA) obs (calleeAAT callee) (calleeAOT callee)) do
    w "coCfgB"; return false
  unless ← c "coEntryFix" (fun _ => (tabAt LA 0).all fun x => ρ x == x) do
    w "coEntryFix"; return false
  let d := regionCoParts σ nm body t codeC res cert callee
  let sl := slotRen (slotArrR σ nm body) (renOf d.ps)
  unless ← calleeChecksReport pre σ nm T sl d.outs body d.ref fn do return false
  unless ← c "cells empty" (fun _ => d.cells.isEmpty) do return false
  let B := regionCoBody σ nm t codeC res callee
  unless ← c "renB" (fun _ => renB σ nm [] B d.ps) do w "renB"; return false
  unless ← c "observed names" (fun _ => obs.all fun A => (loopNames B).contains (ρ A)) do
    return false
  unless ← c "returned names" (fun _ => (regionRet σ nm t res).toList.all fun p =>
      (loopNames B).contains p.2 && renOf d.ps p.2 == p.2) do return false
  unless ← c "regionResultB" (fun _ => regionResultB σ nm body t
      ((regionOut cp res).map fun op => .reg (ρ (operandName op)))) do return false
  unless ← c "regionMergeB" (fun _ => regionMergeB d) do
    why pre (RegionDiag.regionMergeWhy d); return false
  unless ← c "regionNopB" (fun _ => regionNopB d) do
    why pre (RegionDiag.regionNopWhy d); return false
  unless ← c "regionSitesB" (fun _ => regionSitesB (fuseRegs σ nm) d) do return false
  unless ← c "regionFoldB" (fun _ => regionFoldB d) do return false
  imageReport s!"{pre}regionCoB " σ nm d.ps d.cells (d.outs ++ d.cellOuts) body d.ref callee

/-- A decoded instruction as text. -/
def rinstrStr : X86Backend.LprogBytesDecode.RInstr → String
  | .op i => reprStr i
  | .jcc c t => s!"jcc {c} {t}"
  | .ret => "ret"
  | .push r => s!"push {r}"
  | .pop r => s!"pop {r}"
  | .call t => s!"call {t}"

/-- **The conjuncts of the constant-time check `calleeCtB` at a callee table `T`**: the program
    `calleeProg T b`, the entry condition `succOk` of the trimmed certificate, `checkCertX` and
    `memCheckXT`; at a refused instruction of the last two, its position, the instruction and the
    certificate there. It prints lines only. -/
def ctReport (pre : String) (σ : AbiLayout) (T : CalleeTab) (b : Lcmd) : IO Unit := do
  let some p ← opt pre "calleeCtB program" (fun _ => calleeProg T b) | return
  let n := p.length
  let C := σ.ctCertRXT T.clobB T.frame (T.ctDst n) p
  let F := σ.ctFrameRXT T.clobB T.frame (T.ctDst n) p
  let M := inferMX σ T.clobB T.frame (T.ctDst n) p
  let at' (k : Nat) : String := s!"instruction {k} of {n}: {((p[k]?).map rinstrStr).getD ""}"
  unless ← check pre "calleeCtB succOk at the entry" (fun _ => succOk C 0 σ.pubAS) do
    why pre s!"certificate {reprStr (C.getD 0 none)}; public set {reprStr σ.pubAS}"
  unless ← check pre "calleeCtB checkCertX" (fun _ => checkCertX ctRegime F (T.ctIfc n)
      (keptRegsX T.clobB C) (keptCellsX T.frame C) p C) do
    if let some k := (List.range n).find? fun k => !checkAtX ctRegime F (T.ctIfc n)
        (keptRegsX T.clobB C) (keptCellsX T.frame C) p C k then
      why pre s!"{at' k}; certificate {reprStr (C.getD k none)}; next {reprStr (C.getD (k + 1) none)}"
  unless ← check pre "calleeCtB memCheckXT" (fun _ => memCheckXT σ T.clobB T.frame (T.ctDst n) F p M) do
    if let some k := (List.range n).find? fun k => !checkAtMXT σ T.clobB T.frame (T.ctDst n) F p M k then
      why pre s!"{at' k}; facts {reprStr (M.getD k none)}"
      for j in List.range (min 14 (n - (k - 9))) do why pre s!"  {k - 9 + j}: {((p[k - 9 + j]?).map rinstrStr).getD ""}"

/-- **The stages of `regionBack`** on the widened program `q` at the linked data `linked`:
    `regionExportableB` of the legalized program, `exportR`, `regionCallee`, `regionLprogC`,
    the first body of `regionPrinted`, the bytes `calleeBytes` (`calleeLinkB` at a table),
    then the conjuncts of the gate: `regionGateOkB`, `regionCoB` (`regionCoReport` at a
    table) and `calleeCtB`. The value is whether every stage holds. On a program with a `call`
    the read-only check `regionROTB` (`regionROB` without a table, `roKeepCB` at the parts the
    gate computes at a table) is printed before the gate and does not enter the value. -/
def backReport (pre : String) (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect}
    {t : JasminTy} (q : NFProg jasminDialect Γ [t]) (linked : List CalleeData) : IO Bool := do
  let lq := legalizeRegion q
  unless ← check pre "regionExportableB (legalizeRegion q)" (fun _ => regionExportableB lq) do
    why pre ((RegionDiag.exportableWhy lq).getD ""); return false
  let some r0 ← opt pre "exportR" (fun _ => exportR Γ.length a.fname lq Γ.length 0)
    | return false
  let some callee ← stage pre "regionCallee" (fun _ => regionCallee linked lq r0.code)
      (fun o => match o with
        | none => "none"
        | some none => "some (no callee table)"
        | some (some T) => s!"some (table {" ".intercalate T.names})")
    | return false
  let r := regionWebsAt (regionWebsEx σ exportReg) callee r0
  let g := regionGateExp a callee t r
  let some (P, cert) ← opt pre "regionLprogC" (fun _ =>
      regionLprogC a lq callee (regionWebsEx σ exportReg))
    | return false
  let some b ← opt pre "firstBody (regionPrinted P)" (fun _ => firstBody (regionPrinted P))
    | return false
  match callee with
  | none =>
      let some _ ← opt pre "calleeBytes (encodeLfundefBytesChecked)" (fun _ =>
          calleeBytes none b) | return false
  | some T =>
      unless ← check pre "calleeLinkB" (fun _ => calleeLinkB T b) do
        why pre (RegionDiag.calleeLinkWhy T b); return false
  unless q.callFree do
    let _ ← check pre "read-only check (not a conjunct)" (fun _ => match callee with
        | none => regionROB σ a q
        | some T =>
            let d := regionCoParts σ exportReg b t (calleeCodeT (some T) r.code) r.res cert
              (some T)
            let sl := slotRen (slotArrR σ exportReg b) (renOf d.ps)
            roKeepCB σ exportReg d.ps sl (calleeAOT (some T))
              (X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl b) b))
  unless ← check pre "regionGateOkB" (fun _ => regionGateOkB σ a callee t r) do return false
  match callee with
  | none =>
      unless ← check pre "regionCoB" (fun _ =>
          regionCoB σ exportReg b t g.code g.res cert none a.fname) do return false
  | some T =>
      unless ← regionCoReport pre σ exportReg b t g.code g.res cert T a.fname do return false
  let ok ← check pre "calleeCtB" (fun _ => calleeCtB σ exportReg callee b t g.code g.res cert)
  unless ok do
    if let some T := callee then ctReport pre σ T b
  if ok && !q.callFree then
    let _ ← check pre "callee-saved restore check (not a conjunct)" (fun _ =>
      LinkRestoreRegs.restoreCallB P)
  return ok

/-- **The stages of `compileA m σ₀ fname`**, printed one per line on standard error with the
    prefix `haxc: fname: stage`: `pairStage`, the front `haxEntry.chainNF`,
    `regionExportableB`, `narrowPrep` and the stages of `regionBack` (`backReport`) at
    the data `LinkedFn.calleeData` of the linked functions of the module after `pairStage`, as
    `compileARegion` passes them; a last line states whether every stage holds. -/
def stagesReport (m : HaxModule) (σ₀ : AbiLayout) (fname : String) : IO Bool := do
  let pre := s!"haxc: {fname}: stage "
  let x ← stage pre "pairStage" (fun _ => pairStage m σ₀) (fun _ => "done")
  let σ := x.2
  let linked := x.1.linked.filterMap LinkedFn.calleeData
  let _ ← stage pre "linked callee data" (fun _ => linked.map (·.name))
    (fun ns => if ns.isEmpty then "none" else " ".intercalate ns)
  let some ⟨_, p⟩ ← opt pre "chainNF (haxEntry)" (fun _ => haxEntry.chainNF x.1 σ)
    | return false
  unless ← check pre "regionExportableB" (fun _ => regionExportableB p) do
    why pre ((RegionDiag.exportableWhy p).getD ""); return false
  let some q ← opt pre "narrowPrep" (fun _ => VIR.NarrowWords.narrowPrep p) | return false
  let ok ← backReport pre σ (haxEntry.names fname σ) q linked
  let e ← IO.getStderr
  e.putStrLn s!"{pre}all stages hold: {ok}"
  e.flush
  return ok

end CatCrypt.Crypto.SecureCompilation.Haxc.LinkedStages
