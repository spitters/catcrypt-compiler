/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.Haxc.LinkedStages
import CatCrypt.Crypto.SecureCompilation.Haxc.CensusCore
import CatCrypt.Crypto.SecureCompilation.Haxc.R3ULinkedInstance
import CatCrypt.Crypto.Primitives.HMACMulti

/-!
# Stage reports of `compileA` at SHA-256 block loops of a run-time length

Each entry calls the linked SHA-256 compression `Sha256Linked.sha256KernelLit` inside a
counted loop whose upper bound is a scalar parameter `n`, bounded by the layout. For each entry
`reports` runs `LinkedStages.stagesReport`, which prints one line per stage, and `Census.pipeRun`,
which names the refusing stage and construct. Nothing is asserted.

## Main definitions

* `modA`: the call alone in the loop; accepted.
* `modB`: the block loop over a padded message of `n ≤ 4` blocks given as 64 words; each trip copies
  the chaining words to `s[0..8]` and the 16 words of block `b` to `s[8..24]`, then calls the
  compression; accepted.
* `modC`: FIPS 180-4 padding in the source over a message of `L` bytes, one byte per word, `n ≤ 2`;
  refused at `idxInv`, since the index annotation does not carry the bound of the let-bound word
  index into the inner loop.
* `modC2`: as `modC` with the byte index written directly; refused at `instrOKWB` of the calling
  class, since the unsigned comparison `p < L` lowers to an `ADCXHI` into a frame slot.
* `modC3`: as `modC2` with a carried flag `past` and equality tests only; accepted.
* `reports`: the reports of all entries.
-/

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Probes.Sha256VarlenProbe

open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.Haxc.R3ULinkedInstance (arr8 arr24 usz)
open CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha256Linked (sha256KernelLit)
open CatCrypt.Crypto.Hax (HaxModule)
open _root_.Hax (TExpr ImpType)

/-- The type `u64`. -/
abbrev u64T : ImpType := .uint .w64

/-- The type of an array of 64 words. -/
abbrev arr64 : ImpType := .array (.uint .w64) 64

/-- The type of an array of 128 words. -/
abbrev arr128 : ImpType := .array (.uint .w64) 128

/-- A variable of type `t`. -/
def v (x : String) (t : ImpType) : TExpr := .mk (.var x) t

/-- An integer literal of type `t`. -/
def lit (n : Int) (t : ImpType) : TExpr := .mk (.lit (.int n)) t

/-- A call of `f` with result type `t`. -/
def ap (f : String) (as : List TExpr) (t : ImpType) : TExpr := .mk (.app f as) t

/-- The statement `x = e;` at the type `t` of `x`, in the shape of the extraction. -/
def asg (x : String) (t : ImpType) (e : TExpr) : TExpr :=
  .mk (.seq (.mk (.letBind x e (.mk (.var x) t)) t) (.mk .unitVal .unit)) .unit

/-- The sequence of two statements. -/
def sq (a b : TExpr) : TExpr := .mk (.seq a b) .unit

/-- The statement `a[i] = e;` on the array `a` of type `t`. -/
def upd (a : String) (t : ImpType) (i e : TExpr) : TExpr :=
  asg a t (ap "array_update" [v a t, i, e] t)

/-- The counted loop `for i in lo..hi { body }`. -/
def forL (i : String) (lo hi body : TExpr) : TExpr :=
  .mk (.forFold i lo hi body) .unit

/-- The binding `let x = e; body` of result type `t`. -/
def letIn (x : String) (e body : TExpr) (t : ImpType) : TExpr := .mk (.letBind x e body) t

/-- `a + b` on indices. -/
def addS (a b : TExpr) : TExpr := ap "wrapping_add#size" [a, b] usz

/-- `a * b` on indices. -/
def mulS (a b : TExpr) : TExpr := ap "wrapping_mul#size" [a, b] usz

/-- The call of the linked compression, `o = sha256_compress(o, s);` -/
def callK : TExpr := asg "o" arr8 (ap "sha256_compress" [v "o" arr8, v "s" arr24] arr8)

/-- The copy loop `for i in 0..8 { s[i] = o[i] }`. -/
def copyChain : TExpr :=
  forL "i" (lit 0 usz) (lit 8 usz)
    (upd "s" arr24 (v "i" usz) (ap "index" [v "o" arr8, v "i" usz] u64T))

/-- The entry with the arrays `o` and `s` rebound, the statement `stmt`, and the result `o`. -/
def wrap (stmt : TExpr) : TExpr :=
  letIn "o" (v "o" arr8) (letIn "s" (v "s" arr24) (.mk (.seq stmt (v "o" arr8)) arr8) arr8) arr8

/-! ## Entry A: the call alone in a loop of run-time length -/

/-- `for b in 0..n { o = sha256_compress(o, s) }; o`. -/
def entryA : TExpr := wrap (forL "b" (lit 0 usz) (v "n" usz) callK)

/-- `o` at `%rdi`, `s` at `%rsi`, the count `n ≤ 4` in `%rdx`. -/
def abiA : AbiLayout :=
  { args := [⟨"o", "%rdi", .words 8⟩, ⟨"s", "%rsi", .words 24⟩, ⟨"n", "%rdx", .scalar⟩]
    consts := [], result := .words "%rdi" 8, bounds := [("%rdx", 4)], frameLo := -16384,
    frameHi := -8 }

/-- The module of `entryA` with the linked kernel. -/
def modA : HaxModule := ⟨entryA, [], 0, [sha256KernelLit]⟩

/-! ## Entry B: the block loop over padded message words -/

/-- The load loop `for j in 0..16 { s[8 + j] = m[16 b + j] }`. -/
def loadWords : TExpr :=
  forL "j" (lit 0 usz) (lit 16 usz)
    (upd "s" arr24 (addS (lit 8 usz) (v "j" usz))
      (ap "index" [v "m" arr64, addS (mulS (lit 16 usz) (v "b" usz)) (v "j" usz)] u64T))

/-- The block loop over `n` blocks of the padded words `m`. -/
def entryB : TExpr :=
  wrap (forL "b" (lit 0 usz) (v "n" usz) (sq copyChain (sq loadWords callK)))

/-- `o` at `%rdi`, `s` at `%rsi`, `m` (64 words) at `%rdx`, the count `n ≤ 4` in `%rcx`. -/
def abiB : AbiLayout :=
  { args := [⟨"o", "%rdi", .words 8⟩, ⟨"s", "%rsi", .words 24⟩, ⟨"m", "%rdx", .words 64⟩,
      ⟨"n", "%rcx", .scalar⟩]
    consts := [], result := .words "%rdi" 8, bounds := [("%rcx", 4)], frameLo := -16384,
    frameHi := -8 }

/-- The module of `entryB` with the linked kernel. -/
def modB : HaxModule := ⟨entryB, [], 0, [sha256KernelLit]⟩

/-! ## Entry C: the block loop with padding in the source -/

/-- The padded byte at `p`: `m[p]` below `L`, `0x80` at `L`, `0` after. -/
def padByte : TExpr :=
  ap "select" [ap "Lt" [v "p" usz, v "L" usz] .bool, ap "index" [v "m" arr128, v "p" usz] u64T,
    ap "select" [ap "Eq" [v "p" usz, v "L" usz] .bool, lit 0x80 u64T, lit 0 u64T] u64T] u64T

/-- The word `j` of block `b` of the padded message, stored at `s[8 + j]`. -/
def padWord : TExpr :=
  letIn "g" (addS (mulS (lit 16 usz) (v "b" usz)) (v "j" usz))
    (letIn "w" (lit 0 u64T)
      (sq
        (forL "k" (lit 0 usz) (lit 4 usz)
          (letIn "p" (addS (mulS (lit 4 usz) (v "g" usz)) (v "k" usz))
            (asg "w" u64T
              (ap "BitOr#64" [ap "Shl#64" [v "w" u64T, lit 8 u64T] u64T, padByte] u64T)) .unit))
        (sq
          (asg "w" u64T
            (ap "select" [ap "Eq" [v "g" usz,
                ap "wrapping_sub#size" [mulS (lit 16 usz) (v "n" usz), lit 2 usz] usz] .bool,
              ap "Shr#64" [v "L" usz, lit 29 u64T] u64T, v "w" u64T] u64T))
          (sq
            (asg "w" u64T
              (ap "select" [ap "Eq" [v "g" usz,
                  ap "wrapping_sub#size" [mulS (lit 16 usz) (v "n" usz), lit 1 usz] usz] .bool,
                ap "BitAnd#64" [ap "Shl#64" [v "L" usz, lit 3 u64T] u64T, lit 0xffffffff u64T]
                  u64T, v "w" u64T] u64T))
            (upd "s" arr24 (addS (lit 8 usz) (v "j" usz)) (v "w" u64T)))))
      .unit) .unit

/-- The block loop over `n` padded blocks of the `L` message bytes `m`. -/
def entryC : TExpr :=
  wrap (forL "b" (lit 0 usz) (v "n" usz)
    (sq copyChain (sq (forL "j" (lit 0 usz) (lit 16 usz) padWord) callK)))

/-- `o` at `%rdi`, `s` at `%rsi`, `m` (128 words) at `%rdx`, the length `L` in `%rcx`, the count
    `n ≤ 2` in `%r8`. -/
def abiC : AbiLayout :=
  { args := [⟨"o", "%rdi", .words 8⟩, ⟨"s", "%rsi", .words 24⟩, ⟨"m", "%rdx", .words 128⟩,
      ⟨"L", "%rcx", .scalar⟩, ⟨"n", "%r8", .scalar⟩]
    consts := [], result := .words "%rdi" 8, bounds := [("%r8", 2)], frameLo := -16384,
    frameHi := -8 }

/-- The module of `entryC` with the linked kernel. -/
def modC : HaxModule := ⟨entryC, [], 0, [sha256KernelLit]⟩

/-! ## Entry C2: entry C with the byte index affine in the loop counters -/

/-- The word `j` of block `b` as in `padWord`, with the byte index `64 b + 4 j + k` written out
    rather than through the let-bound word index `g`, whose bound the index check of entry C
    does not carry into the inner loop. -/
def padWord2 : TExpr :=
  letIn "g" (addS (mulS (lit 16 usz) (v "b" usz)) (v "j" usz))
    (letIn "w" (lit 0 u64T)
      (sq
        (forL "k" (lit 0 usz) (lit 4 usz)
          (letIn "p" (addS (addS (mulS (lit 64 usz) (v "b" usz)) (mulS (lit 4 usz) (v "j" usz)))
              (v "k" usz))
            (asg "w" u64T
              (ap "BitOr#64" [ap "Shl#64" [v "w" u64T, lit 8 u64T] u64T, padByte] u64T)) .unit))
        (sq
          (asg "w" u64T
            (ap "select" [ap "Eq" [v "g" usz,
                ap "wrapping_sub#size" [mulS (lit 16 usz) (v "n" usz), lit 2 usz] usz] .bool,
              ap "Shr#64" [v "L" usz, lit 29 u64T] u64T, v "w" u64T] u64T))
          (sq
            (asg "w" u64T
              (ap "select" [ap "Eq" [v "g" usz,
                  ap "wrapping_sub#size" [mulS (lit 16 usz) (v "n" usz), lit 1 usz] usz] .bool,
                ap "BitAnd#64" [ap "Shl#64" [v "L" usz, lit 3 u64T] u64T, lit 0xffffffff u64T]
                  u64T, v "w" u64T] u64T))
            (upd "s" arr24 (addS (lit 8 usz) (v "j" usz)) (v "w" u64T)))))
      .unit) .unit

/-- Entry C with `padWord2`. -/
def entryC2 : TExpr :=
  wrap (forL "b" (lit 0 usz) (v "n" usz)
    (sq copyChain (sq (forL "j" (lit 0 usz) (lit 16 usz) padWord2) callK)))

/-- The module of `entryC2` with the linked kernel, at the layout `abiC`. -/
def modC2 : HaxModule := ⟨entryC2, [], 0, [sha256KernelLit]⟩

/-! ## Entry C3: entry C2 with the padding test by equality only

An ordering `Lt` lowers to the carry chain `ADCX`/`ADCXHI` of `x + ~~~y + c` (`NFToCat.geChain`),
and in C2 one `ADCXHI` of that chain is outside the printed class of a calling body
(`instrOKWB`, round 5). C3 has no ordering: a word `past`, carried through the loops, becomes
`1` at the byte index `L`; the padded byte is `0x80` at `L`, `0` after it, and `m[p]` before. -/

/-- The padded byte at `p` from the flag `past` of the indices before `p`. -/
def padByte3 : TExpr :=
  ap "select" [ap "Eq" [v "p" usz, v "L" usz] .bool, lit 0x80 u64T,
    ap "select" [ap "Eq" [v "past" u64T, lit 1 u64T] .bool, lit 0 u64T,
      ap "index" [v "m" arr128, v "p" usz] u64T] u64T] u64T

/-- The word `j` of block `b` as in `padWord2`, with `padByte3` and the update of `past`. -/
def padWord3 : TExpr :=
  letIn "g" (addS (mulS (lit 16 usz) (v "b" usz)) (v "j" usz))
    (letIn "w" (lit 0 u64T)
      (sq
        (forL "k" (lit 0 usz) (lit 4 usz)
          (letIn "p" (addS (addS (mulS (lit 64 usz) (v "b" usz)) (mulS (lit 4 usz) (v "j" usz)))
              (v "k" usz))
            (sq
              (asg "w" u64T
                (ap "BitOr#64" [ap "Shl#64" [v "w" u64T, lit 8 u64T] u64T, padByte3] u64T))
              (asg "past" u64T
                (ap "select" [ap "Eq" [v "p" usz, v "L" usz] .bool, lit 1 u64T, v "past" u64T]
                  u64T))) .unit))
        (sq
          (asg "w" u64T
            (ap "select" [ap "Eq" [v "g" usz,
                ap "wrapping_sub#size" [mulS (lit 16 usz) (v "n" usz), lit 2 usz] usz] .bool,
              ap "Shr#64" [v "L" usz, lit 29 u64T] u64T, v "w" u64T] u64T))
          (sq
            (asg "w" u64T
              (ap "select" [ap "Eq" [v "g" usz,
                  ap "wrapping_sub#size" [mulS (lit 16 usz) (v "n" usz), lit 1 usz] usz] .bool,
                ap "BitAnd#64" [ap "Shl#64" [v "L" usz, lit 3 u64T] u64T, lit 0xffffffff u64T]
                  u64T, v "w" u64T] u64T))
            (upd "s" arr24 (addS (lit 8 usz) (v "j" usz)) (v "w" u64T)))))
      .unit) .unit

/-- Entry C with `padWord3` and the flag `past` bound to `0` before the block loop. -/
def entryC3 : TExpr :=
  letIn "o" (v "o" arr8) (letIn "s" (v "s" arr24) (letIn "past" (lit 0 u64T)
    (.mk (.seq (forL "b" (lit 0 usz) (v "n" usz)
        (sq copyChain (sq (forL "j" (lit 0 usz) (lit 16 usz) padWord3) callK)))
      (v "o" arr8)) arr8) arr8) arr8) arr8

/-- The module of `entryC3` with the linked kernel, at the layout `abiC`. -/
def modC3 : HaxModule := ⟨entryC3, [], 0, [sha256KernelLit]⟩

/-! ## The conjuncts of `renImageB` -/

section RenImageDiag

open CatCrypt.Crypto.SecureCompilation
open CatCrypt.Crypto.Hax (LinkedFn)
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode (regionGateExp regionGateOkB)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionSep
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotRen)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (slotArrR)
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkedStages (check why)

/-- The eight conjuncts of `renImageB` at the arguments `regionCoReport` passes, one line each,
    with `RegionDiag.ownedWhy`, `RegionDiag.idxWhy` and `RegionDiag.frameWhy` at a `false` one.
    The steps before them are those of `LinkedStages.backReport`, without their checks. -/
def renImageParts (pre : String) (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect}
    {t : JasminTy} (q : NFProg jasminDialect Γ [t]) (linked : List CalleeData) : IO Unit := do
  let lq := legalizeRegion q
  let some r0 := exportR Γ.length a.fname lq Γ.length 0 | IO.eprintln s!"{pre}exportR none"
  let some callee := regionCallee linked lq r0.code | IO.eprintln s!"{pre}regionCallee none"
  let r := regionWebsAt (regionWebsEx σ exportReg) callee r0
  let g := regionGateExp a callee t r
  let some (P, cert) := regionLprogC a lq callee (regionWebsEx σ exportReg)
    | IO.eprintln s!"{pre}regionLprogC none"
  let some b := firstBody (regionPrinted P) | IO.eprintln s!"{pre}firstBody none"
  let codeC := calleeCodeT callee g.code
  let d := regionCoParts σ exportReg b t codeC g.res cert callee
  let sl := X86Backend.ImageStraightCells.slotArrC d.cells
    (slotRen (slotArrR σ exportReg b) (renOf d.ps))
  let outs := d.outs ++ d.cellOuts
  let img := calleeImgT callee sl (X86Backend.ImageAddrCells.cellBody sl b)
  let bf := X86Backend.IdxInvCheck.boundFacts σ exportReg
  let ann := X86Backend.IdxInvCheck.idxAnnot bf d.ref
  unless ← check pre "renImageB 1 ownedCheckMC" (fun _ =>
      X86Backend.OwnedLprogTVChecked.ownedCheckMC outs d.ref img) do
    why pre (RegionDiag.ownedWhy outs d.ref img)
  unless ← check pre "renImageB 2 idxInvCheckB" (fun _ =>
      X86Backend.IdxInvCheck.idxInvCheckB bf ann d.ref) do
    why pre (RegionDiag.idxWhy bf ann d.ref)
  let _ ← check pre "renImageB 3 physImgB" (fun _ =>
      VIR.JasminLsemAddrImage.physImgB sl (X86Backend.ImageAddrCells.cellBody sl b))
  unless ← check pre "renImageB 4 calleeImgBT" (fun _ => calleeImgBT callee sl d.cells outs b) do
    match callee with
    | none => pure ()
    | some T =>
      let w := img.map Prod.fst
      let cb := X86Backend.ImageAddrCells.cellBody sl b
      let fm := X86Backend.ImageStraightCells.frameMarkC d.cells b
      let P := X86Backend.LprogBytesDecode.Params.ofBody b
      let ins (k : Nat) : String := ((b[k]?).map fun r => RegionDiag.instrStr r.li_i).getD "-"
      let q (k : String) := s!"renImageB 4 regionImgCB {k}"
      let _ ← check pre (q "a callsTabB") (fun _ => callsTabB T.names b)
      unless ← check pre (q "b decodableLcmd") (fun _ =>
          X86Backend.DecodeLayout.decodableLcmd b) do
        why pre (RegionDiag.decodeWhy b)
      let _ ← check pre (q "c1 relocFrameB") (fun _ => X86Backend.ImageAddrCall.relocFrameB b)
      let _ ← check pre (q "c2 last ret") (fun _ =>
        b.getLast?.any fun r => X86Backend.DecodePrinted.isRetB r.li_i)
      match b.dropLast.zipIdx.find? (fun p => !(X86Backend.ImageAddrCall.remoteCallB p.1.li_i
          || X86Backend.DecodePrintedAddrW.instrOKWB b P p.1.li_i)) with
      | some (_, k) => IO.eprintln s!"{pre}{q "c3 instrOKWB"}: false at {k} of {b.length}: {ins k}"
      | none => IO.eprintln s!"{pre}{q "c3 instrOKWB"}: true"
      match (List.range b.length).find? (fun k => !(X86Backend.DecodePrintedCFG.condPrevB b k
          && X86Backend.DecodePrintedAddrW.carryPrevB b k
          && X86Backend.DecodePrintedAddrW.castPosB b k)) with
      | some k =>
        IO.eprintln s!"{pre}{q "c4 prev"}: false at {k} of {b.length}: condPrevB           {X86Backend.DecodePrintedCFG.condPrevB b k}, carryPrevB           {X86Backend.DecodePrintedAddrW.carryPrevB b k}, castPosB           {X86Backend.DecodePrintedAddrW.castPosB b k}; at {k - 2}: {ins (k - 2)}; at           {k - 1}: {ins (k - 1)}; at {k}: {ins k}"
      | none => IO.eprintln s!"{pre}{q "c4 prev"}: true"
      let _ ← check pre (q "c5 frame") (fun _ =>
        X86Backend.ImageAddrCall.callFreeB b || X86Backend.ImageAddrCall.frameNonnegB b T.frame)
      let _ ← check pre (q "d cellAccB") (fun _ => X86Backend.ImageStraightCells.cellAccB sl d.cells b)
      let _ ← check pre (q "e cellNoSlotB") (fun _ => X86Backend.ImageStraightCells.cellNoSlotB sl b)
      unless ← check pre (q "f imgGateCBW") (fun _ => X86Backend.ImageAddrCallW.imgGateCBW fm sl cb) do
        why pre (RegionDiag.callGateWhy fm sl cb)
      let _ ← check pre (q "g retOutsB") (fun _ => X86Backend.ImageAddrSimW.retOutsB fm cb outs)
      let _ ← check pre (q "h restoreB") (fun _ => restoreB w)
      let _ ← check pre (q "i outs not frame arrays") (fun _ =>
        outs.all fun r => !VIR.JasminLprogExport.faB r)
  unless ← check pre "renImageB 5 frameOkB" (fun _ =>
      X86Backend.ImageAddrFrame.frameOkB σ b) do
    why pre (RegionDiag.frameWhy σ b)
  let _ ← check pre "renImageB 6 entryB" (fun _ => X86Backend.ImageAddrRoute.entryB σ exportReg b)
  let _ ← check pre "renImageB 7 cellsFrameB" (fun _ => cellsFrameB σ d.ps d.cells b)
  let _ ← check pre "renImageB 8 cell regions" (fun _ => d.cells.all fun p =>
      X86Backend.DecodeGenMem.regLen (X86Backend.ImageAddrRoute.rsOf σ)
        (X86Backend.ImageAddrRoute.unren d.ps p.1) == p.2
      && renOf d.ps (X86Backend.ImageAddrRoute.unren d.ps p.1) == p.1)
  return ()

/-- `renImageParts` at the module `m`, through the front of `LinkedStages.stagesReport`. -/
def renImageReport (m : HaxModule) (σ₀ : AbiLayout) (fname : String) : IO Unit := do
  let pre := s!"haxc: {fname}: "
  let x := pairStage m σ₀
  let σ := x.2
  let linked := x.1.linked.filterMap LinkedFn.calleeData
  let some ⟨_, p⟩ := haxEntry.chainNF x.1 σ | IO.eprintln s!"{pre}chainNF none"
  let some q := VIR.NarrowWords.narrowPrep p | IO.eprintln s!"{pre}narrowPrep none"
  renImageParts pre σ (haxEntry.names fname σ) q linked

end RenImageDiag


/-! ## The read-only check by argument -/

section RODiag

open CatCrypt.Crypto.SecureCompilation
open CatCrypt.Crypto.Hax (LinkedFn)
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport.ExportRegions
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionFrameCode (regionGateExp)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionSep
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemRenameLoop (renOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ImageAddrRoute (slotRen unren)
open CatCrypt.Crypto.SecureCompilation.Haxc.FrameSlotMap (slotArrR)
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLsemAddrImage (slotOfReg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.DecodeGenNode (abiReg)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LinkedFnContract (isResRegion)
open CatCrypt.Crypto.SecureCompilation.Haxc.RegionArrKeep (noArrWriteB)
open CatCrypt.Crypto.SecureCompilation.Haxc.LinkKeepRO (regionROTB callOutFreeB)

/-- The conjuncts of `roKeepCB` for each array parameter, at the parts `regionROTB` computes
    (after the frame renaming `regionGateExp`) and, for comparison, at the parts the line of
    `LinkedStages.backReport` computes (the webs before `regionGateExp`). -/
def roParts (pre : String) (σ : AbiLayout) (a : AbiNames) {Γ : Ctxt jasminDialect}
    {t : JasminTy} (q : NFProg jasminDialect Γ [t]) (linked : List CalleeData) : IO Unit := do
  IO.eprintln s!"{pre}regionROTB: {regionROTB σ a q linked}"
  let lq := legalizeRegion q
  let some r0 := exportR Γ.length a.fname lq Γ.length 0 | IO.eprintln s!"{pre}exportR none"
  let some (some T) := regionCallee linked lq r0.code | IO.eprintln s!"{pre}no callee table"
  let some (P, cert) := regionLprogC a lq (some T) (regionWebsEx σ exportReg)
    | IO.eprintln s!"{pre}regionLprogC none"
  let some b := firstBody (regionPrinted P) | IO.eprintln s!"{pre}firstBody none"
  let w := regionWebsAt (regionWebsEx σ exportReg) (some T) r0
  let g := regionGateExp a (some T) t w
  for (tag, code, res) in [("gate", g.code, g.res), ("webs", w.code, w.res)] do
    let d := regionCoParts σ exportReg b t (calleeCodeT (some T) code) res cert (some T)
    let sl := slotRen (slotArrR σ exportReg b) (renOf d.ps)
    let ao := calleeAOT (some T)
    let img := X86Backend.ImageAddrCall.callImg sl (siteFn T.lookup sl b) b
    IO.eprintln s!"{pre}[{tag}] roKeepCB: {LinkKeepRO.roKeepCB σ exportReg d.ps sl ao img}"
    for j in List.range σ.args.length do
      match σ.args[j]? with
      | some x =>
        match x.kind with
        | .words n =>
          let A := renOf d.ps (argName j)
          IO.eprintln s!"{pre}[{tag}] arg {j} {x.name} at {x.reg}, {n} words: result region {isResRegion σ (x.reg, n)}; slot {sl (slotOfReg (exportReg x.reg)) == some (A, n)} (slot map {repr (sl (slotOfReg (exportReg x.reg)))}, wanted {A}); abiReg {abiReg σ (argName j) == some x.reg}; unren {unren d.ps A == argName j}; no store {img.all (noArrWriteB A)}; no call result {callOutFreeB ao A img}"
        | .scalar => pure ()
      | none => pure ()

/-- `roParts` at the module `m`, through the front of `LinkedStages.stagesReport`. -/
def roReport (m : HaxModule) (σ₀ : AbiLayout) (fname : String) : IO Unit := do
  let pre := s!"haxc: {fname}: "
  let x := pairStage m σ₀
  let σ := x.2
  let linked := x.1.linked.filterMap LinkedFn.calleeData
  let some ⟨_, p⟩ := haxEntry.chainNF x.1 σ | IO.eprintln s!"{pre}chainNF none"
  let some q := VIR.NarrowWords.narrowPrep p | IO.eprintln s!"{pre}narrowPrep none"
  roParts pre σ (haxEntry.names fname σ) q linked

end RODiag

/-! ## The source run of entry C3 against `sha256Multi` -/

section SrcRun

open _root_.Hax (Value Env)
open CatCrypt.Crypto.Primitives.HMACMulti (sha256Multi)

/-- An array value of `k` integer words. -/
def wordsV (k : Nat) (f : Nat → Nat) : Value := .array ((List.range k).map fun i => .int (f i))

/-- The source environment of entry C3 on the message `msg` (one byte per word, `cap` words):
    `o` the SHA-256 initial value, `s` zero, `L` the length, `n = (L + 8) / 64 + 1`. -/
def envC3 (cap : Nat) (msg : List UInt8) : Env := fun y =>
  if y = "o" then some (wordsV 8 fun i =>
    if h : i < 8 then (HashTemplate.sha256P.H0 ⟨i, h⟩).toNat else 0)
  else if y = "s" then some (wordsV 24 fun _ => 0)
  else if y = "m" then some (wordsV cap fun i => (msg.getD i 0).toNat)
  else if y = "L" then some (.int msg.length)
  else if y = "n" then some (.int ((msg.length + 8) / 64 + 1))
  else none

/-- The digest bytes of the source run of entry C3 at the module `modC3`, or `none`. -/
def runC3 (msg : List UInt8) : Option (List UInt8) :=
  match ((_root_.Hax.InlineLocalClosures.denoteSpine (modC3.table CatCrypt.Crypto.Hax.hax64WExit 0)
      64 entryC3.erase).run (envC3 128 msg)).1 with
  | .val (.array vs) =>
      if vs.length = 8 then
        some (List.ofFn (Primitives.SHA256.serializeState fun i : Fin 8 =>
          UInt32.ofNat (match vs[i.1]? with | some (.int x) => x.toNat | _ => 0)))
      else none
  | _ => none

/-- A test message of `L` bytes. -/
def msgOf (L : Nat) : List UInt8 := (List.range L).map fun i => UInt8.ofNat (7 * i + 13)

end SrcRun

/-! ## The reports -/

/-- The line of `Census.pipeRun` at a module, a function name and a layout. -/
def runLine (m : HaxModule) (fname : String) (σ : AbiLayout) : String :=
  let r := Census.pipeRun m fname σ
  s!"pipeRun {fname}: stage {r.stage}; construct {r.construct}; regionWhy {r.regionWhy}"

/-- The stage report and the `pipeRun` line of an entry, both printed. -/
def report (m : HaxModule) (fname : String) (σ : AbiLayout) : IO Unit := do
  let ok ← LinkedStages.stagesReport m σ fname
  IO.println s!"stagesReport {fname}: {ok}"
  IO.println (runLine m fname σ)

/-- All reports of the entries, and the comparison of the source runs of entry C3 with
    `sha256Multi` at seven message lengths. It compiles the entries, so it is run from compiled
    code and is not evaluated here: the interpreter needs hours for it. -/
def reports : IO Unit := do
  report modA "sha256_varlen_a" abiA
  report modB "sha256_varlen_b" abiB
  report modC "sha256_varlen_c" abiC
  report modC2 "sha256_varlen_c2" abiC
  renImageReport modC2 abiC "sha256_varlen_c2"
  report modC3 "sha256_varlen_c3" abiC
  renImageReport modC3 abiC "sha256_varlen_c3"
  roReport modB abiB "sha256_varlen_b"
  roReport modC3 abiC "sha256_varlen_c3"
  for L in [0, 3, 55, 56, 63, 64, 119] do
    IO.println s!"{L}: {runC3 (msgOf L) ==
      some (CatCrypt.Crypto.Primitives.HMACMulti.sha256Multi (msgOf L))}"

end CatCrypt.Crypto.SecureCompilation.Probes.Sha256VarlenProbe
