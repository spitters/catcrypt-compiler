/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront
public meta import CatCrypt.Crypto.SecureCompilation.X86Backend.FuseMulHi
public import CatCrypt.Crypto.SecureCompilation.X86Backend.FuseMulHi

@[expose] public section

set_option autoImplicit false

/-!
# Unrolled `mpn_addmul_1` / `mpn_submul_1` through the carry-selecting front

`mpn_addmul_1(rp, up, n, v)` sets `rp[0..n) += up[0..n) · v` and returns the carry limb;
`mpn_submul_1` subtracts and returns the borrow limb. This module generates the trip of `u`
limbs (`addmulUBody u`, `submulUBody u`; the unroll factor `u` is a parameter of the front)
for the carry-selecting body front (`FrontRoutePlan.compileLoop .carrySelect`), with the
loop-carried carry limb `cy` as the scalar accumulator (exported by
`ComL.toLprogPhysAbiScalarAcc`, carry-out in `%rax`, GMP's 4-register signature
`(rp, up, n, v)`; the count argument is the block count `n / u`).

## The trip

* the index words and the `2u` loads `u_j := up[ixj]`, `r_j := rp[ixj]`;
* the `u` products `lo_j := u_j · v`, `hi_j := mulhi(u_j, v)` (`SMul`, `SMulHiU`;
  `FuseMulHi.fuseMulHiLprog` renders the high word with `mulx`);
* **chain A**, the product row: `t_0 := lo_0 + cy` (a start window), `t_j := lo_j + hi_{j-1} +
  kA_j` (`u - 1` chained windows), and the top word `hT := hi_{u-1} + kA_u`, which does not wrap
  (`hi ≤ 2^64 - 2`);
* **chain B**, the accumulation: `s_0 := r_0 + t_0`, `s_j := r_j + t_j + kB_j`, and the carry
  limb `cy := hT + kB_u` (for `submul_1`, the complement-add of the `t_j` with the not-borrow
  seed `1` and the borrow limb `cy := hT + (1 - kB_u)`);
* the `u` stores `rp[ixj] := s_j`.

Each chain is one carry chain of the selector (`addStart`/`addMid` windows), so after
`AdxChainFuse.fuseAdxChain` and `MpnAddSubUnrollFront.adcOfFused` each is one `adcx` seed and
an `adc` chain; the two chains run one after the other, so neither needs `adox`.

## Main results

* `addmulUBody`, `submulUBody`: the trip of `u` limbs, for every `u`.
* `addmulUProg`, `submulUProg`: the front-compiled runtime-trip loops.
* `addmulULprog`, `submulULprog`: the exported programs (`mulx` fusion, chain fusion, `ADC`
  rewrite), symbols `mpn_addmul_1_u<u>_loop_owned` / `mpn_submul_1_u<u>_loop_owned`.
* `addmulUObj`, `submulUObj`: the object bytes; the encoder accepts `u = 1, 2, 4` (`#guard`).
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront

open CatCrypt.Crypto.SecureCompilation
open CatCrypt.Crypto.SecureCompilation.CryptoSSA
open CatCrypt.Crypto.SecureCompilation.LowCTToCryptoSSA
open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.Jasmin.LowCT (LowCT SExpr)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddCarryFrontPrototype (seqAll N AN)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit (mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddFrontEmit (ltuCmds v)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront (onesW ixN adcOfFused)

/-! ## 1. The contexts -/

/-- The `reg 64` dialect type. -/
abbrev r64 : JasminTy := .reg 64

/-- The outer argument context, newest first: the carry seed (argument slot `4`, the
    `MOV acc, #0` of `mpnSeedImm`), `v` (`RCX`), `n` (`RDX`), `up` (`RSI`), `rp` (`RDI`). -/
def Γam : Ctxt jasminDialect := [r64, r64, r64, AN, AN]

/-- The loop-body context: the carry `cy`, the index, `up`, `v`, `rp`. -/
def Gam : Ctx := [.sword 64, .sword 64, .memref N, .sword 64, .memref N]

/-- The body `VarMap`, bound deepest first. -/
def vmAm : VarMap Gam :=
  (((((VarMap.empty.bind (t := .memref N) "rp").bind (t := .sword 64) "v").bind
     (t := .memref N) "up").bind (t := .sword 64) "idx").bind (t := .sword 64) "cy")

/-! ## 2. The trip of `u` limbs -/

/-- A carry window `t := a + b + cin` with carry-out `cout` (the `addMid` shape), its
    scratch slots named after `t`. -/
def win (t a b cin cout : String) : List LowCT :=
  [ LowCT.RScalarSetExpr s!"{t}_p" (.SAdd (v a) (v b)) ]
  ++ ltuCmds s!"{t}_ca" (v s!"{t}_p") (v a)
  ++ [ LowCT.RScalarSetExpr t (.SAdd (v s!"{t}_p") (v cin)) ]
  ++ ltuCmds s!"{t}_cb" (v t) (v s!"{t}_p")
  ++ [ LowCT.RScalarSetExpr cout (.SAdd (v s!"{t}_ca") (v s!"{t}_cb")) ]

/-- The index words, the loads of `up` and `rp`, the products, and chain A (the product row
    `t_j` and its top word `hT`). -/
def rowA (u : Nat) : List LowCT :=
  [ LowCT.RScalarSetExpr "ix0" (.SMul (.SVar "idx") (.SLit u)) ]
  ++ ((List.range u).drop 1).map (fun j => LowCT.RScalarSetExpr (ixN j) (.SAdd (v "ix0") (.SLit j)))
  ++ (List.range u).flatMap (fun j =>
      [ LowCT.RArrLoad ⟨s!"u{j}", .TU64⟩ ⟨"up", .TBytes (8 * N)⟩ (ixN j)
      , .RArrLoad ⟨s!"r{j}", .TU64⟩ ⟨"rp", .TBytes (8 * N)⟩ (ixN j) ])
  ++ (List.range u).flatMap (fun j =>
      [ LowCT.RScalarSetExpr s!"lo{j}" (.SMul (v s!"u{j}") (v "v"))
      , LowCT.RScalarSetExpr s!"hi{j}" (.SMulHiU (v s!"u{j}") (v "v")) ])
  ++ [ LowCT.RScalarSetExpr "t0" (.SAdd (v "lo0") (v "cy")) ] ++ ltuCmds "a1" (v "t0") (v "lo0")
  ++ ((List.range u).drop 1).flatMap (fun j =>
      win s!"t{j}" s!"lo{j}" s!"hi{j-1}" s!"a{j}" s!"a{j+1}")
  ++ [ LowCT.RScalarSetExpr "hT" (.SAdd (v s!"hi{u-1}") (v s!"a{u}")) ]

/-- The stores `rp[ixj] := s_j`. -/
def storesAm (u : Nat) : List LowCT :=
  (List.range u).map (fun j => LowCT.RArrStore ⟨"rp", .TBytes (8 * N)⟩ (ixN j) ⟨s!"s{j}", .TU64⟩)

/-- **The `addmul_1` trip of `u` limbs**: chain A, then chain B
    `s_0 := r_0 + t_0`, `s_j := r_j + t_j + kB_j`, the carry limb `cy := hT + kB_u`, the
    stores. -/
def addmulUBody (u : Nat) : LowCT := seqAll <| rowA u
  ++ [ LowCT.RScalarSetExpr "s0" (.SAdd (v "r0") (v "t0")) ] ++ ltuCmds "b1" (v "s0") (v "r0")
  ++ ((List.range u).drop 1).flatMap (fun j => win s!"s{j}" s!"r{j}" s!"t{j}" s!"b{j}" s!"b{j+1}")
  ++ [ LowCT.RScalarSetExpr "cy" (.SAdd (v "hT") (v s!"b{u}")) ]
  ++ storesAm u

/-- **The `submul_1` trip of `u` limbs**: chain A, the complements `n_j := t_j ^ (2^64-1)`, the
    not-borrow seed (`zz := 1 + (2^64-1); ltu b0 zz 1`, carry bit `1`), chain B over
    `(r_j, n_j)`, the borrow limb `cy := hT + (1 - kB_u)`, the stores. -/
def submulUBody (u : Nat) : LowCT := seqAll <| rowA u
  ++ (List.range u).map (fun j => LowCT.RScalarSetExpr s!"n{j}" (.SXor (v s!"t{j}") (.SLit onesW)))
  ++ [ LowCT.RScalarSetExpr "zz" (.SAdd (.SLit 1) (.SLit onesW)) ] ++ ltuCmds "b0" (v "zz") (.SLit 1)
  ++ (List.range u).flatMap (fun j => win s!"s{j}" s!"r{j}" s!"n{j}" s!"b{j}" s!"b{j+1}")
  ++ [ LowCT.RScalarSetExpr "bw" (.SSub (.SLit 1) (v s!"b{u}")),
       LowCT.RScalarSetExpr "cy" (.SAdd (v "hT") (v "bw")) ]
  ++ storesAm u

/-! ## 3. The loops and their exports -/

/-- Front-compile a trip over `Γam` through `compileLoop .carrySelect`: count `n`, seed the
    carry argument, invariants `[up, v, rp]`. -/
def amProgOf (body : LowCT) : Option (ComL Γam (mapTy (.sword 64))) :=
  Dialects.FrontRoutePlan.compileLoop (Γouter := Γam) (accCTy := .sword 64)
    (invCTys := [.memref N, .sword 64, .memref N]) .carrySelect (.runtime (.there (.there .here)))
    vmAm "cy" body (.here)
    (.cons (.there (.there (.there .here)))
      (.cons (.there .here) (.cons (.there (.there (.there (.there .here)))) .nil)))

/-- The `addmul_1` loop of `u` limbs per trip. -/
def addmulUProg (u : Nat) : Option (ComL Γam (mapTy (.sword 64))) := amProgOf (addmulUBody u)

/-- The `submul_1` loop of `u` limbs per trip. -/
def submulUProg (u : Nat) : Option (ComL Γam (mapTy (.sword 64))) := amProgOf (submulUBody u)

/-- Export with the zero carry seed under the GMP signature, fuse the high products to `mulx`
    (`saveRdx`: the multiply sits inside a back-edge), fuse the chains, rewrite the fused
    carry-ins to `ADC`. -/
def exportAm (name : String) (prog : Option (ComL Γam (mapTy (.sword 64)))) : Option Lprog :=
  prog.map (fun c => adcOfFused (AdxChainFuse.fuseAdxChain (FuseMulHi.fuseMulHiLprog
    (ComL.toLprogPhysAbiScalarAcc c name (fun _ => none) mpnSeedImm gmpAbiArgs [64, 64, 64, 64])
    (saveRdx := true))))

/-- The symbol of the `addmul_1` kernel of `u` limbs per trip. -/
def addmulUName (u : Nat) : String := s!"mpn_addmul_1_u{u}_loop_owned"

/-- The symbol of the `submul_1` kernel of `u` limbs per trip. -/
def submulUName (u : Nat) : String := s!"mpn_submul_1_u{u}_loop_owned"

/-- The `addmul_1` program of `u` limbs per trip. -/
def addmulULprog (u : Nat) : Option Lprog := exportAm (addmulUName u) (addmulUProg u)

/-- The `submul_1` program of `u` limbs per trip. -/
def submulULprog (u : Nat) : Option Lprog := exportAm (submulUName u) (submulUProg u)

/-- The object bytes of the `addmul_1` program. -/
def addmulUObj (u : Nat) : Option (List (BitVec 8)) := MpnLoopBytesEmit.objBytes (addmulULprog u)

/-- The object bytes of the `submul_1` program. -/
def submulUObj (u : Nat) : Option (List (BitVec 8)) := MpnLoopBytesEmit.objBytes (submulULprog u)

/- The front compiles the trips and the byte encoder accepts the programs at one, two and four
limbs per trip. -/
#guard (addmulUObj 1).isSome
#guard (addmulUObj 2).isSome
#guard (addmulUObj 4).isSome
#guard (submulUObj 1).isSome
#guard (submulUObj 2).isSome
#guard (submulUObj 4).isSome

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulUnrollFront
