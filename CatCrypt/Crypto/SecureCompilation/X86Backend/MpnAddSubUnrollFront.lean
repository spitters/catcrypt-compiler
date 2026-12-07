/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public meta import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddNAdxRolledFrontEmit
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddNAdxRolledFrontEmit
public meta import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopBytesEmit
public import CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopBytesEmit

@[expose] public section

set_option autoImplicit false

/-!
# Unrolled `mpn_add_n` / `mpn_sub_n` through the carry-selecting front

`MpnAddNAdxRolledFrontEmit` routes the `mpn_add_n` loop through the carry-selecting body front
(`FrontRoutePlan.compileLoop .carrySelect`) at one and four limbs per trip. Its four-limb body
chains the carry windows from the loop-carried carry word `cy` itself, which
`CarryChainSelect.selectGo` does not recognise as a carry bit (`cy` is a word, bound by no
start window): every limb is selected as two start windows, and the rendered trip keeps two
`adcx` per limb, each with its carry materialised and re-injected.

This module generates the trip for any unroll factor `u` (`addUBody u`, `subUBody u`) in the
shape the selector chains:

* the index words `ix0 = u · idx`, `ixj = ix0 + j` and the `2u` limb loads first (they write no
  flag the chain reads);
* a **seed window** that turns the carry word into a carry bit: `z := cy + (2^64 - 1)` with
  `ltu k0 z cy`, an `addStart` window whose carry-out is `cy ≠ 0`, i.e. `cy` for `cy ≤ 1`;
* `u` chained `addMid` windows `k_j → k_{j+1}` over the limb pairs, the last one writing `cy`,
  which the selector materialises as a word for the back-edge;
* the `u` stores.

The subtraction is the addition of the complement (`x - y - bw = x + ~y + (1 - bw)`): the
complements `~b_j` are computed before the chain (an `xor` writes the flags, so it may not sit
inside it), the seed is the not-borrow `1 - cy`, and the borrow-out is `1 - k_u`.

After the scalar-accumulator export and `AdxChainFuse.fuseAdxChain` the chain is one live-flag
`ADCX` per limb, whose carry-in is the sentinel `LprogAsmPrinter.cfCarrySentinel`. The AT&T
printer omits the `bt` of such a carry-in; the byte encoder (`LprogBytes.encodeLopn`) has no
arm for the sentinel and encodes it as a register carry-in, `bt $0, %rax` (the register number
of an unknown name), so the bytes of a fused chain re-inject `%rax` at every limb. This module
does not use those bytes: `adcOfFused` rewrites each fused `ADCX d [a, s, sentinel]` to the
two-address `MOV d a; ADC d s`, whose carry-in is the live `CF` in the encoder as in the
machine (`adc` reads `CF` and writes it with the same value as `adcx`, `adc_adcx_word` and
`adc_adcx_cf`); the value carry-in of the seed keeps its `bt $0` and `adcx`.

The count argument of a trip of `u` limbs is the block count: `rcx = n / u` for `u · (n / u)`
limbs (the `blk4` ABI of `MpnAddNAdxRolledFrontEmit`); at `u = 1` it is the limb count.

## Main results

* `addUBody`, `subUBody`: the trip of `u` limbs, for every `u`.
* `addUProg`, `subUProg`: the front-compiled runtime-trip loops (`compileLoop .carrySelect`).
* `adcOfFused`: the rewrite of the fused live-flag `ADCX` to `MOV`/`ADC`.
* `addULprog`, `subULprog`: the exported, fused and rewritten programs, symbol
  `mpn_add_n_u<u>_loop_owned` / `mpn_sub_n_u<u>_loop_owned`.
* `adc_adcx_word`, `adc_adcx_cf`: `adc` and `adcx` agree on the word and on `CF`.
* `addUObj`, `subUObj`: the object bytes; the encoder accepts `u = 1, 2, 4` (`#guard`).
-/

namespace CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.Jasmin.LowCT (LowCT SExpr)
open CatCrypt.Crypto.SecureCompilation.VIR.CryptoToJasminCom (mapTy)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddCarryFrontPrototype (seqAll N)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnLoopFrontEmit
  (ΓouterCarry mpnSeedImm gmpAbiArgs)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddFrontEmit (ltuCmds v)
open CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddNAdxRolledFrontEmit (limbWin adxRollProgOf)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogAsmPrinter (cfCarrySentinel)
open CatCrypt.Crypto.SecureCompilation.X86Backend.Jasmin

/-! ## 1. The trip of `u` limbs -/

/-- `2^64 - 1`. -/
def onesW : Nat := 18446744073709551615

/-- The slot of the index of limb `j` of the trip. -/
def ixN (j : Nat) : String := s!"ix{j}"

/-- The index words `ix0 = u · idx`, `ixj = ix0 + j`, and the loads `a_j := a[ixj]`,
    `b_j := b[ixj]` of the `u` limbs of the trip. -/
def idxLoads (u : Nat) : List LowCT :=
  [ LowCT.RScalarSetExpr "ix0" (.SMul (.SVar "idx") (.SLit u)) ]
  ++ ((List.range u).drop 1).map (fun j => LowCT.RScalarSetExpr (ixN j) (.SAdd (v "ix0") (.SLit j)))
  ++ (List.range u).flatMap (fun j =>
      [ LowCT.RArrLoad ⟨s!"a{j}", .TU64⟩ ⟨"a", .TBytes (8 * N)⟩ (ixN j)
      , .RArrLoad ⟨s!"b{j}", .TU64⟩ ⟨"b", .TBytes (8 * N)⟩ (ixN j) ])

/-- The stores `out[ixj] := s_j`. -/
def storesU (u : Nat) : List LowCT :=
  (List.range u).map (fun j => LowCT.RArrStore ⟨"out", .TBytes (8 * N)⟩ (ixN j) ⟨s!"s{j}", .TU64⟩)

/-- The carry name entering limb `j`; the carry out of the last limb of an add trip is the
    loop-carried word `cy`. -/
def kN (j : Nat) : String := s!"k{j}"

/-- **The add trip of `u` limbs.** Loads, the seed window `z := cy + (2^64-1); ltu k0 z cy`
    (carry bit `cy ≠ 0`), `u` chained carry windows `k_j → k_{j+1}` (the last into `cy`), the
    stores. -/
def addUBody (u : Nat) : LowCT := seqAll <| idxLoads u
  ++ [ LowCT.RScalarSetExpr "z" (.SAdd (v "cy") (.SLit onesW)) ]
  ++ ltuCmds (kN 0) (v "z") (v "cy")
  ++ (List.range u).flatMap (fun j =>
      limbWin s!"{j}" s!"a{j}" s!"b{j}" (kN j) (if j + 1 = u then "cy" else kN (j + 1)))
  ++ storesU u

/-- **The sub trip of `u` limbs**, as the addition of the complement: the complements
    `n_j := b_j ^ (2^64-1)`, the not-borrow seed `cn := 1 - cy` with
    `z := cn + (2^64-1); ltu k0 z cn`, `u` chained carry windows over `(a_j, n_j)`, the
    borrow-out `cy := 1 - k_u`, the stores. -/
def subUBody (u : Nat) : LowCT := seqAll <| idxLoads u
  ++ (List.range u).map (fun j => LowCT.RScalarSetExpr s!"n{j}" (.SXor (v s!"b{j}") (.SLit onesW)))
  ++ [ LowCT.RScalarSetExpr "cn" (.SSub (.SLit 1) (v "cy")),
       LowCT.RScalarSetExpr "z" (.SAdd (v "cn") (.SLit onesW)) ]
  ++ ltuCmds (kN 0) (v "z") (v "cn")
  ++ (List.range u).flatMap (fun j => limbWin s!"{j}" s!"a{j}" s!"n{j}" (kN j) (kN (j + 1)))
  ++ [ LowCT.RScalarSetExpr "cy" (.SSub (.SLit 1) (v (kN u))) ]
  ++ storesU u

/-! ## 2. The front-compiled loops -/

/-- The add loop of `u` limbs per trip, through `compileLoop .carrySelect` over the context,
    count, seed and invariants of the deployed add kernel. -/
def addUProg (u : Nat) : Option (ComL ΓouterCarry (mapTy (.sword 64))) :=
  adxRollProgOf (addUBody u)

/-- The sub loop of `u` limbs per trip. -/
def subUProg (u : Nat) : Option (ComL ΓouterCarry (mapTy (.sword 64))) :=
  adxRollProgOf (subUBody u)

/-! ## 3. The fused chain as `ADC` -/

/-- One instruction: a fused `ADCX d [a, s, sentinel]` (carry-in the live `CF`) becomes
    `MOV d a` (when `a ≠ d`) and the two-address `ADC d [d, s]`; every other instruction is
    kept. -/
def adcOfFusedI (i : Linstr) : List Linstr :=
  match i.li_i with
  | .Lopn [.reg d] "ADCX:64" [.reg a, s, .reg c] =>
      if c == cfCarrySentinel then
        (if a == d then [] else [⟨i.li_ii, .Lopn [.reg d] "MOV:64" [.reg a]⟩])
          ++ [⟨i.li_ii, .Lopn [.reg d] "ADC:64" [.reg d, s]⟩]
      else [i]
  | _ => [i]

/-- `adcOfFusedI` over every body of a program. -/
def adcOfFused (p : Lprog) : Lprog :=
  { p with lp_funcs := p.lp_funcs.map (fun (n, f) => (n, { f with lfd_body := f.lfd_body.flatMap adcOfFusedI })) }

/-- `adc` computes the word of `adcx` from the same operands and carry-in. -/
theorem adc_adcx_word (x y : BitVec 64) (c : Bool) :
    (x86_ADC x y c).word = (x86_ADCX x y c).2 := by
  simp [x86_ADC, x86_ADCX, waddcarry, rflags_of_aluop, add_carry]

/-- `adc` writes to `CF` the carry-out `adcx` writes. -/
theorem adc_adcx_cf (x y : BitVec 64) (c : Bool) :
    (x86_ADC x y c).cf = (x86_ADCX x y c).1 := by
  simp only [x86_ADC, x86_ADCX, waddcarry, rflags_of_aluop, add_carry, wunsigned,
    BitVec.toNat_ofNat, Option.some.injEq]
  have hx := x.isLt
  have hy := y.isLt
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_decide] <;> omega

/-! ## 4. The exported programs and their bytes -/

/-- The kernel symbol of an unrolled add trip. -/
def addUName (u : Nat) : String := s!"mpn_add_n_u{u}_loop_owned"

/-- The kernel symbol of an unrolled sub trip. -/
def subUName (u : Nat) : String := s!"mpn_sub_n_u{u}_loop_owned"

/-- Export under the GMP 4-register signature with the `MOV acc, #0` carry seed
    (`ComL.toLprogPhysAbiScalarAcc`, as the deployed add kernel), fuse the chain
    (`AdxChainFuse.fuseAdxChain`), rewrite the fused carry-ins (`adcOfFused`). -/
def exportU (name : String) (prog : Option (ComL ΓouterCarry (mapTy (.sword 64)))) :
    Option Lprog :=
  prog.map (fun c => adcOfFused (AdxChainFuse.fuseAdxChain
    (ComL.toLprogPhysAbiScalarAcc c name (fun _ => none) mpnSeedImm gmpAbiArgs [64, 64, 64, 64])))

/-- The add program of `u` limbs per trip. -/
def addULprog (u : Nat) : Option Lprog := exportU (addUName u) (addUProg u)

/-- The sub program of `u` limbs per trip. -/
def subULprog (u : Nat) : Option Lprog := exportU (subUName u) (subUProg u)

/-- The object bytes of the add program (`MpnLoopBytesEmit.objBytes`). -/
def addUObj (u : Nat) : Option (List (BitVec 8)) := MpnLoopBytesEmit.objBytes (addULprog u)

/-- The object bytes of the sub program. -/
def subUObj (u : Nat) : Option (List (BitVec 8)) := MpnLoopBytesEmit.objBytes (subULprog u)

/- The front compiles the trips and the byte encoder accepts the exported programs at one,
two and four limbs per trip. -/
#guard (addUObj 1).isSome
#guard (addUObj 2).isSome
#guard (addUObj 4).isSome
#guard (subUObj 1).isSome
#guard (subUObj 2).isSome
#guard (subUObj 4).isSome

end CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddSubUnrollFront
