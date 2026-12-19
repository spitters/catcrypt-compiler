/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCrypt.Crypto.SecureCompilation.Haxc.NttInstances

/-!
# The ML-DSA forward NTT and the ML-KEM inverse NTT at the bytes

Statements of the bytes theorems of the NTT template at the ML-DSA parameters
(`mldsaNtt`: `q = 8380417`, 256 coefficients, eight layers, `ψ = 1753`), with the
right-hand side the FIPS 204 transform `ntt` (Algorithm 41), and of the inverse transform
at the ML-KEM parameters, with the right-hand side the inverse of the FIPS 203 transform
`nttKem`. The compiler is the region back half `compileRegion` under the layout
`lanesAbi 256`; its result is a hypothesis, for every export names.

## Main definitions

* `mlkemInttSignedRoute`: the route program of the signed 16-bit inverse transform
  `inttProgSW mlkemNtt mlkemSignedInv 512` of the ML-KEM reference.

## Main results

* `nttSpec_mldsaNtt_ntt`: `nttSpec` at the ML-DSA record is the FIPS 204 transform.
* `mldsa_ntt_correct_bytes_wide`, `mldsa_ntt_correct_bytes`,
  `mldsa_ntt_correct_bytes_signed`: the bytes of the 64-bit route, of the selected route
  (unsigned 32-bit arm) and of the signed 32-bit arm compute `ntt` modulo `q`.
* `mlkem_intt_correct_bytes_wide`: the bytes of the 64-bit inverse route at scaling
  `3303` invert `nttKem`.
* `mlkem_intt_correct_bytes`: the bytes of the signed 16-bit inverse route invert
  `nttKem` up to the Montgomery factor `2 ^ 16`.
-/

@[expose] public section

set_option autoImplicit false

namespace CatCrypt.Crypto.SecureCompilation.Haxc.NttInstancesMldsaIntt

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.VIR.JasminLprogExport
open CatCrypt.Crypto.SecureCompilation.VIR.MultiBlockLowering
open CatCrypt.Crypto.SecureCompilation.VIR.NegacyclicNttTemplate
open CatCrypt.Crypto.SecureCompilation.VIR.BasemulWord
open CatCrypt.Crypto.SecureCompilation.Haxc.NttRoute
open CatCrypt.Crypto.SecureCompilation.Haxc.NttRouteSel
open CatCrypt.Crypto.SecureCompilation.Haxc.LatticeRoute
open CatCrypt.Crypto.SecureCompilation.Haxc.NttBytes (ntt_correct_bytes intt_correct_bytes)
open CatCrypt.Crypto.SecureCompilation.Haxc.NttFipsWord (mlkemSignedInv_nttKem)
open CatCrypt.Crypto.SecureCompilation.Haxc.EcBytes (routeRegion_correct)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbs (arrTy)
open CatCrypt.Crypto.SecureCompilation.X86Backend.ExportCertEntry (wordsFn)
open CatCrypt.Crypto.SecureCompilation.X86Backend.LprogBytesDecode (decodeLprog)
open CatCrypt.Crypto.SecureCompilation.X86Backend.RInstrSemantics (Halts)
open CatCrypt.Crypto.SecureCompilation.Ascent.RInstrAddrMem (aMachine)
open CatCrypt.Crypto.SecureCompilation.Ascent.AddrMem (AState)
open CatCrypt.Crypto.MLKEM.Spec.Ntt (nttKem)
open CatCrypt.Crypto.MLKEM.Spec.Coeffs (coeffsOfPairs)
open CatCrypt.Crypto.MLDSA.Spec.Ntt (ntt)

/-! ## 1. The ML-DSA forward transform -/

/-- `nttSpec` at the ML-DSA record, on words representing `x`, is the FIPS 204 transform
    of `x`. -/
theorem nttSpec_mldsaNtt_ntt (x : Fin 256 → ZMod 8380417) (f : ℕ → ZMod 8380417)
    (hf : ∀ j (hj : j < 256), f j = x ⟨j, hj⟩) (i : Fin 256) :
    nttSpec ((mldsaNtt.psi : ℕ) : ZMod mldsaNtt.q) mldsaNtt.layers mldsaNtt.logN f i
      = ntt x i := by
  have h1 := CatCrypt.Crypto.MLDSA.NttTemplate.nttSpec_eq_ntt x i
  change nttSpec ((1753 : ℕ) : ZMod 8380417) 8 8 f i = _
  rw [Nat.cast_ofNat, nttSpec_congr _ 8 8 le_rfl _ (CatCrypt.Crypto.MLDSA.NttTemplate.lanes x)
    (fun j hj => by
      rw [CatCrypt.Crypto.MLDSA.NttTemplate.lanes, dite_eq_left (show j < 256 from hj)]
      exact hf j hj)]
  exact h1

/-- **The ML-DSA forward NTT at the bytes, 64-bit route.** For the straight-line program
    `c` of `nttRoute mldsaNtt mldsaLazy 32` and a result `(P', bytes)` of `compileRegion`
    on `NFProg.ofCom c` under the layout `lanesAbi 256`: from every machine state `sa`
    satisfying the layout's regions whose input words at `%rsi` are below `q` and
    represent `x`, the bytes decode to a program that halts in a state from which the
    layout reads back 256 words, each below `bnd mldsaNtt mldsaLazy 8` and, cast to
    `ZMod 8380417`, equal to the FIPS 204 transform `ntt x`. -/
theorem mldsa_ntt_correct_bytes_wide (a : AbiNames)
    {c : Com jasminDialect (lanesCtx 256) (arrTy 256)}
    (hc : (nttRoute mldsaNtt mldsaLazy 32).com.toCom? = some c) {P' : Lprog}
    {bytes : List (BitVec 8)}
    (h : compileRegion (lanesAbi 256) a (NFProg.ofCom c) = some (P', bytes))
    (sa : AState) (hreg : (lanesAbi 256).Regions sa) (x : Fin 256 → ZMod 8380417)
    (ha : ∀ j, (stackGet (wordsFn sa (sa.regs "%rsi") 256) j).toNat < 8380417)
    (hx : ∀ j (hj : j < 256),
      (((stackGet (wordsFn sa (sa.regs "%rsi") 256) j).toNat : ℕ) : ZMod 8380417)
        = x ⟨j, hj⟩) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ ∃ arr : Fin 256 → BitVec 64, (lanesAbi 256).ResultOf sa sa' (arrVal arr)
        ∧ ∀ i : Fin 256, (stackGet arr i).toNat < bnd mldsaNtt mldsaLazy 8
          ∧ (((stackGet arr i).toNat : ℕ) : ZMod 8380417) = ntt x i := by
  obtain ⟨prog, sa', hd, hh, arr, hr, hw⟩ := ntt_correct_bytes mldsaNtt mldsaLazy 32
    (by decide) mldsaNtt_ok mldsaLazy_ok mldsaWord_ok a hc h sa hreg ha
  refine ⟨prog, sa', hd, hh, arr, hr, fun i => ?_⟩
  obtain ⟨hb, he⟩ := hw i.val i.isLt
  exact ⟨hb, he.trans (nttSpec_mldsaNtt_ntt x _ hx i)⟩

/-- **The ML-DSA forward NTT at the bytes.** For the straight-line program `c` of the
    selected route `nttRouteSel mldsaNtt pure mldsaLazy 32`, which at ML-DSA is the
    unsigned lazy transform on 32-bit lanes, and a result `(P', bytes)` of `compileRegion`
    on `NFProg.ofCom c` under the layout `lanesAbi 256`: from every machine state `sa`
    satisfying the layout's regions whose input words at `%rsi` are below `q` and
    represent `x`, the bytes decode to a program that halts in a state from which the
    layout reads back 256 words whose low 32 bits are below `bnd mldsaNtt mldsaLazy 8` and
    congruent modulo `q` to the FIPS 204 transform `ntt x`. -/
theorem mldsa_ntt_correct_bytes (pure : jasminDialect.Op → Bool) (a : AbiNames)
    {c : Com jasminDialect (lanesCtx 256) (arrTy 256)}
    (hc : (nttRouteSel mldsaNtt pure mldsaLazy 32).com.toCom? = some c) {P' : Lprog}
    {bytes : List (BitVec 8)}
    (h : compileRegion (lanesAbi 256) a (NFProg.ofCom c) = some (P', bytes))
    (sa : AState) (hreg : (lanesAbi 256).Regions sa) (x : Fin 256 → ZMod 8380417)
    (ha : ∀ j, (stackGet (wordsFn sa (sa.regs "%rsi") 256) j).toNat < 8380417)
    (hx : ∀ j (hj : j < 256),
      (((stackGet (wordsFn sa (sa.regs "%rsi") 256) j).toNat : ℕ) : ZMod 8380417)
        = x ⟨j, hj⟩) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ ∃ arr : Fin 256 → BitVec 64, (lanesAbi 256).ResultOf sa sa' (arrVal arr)
        ∧ ∀ i : Fin 256,
          (((stackGet arr i).setWidth 32).toNat : ℤ) < bnd mldsaNtt mldsaLazy 8
          ∧ ((((stackGet arr i).setWidth 32).toNat : ℤ) : ZMod 8380417) = ntt x i := by
  obtain ⟨prog, sa', hd, hh, hr⟩ :=
    routeRegion_correct hc h sa (abiValL _ sa) (abiValOf_lanesAbi _ sa) hreg rfl
  refine ⟨prog, sa', hd, hh, _, hr, fun i => ?_⟩
  have hw := nttRouteSel_denote mldsaNtt pure mldsaLazy 32 (by decide) mldsaNtt_ok
    mldsaLazy_ok mldsaWord_ok (wordsFn sa (sa.regs "%rsi") 256)
    (wordsFn sa (sa.regs "%rdi") 256) ha i.val i.isLt
  rw [nttArmOf_mldsa] at hw
  obtain ⟨hb, he⟩ := hw
  have hs := nttSpec_mldsaNtt_ntt x _ hx i
  exact ⟨(abs_of_nonneg (Int.natCast_nonneg _) ▸ hb), he.trans hs⟩

/-- **The ML-DSA forward NTT at the bytes, signed 32-bit arm.** For the straight-line
    program `c` of the route program of the signed arm `mldsaSigned` (the schedule of the
    ML-DSA reference) and a result `(P', bytes)` of `compileRegion` on `NFProg.ofCom c`
    under the layout `lanesAbi 256`: from every machine state `sa` satisfying the layout's
    regions whose input words at `%rsi` are below `q` and represent `x`, the bytes decode
    to a program that halts in a state from which the layout reads back 256 words whose low
    32 bits, read as a signed integer, are below `9 q` in absolute value and congruent
    modulo `q` to the FIPS 204 transform `ntt x`. -/
theorem mldsa_ntt_correct_bytes_signed (pure : jasminDialect.Op → Bool) (a : AbiNames)
    {c : Com jasminDialect (lanesCtx 256) (arrTy 256)}
    (hc : (nttRouteOf mldsaNtt pure (.word (.signedMont mldsaSigned))).com.toCom? = some c)
    {P' : Lprog} {bytes : List (BitVec 8)}
    (h : compileRegion (lanesAbi 256) a (NFProg.ofCom c) = some (P', bytes))
    (sa : AState) (hreg : (lanesAbi 256).Regions sa) (x : Fin 256 → ZMod 8380417)
    (ha : ∀ j, (stackGet (wordsFn sa (sa.regs "%rsi") 256) j).toNat < 8380417)
    (hx : ∀ j (hj : j < 256),
      (((stackGet (wordsFn sa (sa.regs "%rsi") 256) j).toNat : ℕ) : ZMod 8380417)
        = x ⟨j, hj⟩) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ ∃ arr : Fin 256 → BitVec 64, (lanesAbi 256).ResultOf sa sa' (arrVal arr)
        ∧ ∀ i : Fin 256, |((stackGet arr i).setWidth 32).toInt| < 9 * 8380417
          ∧ ((((stackGet arr i).setWidth 32).toInt : ℤ) : ZMod 8380417) = ntt x i := by
  obtain ⟨prog, sa', hd, hh, hr⟩ :=
    routeRegion_correct hc h sa (abiValL _ sa) (abiValOf_lanesAbi _ sa) hreg rfl
  refine ⟨prog, sa', hd, hh, _, hr, fun i => ?_⟩
  have hw := nttRouteOf_denote mldsaNtt pure (by decide) mldsaNtt_ok
    (.word (.signedMont mldsaSigned)) ⟨mldsaSignedWord_ok, by decide⟩
    (wordsFn sa (sa.regs "%rsi") 256) (wordsFn sa (sa.regs "%rdi") 256) ha i.val i.isLt
  obtain ⟨hb, he⟩ := hw
  have hs := nttSpec_mldsaNtt_ntt x _ hx i
  exact ⟨hb, he.trans hs⟩

/-! ## 2. The ML-KEM inverse transform -/

/-- **The ML-KEM inverse NTT at the bytes, 64-bit route.** For the straight-line program
    `c` of `inttRoute mlkemNtt mlkemLazy 16 3303` (scaling `128⁻¹ = 3303`) and a result
    `(P', bytes)` of `compileRegion` on `NFProg.ofCom c` under the layout `lanesAbi 256`:
    from every machine state `sa` satisfying the layout's regions whose input words at
    `%rsi` are at most `2 ^ 16` and represent the FIPS 203 transform `nttKem x` in the
    pair layout, the bytes decode to a program that halts in a state from which the layout
    reads back 256 words, each below `2 q` and, cast to `ZMod 3329`, equal to `x`. -/
theorem mlkem_intt_correct_bytes_wide (a : AbiNames)
    {c : Com jasminDialect (lanesCtx 256) (arrTy 256)}
    (hc : (inttRoute mlkemNtt mlkemLazy 16 3303).com.toCom? = some c) {P' : Lprog}
    {bytes : List (BitVec 8)}
    (h : compileRegion (lanesAbi 256) a (NFProg.ofCom c) = some (P', bytes))
    (sa : AState) (hreg : (lanesAbi 256).Regions sa) (x : Fin 256 → ZMod 3329)
    (ha : ∀ j, (stackGet (wordsFn sa (sa.regs "%rsi") 256) j).toNat ≤ 2 ^ 16)
    (hx : ∀ j (hj : j < 256),
      (((stackGet (wordsFn sa (sa.regs "%rsi") 256) j).toNat : ℕ) : ZMod 3329)
        = coeffsOfPairs (nttKem x) ⟨j, hj⟩) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ ∃ arr : Fin 256 → BitVec 64, (lanesAbi 256).ResultOf sa sa' (arrVal arr)
        ∧ ∀ i : Fin 256, (stackGet arr i).toNat < 2 * 3329
          ∧ (((stackGet arr i).toNat : ℕ) : ZMod 3329) = x i := by
  obtain ⟨prog, sa', hd, hh, arr, hr, hw⟩ := intt_correct_bytes mlkemNtt mlkemLazy 16
    (by decide) mlkemNtt_ok mlkemLazy_ok mlkemWord_ok mlkemInvWord_ok 3303 a hc h sa hreg ha
  refine ⟨prog, sa', hd, hh, arr, hr, fun i => ?_⟩
  obtain ⟨hb, he⟩ := hw i.val i.isLt
  have h3 := congrFun (CatCrypt.Crypto.MLKEM.NttTemplate.inttSpec_mlkem_nttKem x) i
  refine ⟨hb, he.trans (Eq.trans ?_ h3)⟩
  simp only [inttSpec]
  change ((3303 : ℕ) : ZMod 3329) * invRun ((17 : ℕ) : ZMod 3329) 7 8 7 _ i = _
  rw [Nat.cast_ofNat, Nat.cast_ofNat]
  exact congrArg _ (invRun_congr _ 7 8 7 (by norm_num) _
    (CatCrypt.Crypto.MLKEM.NttTemplate.lanes (coeffsOfPairs (nttKem x)))
    (fun j hj => by
      rw [CatCrypt.Crypto.MLKEM.NttTemplate.lanes, dite_eq_left (show j < 256 from hj)]
      exact hx j hj) i i.isLt)

/-- **The route program of the signed 16-bit inverse transform at ML-KEM**: the run of the
    lane chain on `inttProgSW mlkemNtt mlkemSignedInv 512`, the inverse transform of the
    ML-KEM reference, between the casts of `widenProg`. -/
def mlkemInttSignedRoute (pure : jasminDialect.Op → Bool) :
    RouteProg (lanesCtx 256) (arrTy 256) :=
  latticeRoute 256 pure (widenProg 16 256 (inttProgSW mlkemNtt mlkemSignedInv 512))

/-- **The ML-KEM inverse NTT at the bytes.** For the straight-line program `c` of
    `mlkemInttSignedRoute pure` and a result `(P', bytes)` of `compileRegion` on
    `NFProg.ofCom c` under the layout `lanesAbi 256`: from every machine state `sa`
    satisfying the layout's regions whose input words at `%rsi` have low 16 bits below `q`
    in absolute value, representing the FIPS 203 transform `nttKem x` in the pair layout,
    the bytes decode to a program that halts in a state from which the layout reads back
    256 words whose low 16 bits, read as a signed integer, are below `q` in absolute value
    and equal to `2 ^ 16 · x i` modulo `q`. -/
theorem mlkem_intt_correct_bytes (pure : jasminDialect.Op → Bool) (a : AbiNames)
    {c : Com jasminDialect (lanesCtx 256) (arrTy 256)}
    (hc : (mlkemInttSignedRoute pure).com.toCom? = some c) {P' : Lprog}
    {bytes : List (BitVec 8)}
    (h : compileRegion (lanesAbi 256) a (NFProg.ofCom c) = some (P', bytes))
    (sa : AState) (hreg : (lanesAbi 256).Regions sa) (x : Fin 256 → ZMod 3329)
    (ha : ∀ j, |((stackGet (wordsFn sa (sa.regs "%rsi") 256) j).setWidth 16).toInt| < 3329)
    (hx : ∀ j (hj : j < 256),
      ((((stackGet (wordsFn sa (sa.regs "%rsi") 256) j).setWidth 16).toInt : ℤ) : ZMod 3329)
        = coeffsOfPairs (nttKem x) ⟨j, hj⟩) :
    ∃ prog sa', decodeLprog bytes = some prog ∧ Halts aMachine prog 0 sa sa'
      ∧ ∃ arr : Fin 256 → BitVec 64, (lanesAbi 256).ResultOf sa sa' (arrVal arr)
        ∧ ∀ i : Fin 256, |((stackGet arr i).setWidth 16).toInt| < 3329
          ∧ ((((stackGet arr i).setWidth 16).toInt : ℤ) : ZMod 3329)
            = (2 ^ 16 : ZMod 3329) * x i := by
  obtain ⟨prog, sa', hd, hh, hr⟩ :=
    routeRegion_correct hc h sa (abiValL _ sa) (abiValOf_lanesAbi _ sa) hreg rfl
  refine ⟨prog, sa', hd, hh, _, hr, fun i => ?_⟩
  have e : (stackGet ((mlkemInttSignedRoute pure).denote
        (.cons (wordsFn sa (sa.regs "%rsi") 256)
          (.cons (wordsFn sa (sa.regs "%rdi") 256) .nil))) i).setWidth 16
      = hvGetG (Rw 16) (0 : BitVec 16) ((inttProgSW mlkemNtt mlkemSignedInv 512).denote
          (lanesVal (Rw 16)
            (fun j => (stackGet (wordsFn sa (sa.regs "%rsi") 256) j).setWidth 16)
            256 0)) i := by
    rw [mlkemInttSignedRoute, stackGet_latticeRoute 256 pure (by norm_num) _ _ _ i i.isLt,
      hvGetG_widenProg 16 256 (inttProgSW mlkemNtt mlkemSignedInv 512) _ i i.isLt,
      BitVec.setWidth_setWidth_of_le _ (by norm_num), BitVec.setWidth_eq]
    rfl
  have hin : (fun j => BitVec.ofInt 16
        (((stackGet (wordsFn sa (sa.regs "%rsi") 256) j).setWidth 16).toInt))
      = fun j => (stackGet (wordsFn sa (sa.regs "%rsi") 256) j).setWidth 16 :=
    funext fun j => BitVec.ofInt_toInt
  have hw := mlkemSignedInv_nttKem x
    (fun j => ((stackGet (wordsFn sa (sa.regs "%rsi") 256) j).setWidth 16).toInt) ha hx i
  rw [hin] at hw
  rw [← e] at hw
  exact hw

end CatCrypt.Crypto.SecureCompilation.Haxc.NttInstancesMldsaIntt
