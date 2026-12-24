/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha2LinkedData
import CatCrypt.Crypto.SecureCompilation.HashTemplate.Blake2LinkedData
import CatCrypt.Crypto.SecureCompilation.HashTemplate.KeccakLinkedData
import CatCrypt.Crypto.SecureCompilation.HashTemplate.ChaChaLinkedData
import CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519LinkedData
import CatCrypt.Crypto.SecureCompilation.HashTemplate.TemplateKernel
import CatCrypt.Crypto.SecureCompilation.HashTemplate.NarrowKernel
import CatCrypt.Crypto.SecureCompilation.HashTemplate.LinkedKernelEmit
import CatCrypt.Crypto.SecureCompilation.HashTemplate.Blake2sLinked
import CatCrypt.Crypto.SecureCompilation.HashTemplate.Gf128Linked
import CatCrypt.Crypto.SecureCompilation.HashTemplate.PointAdd
import CatCrypt.Crypto.SecureCompilation.HashTemplate.SipHashRound
import CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha1Round
import CatCrypt.Crypto.SecureCompilation.HashTemplate.Blake3Round
import CatCrypt.Crypto.SecureCompilation.HashTemplate.AsconRound
import CatCrypt.Crypto.SecureCompilation.HashTemplate.Salsa20Round
import CatCrypt.Crypto.SecureCompilation.HashTemplate.Poly1305Linked
import CatCrypt.Crypto.SecureCompilation.Haxc.FieldInstances
import CatCrypt.Crypto.SecureCompilation.Haxc.FieldTemplateBytes
import CatCrypt.Crypto.SecureCompilation.Haxc.EcRoute
import CatCrypt.Crypto.SecureCompilation.Haxc.NttRoute
import CatCrypt.Crypto.SecureCompilation.VIR.TowerToLimbs
import CatCrypt.Crypto.SecureCompilation.AeneasFront.Demo.Compiled
import CatCrypt.Crypto.SecureCompilation.AeneasFront.Demo.CompiledOptAdd
import CatCrypt.Crypto.SecureCompilation.AeneasFront.Demo.CompiledAndBool

set_option autoImplicit false
set_option compiler.extract_closed false

/-!
# `linked-kernel-emit`: the bytes of the region-compiled template kernels as ELF objects

The root of an executable, imported by no module. Each row evaluates `frameCompile` (the region
back half at the frame of the code) on one straight-line kernel under the layout of its linked
function, and evaluates the check its linked module proves by `native_decide` (`frameCheck`;
`narrowFrameCheck` for `sha256_compress` and `chacha20_block`) with the store policy and
clobber set of the
`*LinkedData` module. The row writes the bytes it returns as an ELF64 relocatable object
(`ElfObject.buildElfObject`) with one global symbol (`LinkedKernelEmit.runRow`) only when the
check is `true`, and prints the check in its line. By
`frameCompile_spec` these are the bytes that `compileRegion` returns at `redLayout σ F`, the
layout of the kernel's linked function at the frame `F` of its code.

| row | program | layout | object | symbol |
|---|---|---|---|---|
| `sha512_compress` | `sha2CompressBodyP sha512P` | `Sha2Linked.sha512Abi` | `bench/hash_linked_compare/gen/sha512_compress.o` | `catcrypt_sha512_compress` |
| `sha256_compress` | `sha2CompressBodyP sha256P` | `Sha2Linked.sha256Abi` | `bench/hash_linked_compare/gen/sha256_compress.o` | `catcrypt_sha256_compress` |
| `blake2b_compress` | `blake2CompressBodyP blake2bP` | `Blake2Linked.blake2bKAbi` | `bench/hash_linked_compare/gen/blake2b_compress.o` | `catcrypt_blake2b_compress` |
| `keccak_f1600` | `KeccakLinked.keccakFLayoutBody` | `KeccakLinked.keccakFAbi` | `bench/hash_linked_compare/gen/keccak_f1600.o` | `catcrypt_keccak_f1600` |
| `chacha20_block` | `chachaBlockBody` | `ChaChaLinked.chachaKAbi` | `bench/hash_linked_compare/gen/chacha20_block.o` | `catcrypt_chacha20_block` |
| `x25519` | `X25519Linked.x25519KProg` | `X25519Linked.x25519KAbi` | `bench/hash_linked_compare/gen/x25519.o` | `catcrypt_x25519` |
| `blake2s_compress` | `blake2CompressBodyP blake2sP` | `Blake2sLinked.blake2sKAbi` | `bench/hash_linked_compare/gen/blake2s_compress.o` | `catcrypt_blake2s_compress` |
| `gf128_mul` | `gf128MulBody` | `Gf128Linked.gf128KAbi` | `bench/hash_linked_compare/gen/gf128_mul.o` | `catcrypt_gf128_mul` |
| `poly1305_block` | `polyBlockBody` | `Poly1305Linked.polyKAbi` | `bench/hash_linked_compare/gen/poly1305_block.o` | `catcrypt_poly1305_block` |
| `<prime>_<op>` | `kernOpt` of `fieldCom P (mulProg/addProg/subProg)` | `fieldAbi2 n` | `bench/field_bytes/gen/<prime>_<op>.o` | `catcrypt_<prime>_<op>` |
| `<field>_<op>` | `kernOpt` of the routed program of `Op2.prog` | `fieldAbi2 n` | `bench/field_family_compare/gen/<field>_<op>.o` | `catcrypt_<field>_<op>` |
| `p256_jacAdd_<c>` | `NFProg.ofCom` of the straight-line program of `jacAddRoute p256 c` | `EcRoute.addAbi 4` | `bench/p256_group_compare/gen/p256_jacAdd_<c>.o` | `catcrypt_p256_jacAdd_<c>` |
| `p256_jacDbl_<c>` | `NFProg.ofCom` of the straight-line program of `jacDblRoute p256 a c` | `EcRoute.dblAbi 4` | `bench/p256_group_compare/gen/p256_jacDbl_<c>.o` | `catcrypt_p256_jacDbl_<c>` |
| `p256_jacAddAcc` | `NFProg.ofCom (PointAdd.pointAddAcc p256)` | `PointAdd.pointAccAbi 4` | `bench/p256_group_compare/gen/p256_jacAddAcc.o` | `catcrypt_p256_jacAddAcc` |
| `bn254_fp2_mul` | `NFProg.ofCom (towerCom bn254 8 (fp2MulProg ..))` | `fieldAbi2 8` | `bench/bn254_compare/gen/bn254_fp2_mul.o` | `catcrypt_bn254_fp2_mul` |
| `bn254_fp2_sqr` | `NFProg.ofCom (towerCom bn254 8 (fp2SqrProg ..))` | `fieldAbi 1 8` | `bench/bn254_compare/gen/bn254_fp2_sqr.o` | `catcrypt_bn254_fp2_sqr` |
| `mlkem_ntt`, `mldsa_ntt` | `NFProg.ofCom` of the straight-line program of `nttRoute` | `NttRoute.lanesAbi 256` | `bench/ntt_compare/gen/<row>.o` | `catcrypt_<row>` |
| `mlkem_intt`, `mldsa_intt` | `NFProg.ofCom` of the straight-line program of `inttRoute` | `NttRoute.lanesAbi 256` | `bench/ntt_compare/gen/<row>.o` | `catcrypt_<row>` |
| `aeneas_incr_array` | `AeneasFront.Demo.incrArraySrc` | `AeneasFront.Demo.incrAbi` | `bench/aeneas_front/gen/incr_array.o` | `catcrypt_aeneas_incr_array` |
| `aeneas_opt_add` | `AeneasFront.Demo.optAddSrc` | `AeneasFront.Demo.optAddAbi` | `bench/aeneas_front/gen/opt_add_1_or_panic.o` | `catcrypt_aeneas_opt_add` |
| `aeneas_and_bool` | `AeneasFront.Demo.andBoolSrc` | `AeneasFront.Demo.andBoolAbi` | `bench/aeneas_front/gen/and_bool.o` | `catcrypt_aeneas_and_bool` |

The rows `aeneas_incr_array`, `aeneas_opt_add` and `aeneas_and_bool` are not kernels: they
evaluate the compiler of the Aeneas front, `NFEntry.compileR` at `aeneasEntry`, on the output of
`reifyAeneas%` for `arrays.incr_array`, `joins.opt_add_1_or_panic` and `bitwise.and_bool` of the
Aeneas tests; their bytes are those of `incrArray_compileR_correct` and `incrArray_compileR_ct`
(`AeneasFront/Demo/Compiled.lean`), of `optAdd_compileR_correct` and `optAdd_compileR_ct`
(`AeneasFront/Demo/CompiledOptAdd.lean`) and of `andBool_compileR_correct` and
`andBool_compileR_ct` (`AeneasFront/Demo/CompiledAndBool.lean`). They have no frame of their own
code and no read-only flag; the line prints `-` in both columns.

The field rows are the product, sum and difference (`mul`, `add`, `sub`) at `p256`, `secp256k1`,
`p384`, `bn254` and `bls12381`; they evaluate `compileRegion` at `fieldAbi2 n` on the program
after the `jasminDialect` steps of `extChain` (`kernOpt`) and carry no frame check
or read-only flag (the line prints `-`). The row `blake2s_compress` evaluates `narrowFrameCheck`
(`Blake2sLinked.blake2sKCICheck`) and `gf128_mul` evaluates `frameCheck`
(`Gf128Linked.gf128KCICheck`); the linked functions are `Blake2sLinked.blake2sKernelAbi` and
`Gf128Linked.gf128KernelAbi`.

The rows `sha256_compress` and `chacha20_block` compile templates over 32-bit words at the
u64-slot layout: the back half widens their words to 64-bit slots with zero high bits
(`compileRegion`).

The row `x25519` evaluates `X25519Linked.x25519KCICheck`: `frameCheck`, the bound `2 ^ 32` on the
frame size of the code, and the level check `NFProg.levelCheck` of the program at the all-secret
labels. Its linked function
`X25519Linked.x25519Kernel` takes that check as a hypothesis, which this row discharges.

The linked functions are `Sha2Linked.sha512Kernel`, `Sha256Linked.sha256Kernel`,
`Blake2Linked.blake2bKernel`, `KeccakLinked.keccakFKernel`, `ChaChaLinked.chachaKernel` and
`X25519Linked.x25519Kernel`.
The same bytes at the System V calling convention, with clobber sets that hold no
callee-saved register (the code saves and restores each one its body writes), are the linked
functions `Sha2Linked.sha512KernelAbi`, `Blake2Linked.blake2bKernelAbi`,
`KeccakLinked.keccakFKernelAbi` (module `LinkedAbi`), `Sha256Linked.sha256KernelAbi` and
`ChaChaLinked.chachaKernelAbi`, so a C caller calls the objects directly.

The command line and the printed line of a row are those of `LinkedKernelEmit.runCli`.

## Main definitions

* `rows`: the SHA-512, BLAKE2b and Keccak-f kernels, the SHA-256 compression and the ChaCha20
  block at the u64-slot layout and the three compiler rows of the Aeneas front, each with its
  program, layout, output path and symbol.
* `familyRows`: the product, square, sum and difference at the ten fields of `familyFields`,
  through the field template of each form.
* `roundHashRows`: SHA-1, BLAKE3, Ascon, SipHash, Salsa20, HSalsa20 and ChaCha12 as round-hash
  records.
* `sqrRows`: the squares at the five primes of `fieldRows`.
* `fieldRows`, `tailRows`: the fifteen field rows and the BLAKE2s and GF(2^128) rows.
* `ecRows`, `towerRows`: the six rows of the P-256 Jacobian addition and doubling (one per
  coordinate) and the two rows of the BN254 `Fp2` product and square.
* `nttRows`: the forward and inverse transforms of ML-KEM and ML-DSA.
* `frameProgs`: the programs of the frame rows.
* `main`: the command line `LinkedKernelEmit.runCli` over these rows.
-/

namespace CatCrypt.Crypto.SecureCompilation.HashTemplate.LinkedKernelEmit

open CatCrypt.Crypto.SecureCompilation.VIR
open CatCrypt.Crypto.SecureCompilation.VIR.JasminDialect
open CatCrypt.Crypto.SecureCompilation.Haxc
open CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha2Linked
  (sha512Abi sha256Abi sha512Pol sha512Clob)
open CatCrypt.Crypto.SecureCompilation.HashTemplate.Sha256Linked (sha256KPol sha256KClob)
open CatCrypt.Crypto.SecureCompilation.HashTemplate.Blake2Linked
  (blake2bKAbi blake2bKPol blake2bKClob)
open CatCrypt.Crypto.SecureCompilation.HashTemplate.KeccakLinked
  (keccakFAbi keccakFLayoutBody keccakFPol keccakFClob)
open CatCrypt.Crypto.SecureCompilation.HashTemplate.ChaChaLinked
  (chachaKAbi chachaKPol chachaKClob)
open CatCrypt.Crypto.SecureCompilation.CurveTemplate.X25519Linked
  (x25519KProg x25519KAbi x25519KPol x25519KClob)
open CatCrypt.Crypto.SecureCompilation.HashTemplate.Blake2sLinked (blake2sKAbi blake2sKCICheck)
open CatCrypt.Crypto.SecureCompilation.HashTemplate.Gf128Linked (gf128KAbi gf128KCICheck)
open CatCrypt.Crypto.SecureCompilation.VIR.FieldDialect
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldLimbs.Mont (LimbParams)
open CatCrypt.Crypto.SecureCompilation.Algebraic.FieldToJasminLimbs (fieldCom arrTy)
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldRoute
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldCorrect (solinasTemplateOf montTemplateOf)
open CatCrypt.Crypto.SecureCompilation.Haxc.FieldTemplateBytes (Op2)
open CatCrypt.Crypto.SecureCompilation.Haxc.EcRoute (addAbi dblAbi jacAddRoute jacDblRoute)
open CatCrypt.Crypto.SecureCompilation.Algebraic.EcJacobianLimbs (p256Curve)
open CatCrypt.Crypto.SecureCompilation.VIR.TowerDialect (towerDialect TowerTy)
open CatCrypt.Crypto.SecureCompilation.VIR.TowerToLimbs (towerCom)
open CatCrypt.Crypto.SecureCompilation.Dialects.NFLeak (allSecret)
open CatCrypt.Crypto.SecureCompilation.Dialects.JasminComLLeak (JLeakParams jLeakModel)


/-- The bytes of `compileRegion` at the layout `fieldAbi2 n` and the export names of the symbol
    `fname`, on the program after the steps `kernSteps` (`kernOpt`), which denotes what `p`
    denotes (`kernOpt_denote`). -/
def fieldBytes {n : Nat} (fname : String) {Γ : Ctxt jasminDialect}
    (p : NFProg jasminDialect Γ [arrTy n]) (m : Nat := 2) : Out :=
  (compileRegion (fieldAbi m n) (nfAbiNames fname (fieldAbi m n)) (kernOpt p)).map
    fun (_, bs) => ("-", bs, "-")

/-- The program of the product, `fieldCom P (mulProg P.p)`. -/
def mulP {n : Nat} (P : LimbParams n) : NFProg jasminDialect (ctx2 n P.p) [arrTy n] :=
  NFProg.ofCom (fieldCom P (mulProg P.p))

/-- The program of the sum, `fieldCom P (addProg P.p)`. -/
def addP {n : Nat} (P : LimbParams n) : NFProg jasminDialect (ctx2 n P.p) [arrTy n] :=
  NFProg.ofCom (fieldCom P (addProg P.p))

/-- The program of the difference `x - y` over `[x, y]`. -/
def subP {n : Nat} (P : LimbParams n) : NFProg jasminDialect (ctx2 n P.p) [arrTy n] :=
  NFProg.ofCom (fieldCom (Γ := [.fp P.p, .fp P.p]) P
    (.var ⟨.fSub P.p, rfl, .cons .here (.cons (.there .here) .nil)⟩ (.ret .here)))

/-- The row of a field operation: symbol `catcrypt_<stem>`, object
    `bench/field_bytes/gen/<stem>.o`, bytes of `compileRegion` at `fieldAbi2 n`. -/
def fieldRow {n : Nat} (stem : String) {Γ : Ctxt jasminDialect}
    (p : NFProg jasminDialect Γ [arrTy n]) : Row :=
  { name := stem, sym := "catcrypt_" ++ stem
    path := "bench/field_bytes/gen/" ++ stem ++ ".o"
    call := fun _ => fieldBytes stem p }

/-- The rows of the field instances: the product, sum and difference at five primes. -/
def fieldRows : List Row :=
  [
    fieldRow "p256_mul" (mulP Mont4Instances.p256),
    fieldRow "p256_add" (addP Mont4Instances.p256),
    fieldRow "p256_sub" (subP Mont4Instances.p256),
    fieldRow "secp256k1_mul" (mulP Mont4Instances.secp256k1),
    fieldRow "secp256k1_add" (addP Mont4Instances.secp256k1),
    fieldRow "secp256k1_sub" (subP Mont4Instances.secp256k1),
    fieldRow "p384_mul" (mulP MontInstances.p384),
    fieldRow "p384_add" (addP MontInstances.p384),
    fieldRow "p384_sub" (subP MontInstances.p384),
    fieldRow "bn254_mul" (mulP Mont4Instances.bn254),
    fieldRow "bn254_add" (addP Mont4Instances.bn254),
    fieldRow "bn254_sub" (subP Mont4Instances.bn254),
    fieldRow "bls12381_mul" (mulP MontInstances.bls12381),
    fieldRow "bls12381_add" (addP MontInstances.bls12381),
    fieldRow "bls12381_sub" (subP MontInstances.bls12381) ]

/-- The bytes of `compileRegion` at the layout `σ` on the straight-line program of the route
    program `rp`; `none` when `rp` has a loop node or `compileRegion` refuses. -/
def routeBytes (σ : AbiLayout) (fname : String) {Γ : Ctxt jasminDialect} {t : JasminTy}
    (rp : RouteProg Γ t) : Out :=
  match rp.com.toCom? with
  | some c => (compileRegion σ (nfAbiNames fname σ) (NFProg.ofCom c)).map
      fun (_, bs) => ("-", bs, "-")
  | none => none

/-- The names of the Jacobian coordinates, in the order of `Fin 3`. -/
def coordName (i : Fin 3) : String :=
  if i = 0 then "x" else if i = 1 then "y" else "z"

/-- The row of coordinate `i` of the P-256 Jacobian addition, `jacAddRoute` under `addAbi 4`. -/
def jacAddRow (i : Fin 3) : Row :=
  let stem := "p256_jacAdd_" ++ coordName i
  { name := stem, sym := "catcrypt_" ++ stem
    path := "bench/p256_group_compare/gen/" ++ stem ++ ".o"
    call := fun _ => routeBytes (addAbi 4) stem (jacAddRoute Mont4Instances.p256 i) }

/-- The row of coordinate `i` of the P-256 Jacobian doubling, `jacDblRoute` under `dblAbi 4`. -/
def jacDblRow (i : Fin 3) : Row :=
  let stem := "p256_jacDbl_" ++ coordName i
  { name := stem, sym := "catcrypt_" ++ stem
    path := "bench/p256_group_compare/gen/" ++ stem ++ ".o"
    call := fun _ => routeBytes (dblAbi 4) stem (jacDblRoute Mont4Instances.p256 p256Curve.a i) }

/-- The rows of the P-256 Jacobian addition and doubling, one per coordinate. -/
def ecRows : List Row :=
  [0, 1, 2].map jacAddRow ++ [0, 1, 2].map jacDblRow

/-- The `Fp2` product `x * y` at the modulus `p` with `u² = β`, over the context `[x, y]`. -/
def fp2MulProg (p : Nat) (β ξ : Int) : Com towerDialect [.fp2 p β, .fp2 p β] (.fp2 p β) :=
  .var ⟨.mul .two p β ξ, rfl, .cons .here (.cons (.there .here) .nil)⟩ (.ret .here)

/-- The `Fp2` square `x * x` at the modulus `p` with `u² = β`, over the context `[x]`. -/
def fp2SqrProg (p : Nat) (β ξ : Int) : Com towerDialect [.fp2 p β] (.fp2 p β) :=
  .var ⟨.square .two p β ξ, rfl, .cons .here .nil⟩ (.ret .here)

/-- The rows of the BN254 `Fp2` product and square, the lowering `towerCom` at eight words
    per element under `fieldAbi2 8` and `fieldAbi 1 8`. -/
def towerRows : List Row :=
  [ { name := "bn254_fp2_mul", sym := "catcrypt_bn254_fp2_mul"
      path := "bench/bn254_compare/gen/bn254_fp2_mul.o"
      call := fun _ => (compileRegion (fieldAbi2 8) (nfAbiNames "bn254_fp2_mul" (fieldAbi2 8))
        (NFProg.ofCom (towerCom Mont4Instances.bn254 8
          (fp2MulProg Mont4Instances.bn254.p (-1) 9)))).map fun (_, bs) => ("-", bs, "-") },
    { name := "bn254_fp2_sqr", sym := "catcrypt_bn254_fp2_sqr"
      path := "bench/bn254_compare/gen/bn254_fp2_sqr.o"
      call := fun _ => (compileRegion (fieldAbi 1 8) (nfAbiNames "bn254_fp2_sqr" (fieldAbi 1 8))
        (NFProg.ofCom (towerCom Mont4Instances.bn254 8
          (fp2SqrProg Mont4Instances.bn254.p (-1) 9)))).map fun (_, bs) => ("-", bs, "-") } ]

/-- The row of a transform on `N` words: the route program `rp` under `NttRoute.lanesAbi N`, the
    call of `mlkem_ntt_correct_bytes_wide` and `mldsa_ntt_correct_bytes_wide`. -/
def nttRow (stem : String) {N : Nat}
    (rp : Unit → RouteProg (NttRoute.lanesCtx N) (arrTy N)) : Row :=
  { name := stem, sym := "catcrypt_" ++ stem
    path := "bench/ntt_compare/gen/" ++ stem ++ ".o"
    call := fun _ => routeBytes (NttRoute.lanesAbi N) stem (rp ()) }

open VIR.NegacyclicNttTemplate in
/-- The forward and inverse transforms of ML-KEM and ML-DSA on 64-bit lanes: the NTT template at
    the two parameter records. The scaling constants of the inverses are `128⁻¹` modulo `3329`
    and `256⁻¹` modulo `8380417`. -/
def nttRows : List Row :=
  [ nttRow "mlkem_ntt" fun _ => NttRoute.nttRoute mlkemNtt mlkemLazy 16,
    nttRow "mlkem_intt" fun _ => NttRoute.inttRoute mlkemNtt mlkemLazy 16 3303,
    nttRow "mldsa_ntt" fun _ => NttRoute.nttRoute mldsaNtt mldsaLazy 32,
    nttRow "mldsa_intt" fun _ => NttRoute.inttRoute mldsaNtt mldsaLazy 32 8347681 ]

/-- The rows of the BLAKE2s compression, the GF(2^128) multiplication, the Poly1305 block step and
    the P-256 point addition over two arrays, with the checks of their linked modules. -/
def tailRows : List Row :=
  [ { name := "blake2s_compress", sym := "catcrypt_blake2s_compress"
      path := "bench/hash_linked_compare/gen/blake2s_compress.o"
      call := fun _ => rowFrameCompile blake2sKAbi "blake2s_compress"
        (NFProg.ofCom (blake2CompressBodyP blake2sP))
      check := some fun _ => blake2sKCICheck },
    { name := "gf128_mul", sym := "catcrypt_gf128_mul"
      path := "bench/hash_linked_compare/gen/gf128_mul.o"
      call := fun _ => rowFrameCompile gf128KAbi "gf128_mul" (NFProg.ofCom gf128MulBody)
      check := some fun _ => gf128KCICheck },
    { name := "poly1305_block", sym := "catcrypt_poly1305_block"
      path := "bench/hash_linked_compare/gen/poly1305_block.o"
      call := fun _ => rowFrameCompile Poly1305Linked.polyKAbi "poly1305_block"
        (NFProg.ofCom polyBlockBody)
      check := some fun _ => Poly1305Linked.polyKCICheck },
    { name := "p256_jacAddAcc", sym := "catcrypt_p256_jacAddAcc"
      path := "bench/p256_group_compare/gen/p256_jacAddAcc.o"
      call := fun _ => rowFrameCompile (PointAdd.pointAccAbi 4) "p256_jacAddAcc"
        (NFProg.ofCom (PointAdd.pointAddAcc Mont4Instances.p256))
      check := some fun _ => PointAdd.p256AccCheck } ]

/-- The form of a field object: `plain` holds `x` itself, `mont` holds `x * 2^(64 n)`. -/
inductive Form
  /-- The canonical limbs of `x`. -/
  | plain
  /-- The limbs of the Montgomery form of `x`. -/
  | mont

/-- The template of a form at the modulus `p` over canonical 64-bit limbs: the arm of the
    moduli `2^k - c` for `plain`, the Montgomery arm for `mont`. -/
def Form.template (p : Nat) : Form → Option (Σ n, FieldTemplate n)
  | .plain => solinasTemplateOf p
  | .mont => montTemplateOf p

/-- The name of an operation in a row. -/
def opName : Op2 → String
  | .mul => "mul"
  | .sqr => "sqr"
  | .add => "add"
  | .sub => "sub"

/-- The row of the operation `o` at the modulus `p` in the form `f`: the program that the
    template routes, after `kernOpt`, under `fieldAbi2 n` (`op2_correct_bytes` with
    `kernOpt_denote`), and for the square the program of one operand under `fieldAbi 1 n`
    (`sqr1_correct_bytes`). -/
def templateRow (dir field : String) (p : Nat) (f : Form) (o : Op2) : Row :=
  let stem := field ++ "_" ++ opName o
  { name := stem, sym := "catcrypt_" ++ stem
    path := "bench/" ++ dir ++ "/gen/" ++ stem ++ ".o"
    call := fun _ => do
      let ⟨_, T⟩ ← f.template p
      match o with
      | .sqr =>
          let rp ← T.route (FieldTemplateBytes.sqr1Prog T.p)
          let cj ← rp.com.toCom?
          fieldBytes stem (NFProg.ofCom cj) 1
      | _ =>
          let rp ← T.route (o.prog T.p)
          let cj ← rp.com.toCom?
          fieldBytes stem (NFProg.ofCom cj) }

/-- The fields of `bench/field_family_compare`: name, modulus and form. -/
def familyFields : List (String × Nat × Form) :=
  [ ("curve25519", 2 ^ 255 - 19, .plain),
    ("secp256k1_plain", 2 ^ 256 - 2 ^ 32 - 977, .plain),
    ("poly1305", 2 ^ 130 - 5, .plain),
    ("p521", 2 ^ 521 - 1, .plain),
    ("p448", 2 ^ 448 - 2 ^ 224 - 1, .mont),
    ("p224", 2 ^ 224 - 2 ^ 96 + 1, .mont),
    ("sm2", 2 ^ 256 - 2 ^ 224 - 2 ^ 96 + 2 ^ 64 - 1, .mont),
    ("p256_scalar",
      2 ^ 256 - 2 ^ 224 + 2 ^ 192 - 0x4319055258e8617b0c46353d039cdaaf, .mont),
    ("p384_scalar",
      2 ^ 384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d, .mont),
    ("secp256k1_scalar",
      2 ^ 256 - 0x14551231950b75fc4402da1732fc9bebf, .mont) ]

/-- The rows of the four operations at every field of `familyFields`. -/
def familyRows : List Row :=
  familyFields.flatMap fun (nm, p, f) => [Op2.mul, .sqr, .add, .sub].map (templateRow "field_family_compare" nm p f)

/-- The squares at the five primes of `fieldRows`, with one operand. -/
def sqrRows : List Row :=
  [ ("p256", 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1),
    ("secp256k1", 2 ^ 256 - 2 ^ 32 - 977),
    ("p384", 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1),
    ("bn254", 21888242871839275222246405745257275088696311157297823662689037894645226208583),
    ("bls12381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab) ].map
    fun (nm, p) => templateRow "field_bytes" nm p .mont .sqr

/-- The row of a round-hash record: the code of its body under `hashLayout`, written when the
    record is accepted (`RoundHash.accepts`, the hypothesis of `RoundHash.kernelAbi_correct`). -/
def roundHashRow (stem : String) (R : RoundHash) : Row :=
  { name := stem, sym := "catcrypt_" ++ stem
    path := "bench/hash_linked_compare/gen/" ++ stem ++ ".o"
    call := fun _ => rowFrameCompile (hashLayout R.nMem R.nReg R.nOut) stem (NFProg.ofCom R.body)
    check := some fun _ => R.accepts stem }

/-- The rows of the round-hash records without a module of their own kernel. -/
def roundHashRows : List Row :=
  [ roundHashRow "sha1_compress" sha1RoundHash,
    roundHashRow "blake3_compress" blake3RoundHash,
    roundHashRow "ascon_p12" (asconRoundHash 12),
    roundHashRow "ascon_p8" (asconRoundHash 8),
    roundHashRow "siphash_c2" (sipRoundHash 2),
    roundHashRow "siphash_c4" (sipRoundHash 4),
    roundHashRow "salsa20_core" (salsaRoundHash 10),
    roundHashRow "salsa20_12_core" (salsaRoundHash 6),
    roundHashRow "salsa20_8_core" (salsaRoundHash 4),
    roundHashRow "hsalsa20" (hsalsaRoundHash 10),
    roundHashRow "chacha12_block" (chachaNRoundHash 6) ]

/-- The rows of the executable. Each frame row carries the check its `*Linked` module proves
    by `native_decide`: `frameCheck`, and for `sha256_compress` and `chacha20_block`
    `narrowFrameCheck`. -/
def rows : List Row :=
  [ { name := "sha512_compress", sym := "catcrypt_sha512_compress"
      path := "bench/hash_linked_compare/gen/sha512_compress.o"
      call := fun _ => rowFrameCompile sha512Abi "sha512_compress"
        (NFProg.ofCom (sha2CompressBodyP sha512P))
      check := some fun _ => frameCheck sha512Abi (nfAbiNames "sha512_compress" sha512Abi)
        (NFProg.ofCom (sha2CompressBodyP sha512P)) sha512Pol sha512Clob },
    { name := "sha256_compress", sym := "catcrypt_sha256_compress"
      path := "bench/hash_linked_compare/gen/sha256_compress.o"
      call := fun _ => rowFrameCompile sha256Abi "sha256_compress"
        (NFProg.ofCom (sha2CompressBodyP sha256P))
      check := some fun _ => narrowFrameCheck sha256Abi (nfAbiNames "sha256_compress" sha256Abi)
        (NFProg.ofCom (sha2CompressBodyP sha256P)) sha256KPol sha256KClob },
    { name := "blake2b_compress", sym := "catcrypt_blake2b_compress"
      path := "bench/hash_linked_compare/gen/blake2b_compress.o"
      call := fun _ => rowFrameCompile blake2bKAbi "blake2b_compress"
        (NFProg.ofCom (blake2CompressBodyP blake2bP))
      check := some fun _ => frameCheck blake2bKAbi (nfAbiNames "blake2b_compress" blake2bKAbi)
        (NFProg.ofCom (blake2CompressBodyP blake2bP)) blake2bKPol blake2bKClob },
    { name := "keccak_f1600", sym := "catcrypt_keccak_f1600"
      path := "bench/hash_linked_compare/gen/keccak_f1600.o"
      call := fun _ => rowFrameCompile keccakFAbi "keccak_f" (NFProg.ofCom keccakFLayoutBody)
      check := some fun _ => frameCheck keccakFAbi (nfAbiNames "keccak_f" keccakFAbi)
        (NFProg.ofCom keccakFLayoutBody) keccakFPol keccakFClob },
    { name := "chacha20_block", sym := "catcrypt_chacha20_block"
      path := "bench/hash_linked_compare/gen/chacha20_block.o"
      call := fun _ => rowFrameCompile chachaKAbi "chacha20_block"
        (NFProg.ofCom chachaBlockBody)
      check := some fun _ => narrowFrameCheck chachaKAbi (nfAbiNames "chacha20_block" chachaKAbi)
        (NFProg.ofCom chachaBlockBody) chachaKPol chachaKClob },
    { name := "x25519", sym := "catcrypt_x25519"
      path := "bench/hash_linked_compare/gen/x25519.o"
      call := fun _ => rowFrameCompile x25519KAbi "x25519" x25519KProg
      check := some fun _ => frameCheck x25519KAbi (nfAbiNames "x25519" x25519KAbi) x25519KProg
          x25519KPol x25519KClob
        && (Dialects.NFLeak.NFProg.levelCheck (jLeakModel JLeakParams.owned) x25519KProg
          (allSecret CurveTemplate.X25519Bytes.inCtx)).isSome
        && decide (codeFrame x25519KAbi (nfAbiNames "x25519" x25519KAbi) x25519KProg < 2 ^ 32) },
    { name := "aeneas_incr_array", sym := "catcrypt_aeneas_incr_array"
      path := "bench/aeneas_front/gen/incr_array.o"
      call := fun _ => aeneasBytes AeneasFront.Demo.incrArraySrc AeneasFront.Demo.incrAbi
        "incr_array" },
    { name := "aeneas_opt_add", sym := "catcrypt_aeneas_opt_add"
      path := "bench/aeneas_front/gen/opt_add_1_or_panic.o"
      call := fun _ => aeneasBytes AeneasFront.Demo.optAddSrc AeneasFront.Demo.optAddAbi
        "opt_add_1_or_panic" },
    { name := "aeneas_and_bool", sym := "catcrypt_aeneas_and_bool"
      path := "bench/aeneas_front/gen/and_bool.o"
      call := fun _ => aeneasBytes AeneasFront.Demo.andBoolSrc AeneasFront.Demo.andBoolAbi
        "and_bool" } ]
    ++ fieldRows ++ familyRows ++ sqrRows ++ roundHashRows ++ tailRows ++ ecRows ++ towerRows
    ++ nttRows

/-- The programs of the frame rows. -/
def frameProgs : List (String × (Unit → Option FrameProg)) :=
  [ ("sha512_compress", fun _ => some ⟨_, _, NFProg.ofCom (sha2CompressBodyP sha512P)⟩),
    ("sha256_compress", fun _ => some ⟨_, _, NFProg.ofCom (sha2CompressBodyP sha256P)⟩),
    ("blake2b_compress", fun _ => some ⟨_, _, NFProg.ofCom (blake2CompressBodyP blake2bP)⟩),
    ("keccak_f1600", fun _ => some ⟨_, _, NFProg.ofCom keccakFLayoutBody⟩),
    ("chacha20_block", fun _ => some ⟨_, _, NFProg.ofCom chachaBlockBody⟩),
    ("x25519", fun _ => some ⟨_, _, x25519KProg⟩) ]

end CatCrypt.Crypto.SecureCompilation.HashTemplate.LinkedKernelEmit

open CatCrypt.Crypto.SecureCompilation.HashTemplate.LinkedKernelEmit in
/-- The command line of `linked-kernel-emit` (`LinkedKernelEmit.runCli`). -/
def main (args : List String) : IO UInt32 :=
  runCli "linked-kernel-emit" rows frameProgs args