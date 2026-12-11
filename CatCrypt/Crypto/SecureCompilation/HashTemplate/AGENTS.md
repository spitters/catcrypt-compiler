# `HashTemplate/` — hash compressions as straight-line templates

A template generates a hash compression as a straight-line `jasminDialect` program from a
parameter record, and proves once, for every parameter value, that the program denotes the
reference compression (`*_value`) and that its events do not depend on the inputs
(`*_events`). Proofs go by an invariant per round, so their cost does not grow with the
round count.

| Module | Content |
|---|---|
| `StraightLine` | the generic compiler: `WExp` (variables, constants, `JasminBinOp`, rotate right, shift right), `genLets`/`genLetsR`, `genLoad`/`genLoads`, `genStores`/`genStoresIdx`, with value and fixed-event lemmas |
| `Sha2` | the SHA-2 family (`Sha2FamilyParams`; SHA-224/256/384/512/512-224/512-256) |
| `Blake2` | BLAKE2b and BLAKE2s (`Blake2Params`) |
| `Keccak` | Keccak-f[1600] |
| `ChaCha` | the ChaCha20 block function of RFC 8439 on 32-bit words (`chachaBlockBody`) |
| `Gf128` | the GF(2^128) multiplication at the GCM modulus as a branch-free program on 64-bit words (`gf128MulBody`): Karatsuba over bit-serial carry-less products and two folds by `0x87`; `gf128MulBody_value`, `gf128MulBody_events` |
| `AesBitslice` | the AES-128 round and final round on `w` blocks at once, one word per state bit, with the Boyar–Peralta S-box circuit (`aesRoundBody`, `aesFinalRoundBody`; `aesRoundBody_value`, `aesRoundBody_events`) |
| `NarrowKernel` | narrow-width template kernels: region-compiled linked kernels over 8-, 16- and 32-bit words held zero extended in 64-bit slots (`NarrowProgKernelData`) |
| `Sha256Linked`, `ChaChaLinked`, `Blake2sLinked` | the narrow-width linked kernels `sha256Kernel`, `chachaKernel` and `blake2sKernel` with their System V forms (`*KernelAbi`); the meaning of each is the reference function on arguments below `2 ^ 32` |
| `Sha256MultiRef` | multi-block SHA-256 of `Primitives.SHA256` as the iteration of the template's compression (`sha256Multi_eq_ref`) |
| `TemplateKernel` | region kernels and template kernels (`ProgKernelData`, `TemplateKernelData`): the linked function of the bytes of `compileRegion`, its contract (`meets`) and its linked-kernel structure (`linked`), and the check at the frame of the code (`frameCheck`) |
| `TemplateKernelAbi` | the same kernels at the System V convention (`abiKernel`, `meets_abi`, `linked_abi`): the clobber set `abiClob` without the callee-saved registers, which the code saves and restores (`regionBack_restores`) |
| `Sha2Linked`, `Blake2Linked`, `KeccakLinked`, `LinkedAbi` | the SHA-512, BLAKE2b and Keccak-f kernels (`sha512Kernel`, `blake2bKernel`, `keccakFKernel`) and their System V forms (`*KernelAbi`), whose objects the `gen` target of `bench/hash_linked_compare/Makefile` builds |
| `Sha2LinkedData`, `Blake2LinkedData`, `KeccakLinkedData`, `ChaChaLinkedData` | the layouts, store policies and clobber sets of the linked kernels, in modules that define no constant whose value runs the back half |
| `LinkedKernelEmit`, `LinkedKernelEmitMain` | the emitter executable `linked-kernel-emit`: the SHA-512, SHA-256, BLAKE2b, Keccak-f and ChaCha20 objects used by `bench/hash_linked_compare/Makefile`, each written only when its check holds |

The parameter tables are checked against the standards outside Lean, in the development
checkout SSProve-lean: `bench/sha2_template_h0`, `bench/blake2_template_params`,
`bench/keccak_template_params`.

## Compiling a template with `compileRegion`

A template becomes a linked callee of `compileA` through `LinkedFn.ofRegion` over
`NFProg.ofCom` of the program. `compileRegion` accepts a program only in the following form:

- **Outputs by register-index stores.** Write the result with `genStoresIdx`
  (`regConst` then `stackStore`). The cell fold of the region back half has no case for
  the immediate-index store of `genStores`, and the wide address gate refuses it.
- **No fresh output array.** `.stackZero` prints as `ZEROARR`, which the printed-body gate
  refuses. Store into an argument array.
- **One read-only array.** A linked kernel admits at most one read-only array argument, so
  pack the inputs into one array (`sha2InCtxtP`, `blake2InCtxtP`: chaining words at 0-7,
  message words at 8-23). The output array is separate and is not read. Scalars
  (BLAKE2's counter and flag words) are register arguments.
- **Rotations and `andn`** (SHA-2's `Ch`, Keccak's `χ`) are compiled natively (`ROR` and the
  BMI1 `ANDN` of the encoder); the region legalisation `legalizeRegion` is the identity
  (`Haxc/AndnLegal`), and the and-not and rotate legalisations `legalizeAndn` and
  `legalizeRor` are proved and not applied.
- **Size.** In a module `compileRegion` is evaluated by the interpreter (the modules are not
  precompiled, so `native_decide` is no faster than `#eval`), and its cost grows faster than
  linearly in the number of lets: the 12-round BLAKE2b compression does not finish within the
  language-server limit, and the executable `linked-kernel-emit` (`LinkedKernelEmitMain`)
  compiles it.

The leakage obligation of `calleeSpec_of_compileRegion` follows from a template's
`*_events` theorem by `Dialects.NFLeak.nfct_ofCom_of_fixed` (module
`Dialects/NFLeakOfCom`).

Before writing proofs over a compiled template, evaluate each stage of `compileRegion` on it
(`regionExportableB`, `exportR`, `regionCallee`, `regionLprogC`, the printed body,
`encodableLinstrR` per instruction, the conjuncts of `regionCoB` and `regionCtB`). A
`native_decide` over the result of a refused compile crashes the language-server worker.
