# Correctness methods: descent, ascent, transfer

A correctness theorem about code in the CatCrypt workspace is proved by one of three
techniques or by a composition of them. A program that a technique cannot express
leads to an extension of that technique (a front construct, an ascent rule, a
registered relation), so every proof stays within the three.

| Technique | Direction | Judgement | Proves |
|---|---|---|---|
| Descent | source to bytes | simulation of each pass | the emitted code has the denotation of its source |
| Ascent | given code to a Lean function | `Corres`, `FnCorres` | the given code computes a stated Lean function |
| Transfer | across a representation | `Related`, `Param` | a fact about abstract values holds of their representations, or conversely |

This package depends on CatCrypt-core, hax-lean and ParamTransfer (`lakefile.lean` gives
the pinned revisions). Paths below are relative to this package unless the text names
another package.

The operation semantics that these theorems are stated over, compared with LLVM, MLIR
`arith` and Rust at every layer, are in
[SEMANTICS.md](CatCrypt/Crypto/SecureCompilation/VIR/SEMANTICS.md).

## Descent: the verified compiler

Descent generates code from a source and proves each lowering a simulation. The
source is therefore the specification: correctness is equivalence to the source (the
Rust reference for extracted code), and known-answer tests are regressions. The chain
runs from the front through `LowCT`, the SSA dialects, `Com jasminDialect` and
`Lprog` to the compiler's x86, AArch64 and RISC-V encoders. The intended source is
orchestration: Rust above the field interface, with field operations as primeIR calls
and limb-level or bit-level kernels as calls to optimised implementations whose
correctness is a template theorem or an ascent theorem ([ASCENT.md](ASCENT.md)).

A template theorem covers straight-line word arithmetic generated from an algebraic
template: one denotation theorem over every parameter record, a bounds certificate decided
per instance (`boundsOk` with `denote_eq_denoteZ_of_boundsOk`, `SchedOk`), and a bytes
theorem per family, such as `field_correct_bytes` (`Haxc.FieldBytes`) for the field
product, whose only per-instance hypothesis is acceptance by the region back half
`compileRegion`, whose correctness is `compileRegion_correct`.
[FIAT_TEMPLATES.md](FIAT_TEMPLATES.md) gives the template families and the instance
tables with the accepted programs.

- The hax front `haxToLowCT` in `CatCrypt/Crypto/Hax/` lowers hax-lean's `ImpExpr` to
  `LowCT`. Its simulation theorem `haxToLowCT_simulates_programT`
  (`CatCrypt/Crypto/Hax/HaxToLowCTSim_ProgramTower.lean`) holds for builtin tables that
  implement neither `array_update` nor `index`; the earlier form
  `haxToLowCT_simulates_program` assumes that no builtin returns a scalar, which no table
  implementing hax arithmetic satisfies. Its modules carry `deprecated_module`. It serves the kernel producers and the `LowCT` → Rust
  route of [HAX_RUST.md](HAX_RUST.md); `compileA` does not use it (next item). Early exits
  lower to exit-flag form. `scalarizeExitIn`
  (`CatCrypt/Crypto/Hax/HaxToLowCTExitWordOps.lean`) replaces marshalled word calls by
  scalar assignments and unsigned comparisons by their signed forms. `placedUse`
  (`CatCrypt/Crypto/Hax/HaxToLowCTPlaced.lean`) checks that every name is used in the
  heap of its placement. [HAX_RUST.md](HAX_RUST.md) gives the procedures.
- The front of `compileA` is `haxToNF`. It selects bodies with the shape check
  `shapeAccepts` (`CatCrypt/Crypto/Hax/HaxFrontPrepShape.lean`; the body is `nfBody`,
  `Haxc/NFFront.lean`), and the import closure of the headline modules contains no module
  of `haxToLowCT`. The tables the fronts share are in modules of their own: the call names,
  widths and scalar values (`CatCrypt/Crypto/Hax/HaxCallNames.lean`), the acceptance tests
  `FrontOracle` with the body selection (`Hax.HaxFrontOracle`), the `u64` tables
  `hax64Exit` and `hax64WExit` (`Hax.Hax64Table`), the spine and typing facts of a body
  (`Hax.HaxSpine`) and the word results of source runs (`Haxc.WordResult`).
- In the Jasmin `.jinc` importer (`CatCrypt/Crypto/Jasmin/`),
  `JincToCom` reads the straight-line fragment, `JincElab` elaborates it to
  `Com jasminDialect`, and `JincToLowCT` emits `for` and `while` as the loop nodes
  `RFor` and `RWhileNz`. `JincInline` partially evaluates a Jasmin source unit
  (inlining, constant folding, scalar replacement of register arrays).
  `importFunRolled` keeps a loop over an affine counter rolled, as a loop over a
  run-time trip index. The correctness theorem of an imported leaf is stated over the
  `LowCT` or `Com` that the import produces. `KeccakJincImport` takes formosa-keccak's Keccak-f[1600] through this path.
- The scalar front's denotation theorems assume a coverage fragment: `IsCoveredSU` for
  `transU_denote`, `IsCoveredSCtl` for `frontLoopBodyJ_denote` and
  `translateDialectControl_denote_ctl`. `transU` takes the entry environment and emits
  the trace of the body at that environment, with each conditional decided and each loop
  unrolled there. `coveredB` and
  `isCoveredSCtl_of_coveredB` (`CatCrypt/Crypto/SecureCompilation/Dialects/CoveredSCtlDecide.lean`)
  discharge it by `decide`.
- The ABI export of the kernel producers, `Com.toLprogPhysAbi` (`comToLfundefPhysAbi`,
  `VIR/JasminLprogExport/ExportPhysAbi.lean`), stores output `j` to the `j`-th cell of its
  `outStoreMap` from the binding its producer names (`outNames`): the binding whose
  destination is that register. A producer that names none gets `defaultOutNames`: for one
  cell the returned binding, for several the last bindings only when no instruction of the
  body reads any of them, and no stores otherwise. `outStoresOf` keeps the stores only when
  every name is the destination of exactly one binding (`defCount_of_mem_outStoresOf`), and
  `JasminInlineStoreOrder.physBodyWithStores_cell_value` reads the cell of a store as the
  value of the register of the binding it names. No theorem relates the stored values to the
  denotation of the `Com`; the stores are tested by the known-answer tests of the emits, and
  `ownedCheckTy` compares them across the owned back end. `compileA` does not use this
  export's output stores: its allocation passes no `outStoreMap` (`regionAllocC`,
  `lfundefPhysAbiOfVirtCert`).
- The dialect-tower statements from `LowCT` are `rustToJasminCom_endToEnd_unconditional`
  (`VIR/CompilerCorrectnessExtracted.lean`), which ends at the Jasmin dialect and gives
  each leaf call the default value of its type, and the straight-line demonstrations
  `com_x86_e2e`, `com_arm_e2e` and `com_riscv_e2e`. The three demonstrations compile a
  straight-line, register-only `Com` through the `ScalarTarget` instruction selection
  (`ScalarLin.lean`) into register models whose registers are named by strings, over
  virtual registers without allocation. `robustCompilation_source_to_x86`
  (`VIR/RobustCompilationPipeline.lean`) takes the x86 step as the field `semRefine` of a
  `JasminVerifiedCompiler` record, and its source is the lattice dialect, whose NTT is the
  identity; it is not a statement about an x86 compiler, and it is not constant-time
  evidence (it has no constant-time conjunct).
  [HEADLINES.md](HEADLINES.md) states each with its hypotheses.
- The hax compiler `haxc` (`CatCrypt/Crypto/SecureCompilation/Haxc/`, executable
  `lake exe haxc`) composes the hax front, the route to the Jasmin dialect, the export to
  `Lprog`, the compiler's back end and the encoder, and ends at decoded x86 bytes run by the
  address machine `aMachine`. The bytes are read by the package's own decoder
  `decodeLprog` and run on its own x86-64 model `aMachine`; the encoder round trip
  `roundtrip_block` relates the encoder to that decoder. Its general theorems quantify over
  every module the compiler accepts: each holds for every result of `compileA`, and takes
  `compileA m σ fname = some (P, bytes)` as its hypothesis. Acceptance is decided by the
  checks of `compileA` when it runs: the domain check `HaxModule.refusal?` of the front
  (`HaxModule.refusal?_eq_none_iff`: it refuses nothing exactly when `haxToNF` returns a
  program), the gate `regionCoB` and the leakage checks `regionCtB` of `compileRegion`. No
  theorem states that `compileA` accepts every module of the domain. In the domain, an
  array of a function of a module is an array of unsigned integers of at most 64 bits, and
  the front reads a source array as one 64-bit word per element (`modFnElem`,
  `Haxc/NFChain.lean`); the source semantics keeps no element width.
  - `haxc_correct_auto` (`Haxc/RegionLinkCall.lean`), value correctness: for a result
    `(P, bytes)` of `compileA m σ fname` on a module whose linked functions have distinct
    names and are linked kernels (`LinkedKernel`), the bytes decode to a program `prog`,
    and from every entry state satisfying the regions of the layout `σ`, every value of a
    source run of `m` is read back by `σ` from a halting run of `prog` on `aMachine`, with
    the stack register restored and the memory outside the stack frame and the pointer
    regions unchanged, or, for a program that calls a linked function, from a halting run
    through the call. The statement is partial correctness: it concerns source runs that
    reach a value. The source run `haxRuns` reads a scalar parameter of an unsigned type
    narrower than 64 bits at its width: `deriveAbi` lists its register in `AbiLayout.widths`,
    the environment is read off the entry state with each such register cut to its low bits
    (`narrowEntry`, `AbiLayout.clean`; `AbiLayout.read_clean_lt`, `read_clean_congr`), and the
    compiler cuts the parameter at entry by a binding of the source (`narrowStage`,
    `haxRunsW_narrowStage`, `Haxc/NarrowStage.lean`), so the theorem holds whatever the caller
    leaves in the bits above. The chain is proved at the whole registers (`haxRunsW`). The
    regions (`AbiLayout.Regions`: the bounds) and the public data (`PubAgree`) still read
    the whole register of a narrow parameter. `haxc_correct_auto_saved` adds, in the first case, that every System V
    callee-saved register (`DecodedCT.calleeSaved`: `%rbx`, `%rbp`, `%r12` to `%r15`) holds
    its entry value; `NFEntry.compileR_correct_saved` and `compileRegion_correct_saved`
    state the same at an entry and for the back half. The printed body saves and restores
    only the callee-saved registers it writes (`frameTrim`), and the restoration check
    `restoreB` accepts a register no instruction writes by `wireKeepsRegB`.
  - `haxc_ct_proved_all` (`Haxc/ComposeCTStraight.lean`), constant time: for a result of
    `compileA`, every decoding of the bytes is constant time under `ctRegime` between entry
    states that satisfy the regions of `σ` and a precondition `Pre`, agree on its public
    data and from which the module has a source run, given four hypotheses: constant time
    of the translation `haxToNF` (`HaxToNFCTLOn`, a semantic statement about the translated
    program), termination of the prepared source at one fuel on every such entry state
    (`hterm`), labels that agree with the public data of the layout (`PubLabelsOK`) and
    distinct layout names. `haxc_ct_proved_all_of_check` is the same statement with the
    Boolean level check `haxToNFCTBL … = true` in place of `HaxToNFCTLOn`, which it derives
    through `haxToNFCTL_of_haxToNFCTBL`; `haxc_correct_auto_ct_proved_all` joins it with
    value correctness.
  - `haxc_gate_proved_all` and `haxc_rc_proved_all` (`Haxc/RCInstance.lean`): from the
    level check `haxToNFCTBL` and termination of the source on every entry state satisfying
    the regions of `σ` (`hterm`), every decoding of the bytes satisfies the gate conclusion
    `GateConclusion` of CatCrypt-core's `CatCryptCore.Crypto.RCGate` (value correctness and
    constant time together). `haxc_rc_proved_all` restates the gate conclusion as
    `RobustCompilation 0` between the real observation (the result that `σ` reads back from
    the target and the leakage trace of `prog`) and an ideal observation whose trace the
    choice simulator `RCGate.simLeak` (defined by `Classical.epsilon`) picks from the
    public projection `pubOf σ`; a context only chooses the entry state. The conjunct is
    `RCGate.rc_of_gate` at the gate conclusion and determinism of the target result
    (`haxcTgtRes_det`), and it holds for every compiler that satisfies the gate conclusion
    with a deterministic target.

  For a result that pairs an array with one of its words, `haxc_correct_auto_tuple`
  (`Haxc/ComposeTuple.lean`) is the value statement, and `haxc_correct_auto_ct_proved_all`
  and `haxc_correct_auto_tuple_ct_regions` (`Haxc/ComposeCTStraight.lean`) state value
  correctness and constant time together. The worked instances are
  `mpn_and_n_correct_auto` (`Haxc/AndNCorrect.lean`), `ltu_correct_auto`
  (`Haxc/LtuCorrect.lean`), and `mpn_and_n_correct_auto_ct_regions`,
  `mpn_and_n_rc_proved` and `ltu_rc_proved` (`Haxc/WorkedKernelCorollaries.lean`). Each
  keeps the acceptance `compileA … = some (P, bytes)` and, where it states constant time,
  the level check `haxToNFCTB … = true` as hypotheses; `mpn_and_n` is at the layout
  `andAbi4` of three 4-word arrays (`n ≤ 4`).
- `compileA` (`Haxc/ComposeV1.lean`) is `compileARegion` at the stages `pairStage m σ`: the
  narrow stage `narrowStage`, which binds each narrow parameter to its register cut to its
  width at the head of the entry and is the identity on a layout without widths, then the
  pair tail stage `pairTailStage`, which strips a tail `let y = a[k]; (a, y)` of the entry; `compileARegion` is the region
  compiler `NFEntry.compileR` at the hax entry `haxEntry` and the data of the linked
  functions of the module. Its front is `haxToNF` (`Haxc/NFChain.lean`), whose domain check
  is `HaxModule.refusal?`; its chain is `extChain` (`Haxc/ExtChain.lean`); its back half is
  `compileRegion` (`Haxc/RegionBackend.lean`), with the gate `regionCoB` and the leakage
  checks `regionCtB`. `haxc_correct_auto` is `NFEntry.compileR_correct_linked` at
  `haxEntry` and the stages `pairStage`, through `compileRegion_correct`. The compile line is
  `compileA = haxToNF → extChain → compileRegion`, and `compileRegion` is the only back
  half; the field modules compile through it as well. The compiler has three fronts
  ([PIPELINE.md](PIPELINE.md)), each with an entry of the region compiler and a correctness
  theorem. The hax front is `haxToNF` at the entry `haxEntry`, reached through `compileA`,
  with `haxc_correct_auto`. The Aeneas front `reifyAeneas%` reads the Lean output of Aeneas
  for a Rust function as an `NFProg nfDialect` program with a proof of its denotation; its
  entry is `aeneasEntry` (`AeneasFront/Entry.lean`), through `extChain` and `compileRegion`,
  and `NFEntry.compileR_correct` and `aeneasEntry_compileR_ct` (`AeneasFront/EntryCT.lean`)
  hold at it; `AeneasFront/README.md` lists its statements and the test functions compiled
  to bytes. Its domain is unsigned and signed scalars of at most 64 bits, Booleans, arrays,
  structures of scalars (read field by field, `Reify.okStruct`), and loops over a range, over
  `enumerate`, `step_by` and `zip` (`enumRangeIter`, `stepByRangeIter`, `enumArrayIter`,
  `zipArrayIter`, `AeneasFront/Iterators.lean`). A checked signed `+`, `-`, `*` is read under
  its overflow guard (`iadd_guarded`, `isub_guarded`, `imul_guarded` at `i8` to `i32`,
  `iadd64_guarded`, `isub64_guarded`, `imul64_guarded` at `i64`; `AeneasFront/SignedGuard.lean`,
  `SignedGuard64.lean`). The entry `aeneasRange% f [I₁, …]` (`AeneasFront/RangeEntry.lean`)
  proves `∃ y, f xs = .ok y` for the arguments in the intervals, by the interval checker
  (`NFRange.check_sound'`, `aeSpec_sound`) and the converse of the reading, `completeAeneas%`
  (`noPanic_of_cover`, `aeneas_noPanic`), with signed arguments of negative lower bound
  (`memI_cases`, `memI_neg`). `nfToRustM` reads an NF program into the Aeneas monad and
  `nfToRustM_sim` (`AeneasFront/Loops.lean`) shows that its values are values of the compiler's
  denotation. `xcheck_sound` (`AeneasFront/XCheck.lean`) states that when the canonical forms of
  the hax and the Aeneas translations of a function are equal, a hax run and an Aeneas run from
  one entry state return the same value. The flat certificate `f xs = .ok y` is the result `ok y` of upstream's
  interaction-tree monad: `toUp` with `toUp_eq_ok_iff` and `AgreesUp.loop` (package catcrypt-aeneas,
  `CatCryptAeneas.Agree`).
  The Lean front `reifyImp%` / `reifyField%` reads a Lean function as a typed
  hax-lean literal that enters `compileA`, with `leanFront_correct` and
  `leanFront_correct_mixed` (section "The Lean front" below). On a module with linked functions,
  `compileRegion` reads the table of their data (`CalleeTab`) and checks the calling body
  in one class of printed bodies: `printedAddrCWB` with the gate `imgGateCBW`
  (`X86Backend/ImageAddrCallW.lean`), which admits one-bit and cell-indexed instructions,
  and the width conjunct `bitsDeadB` of `calleeChecksB`. The segments between calls pass
  `calleeSegB` (`X86Backend/CalleeSegCheck.lean`, `calleeSegB_soundK`), and the decoded
  code of each linked kernel passes `keepCheckAtB` at the frame of its code and the store
  policy `StorePol` it declares (`calleeCodeB`, `calleeCodeBT`).
- `compileRegion` (`Haxc/RegionBackend.lean`) is the gate `regionExportableB`, the
  narrow-word stages `narrowPrep` (`VIR/NFProgNarrowPrep.lean`) and the stages
  `regionBack` on the program they return, over the context `Γ.map wideTy`. The
  narrow-word stages are the widening `widenJ`, which holds every word of width 8, 16 or
  32 zero extended in a 64-bit register or a 64-bit array slot, mask elimination
  `maskElim`, which removes a mask whose value reaches only width-insensitive operations,
  dead-binding elimination `NFProg.dce`, and the carry pairs `carryPair`, which put the
  data binding `addCarryLo` of an add back before a carry-out `addCarryHi` that does not
  directly follow it (the printed class reads a carry-out as the second half of the add
  before it, `carryPrevB`; dead-binding elimination drops an unread data binding and a
  wide template may bind a carry-out alone), with `denote_carryPair`,
  `regionExportableB_carryPairGo`, `callFree_carryPairGo` and `leakRunM_carryPairGo`.
  Their theorems are the denotation
  (`narrowPrep_denote_eq`), acceptance by the export gate (`narrowPrep_of_exportable`),
  call freedom (`callFree_narrowPrep`) and the leakage relation and events
  (`narrowPrep_ctRel`, `narrowPrep_events`). The code that runs is the linear-time form of
  each pass, `@[csimp]`-registered through its equation with the definition
  (`dce_eq_dceLive` in `VIR/NFProgDCELive.lean`, `maskElim_eq_maskElimFast` in
  `VIR/NFProgMaskElimFast.lean`, `mapVar_eq_mapVarFast` in `VIR/NFProgWiden.lean`), so
  the theorems hold of it. `compileRegion_correct` states correctness at the widened
  valuation `mapVal V`, a caller passing each narrow argument in a 64-bit slot with zero
  high bits; `compileRegion_correct_wide` is the statement at 64-bit arguments and a
  result other than an array of narrow words, and `compileRegion_spec` lists the stages.
- The register allocation of `regionAllocC` and `regionLprogC` splits spilled intervals
  on a body without a call: it runs under the split configuration `bodySplitOpt`
  (`bodySplitCfg` in `VIR/JasminLprogExport/ExportPhysAbi.lean`; none on a body with a
  call). A run of touches of a slot within one segment, consecutive touches at most
  `splitGap` trace positions apart, is a piece; pieces of a slot held in a stack cell
  compete for a register in the same scan `physScanSpill`, and `physBodySplit` renders a
  piece in its register with a reload of the cell before its first read and a store
  after its last write. The gap `splitGap` is a heuristic constant: no theorem depends on
  its value. Soundness does not depend on the split: the gate (`renImageB` with
  `ownedCheckMC`, `regionMergeB`, `regionCoB`, `regionCtB`) checks every split body, and
  `compileRegion_correct`, `compileRegion_spec` and `regionChain_bytes_ct` are stated of
  `compileRegion`, whose allocation is `regionLprogC` at its default configuration. Of the completeness lemmas,
  the scan invariants (`physScanSpill_ScanInv`, `physScanSpill_no_collision`) and the
  merge completeness (`regionMergeB_regionLprogC`, `mergeSep_regionLprogC_complete`)
  hold at every split configuration. The image-class completeness lemmas
  (`physImgB_regionExport` in `Haxc/RegionPhysImg.lean`, `physImgB_regionExport_param`
  and `physImgB_regionExport_words` in `Haxc/RegionPhysImgArg.lean`, `regionAllocFn`,
  `regionLprogC_lp_funcs`, `physImgB_printed` and `regionCoStage_ne_physImgB` in
  `Haxc/RegionPhysImgGate.lean`, and the lemmas of `Haxc/RegionPhysImgCmp.lean`,
  `RegionPhysImgFlag.lean`, `RegionPhysImgLoad.lean` and `RegionPhysImgSide.lean` over that
  allocation function) are stated at the unsplit allocation `noSplit`: no theorem
  states that the image class `physImgB` accepts a split body, which the gate decides
  when it runs.
- The image route `CellFoldLReg.routeBW` (`X86Backend/CellFoldLReg.lean`,
  `loop_image_bytesW`) covers loops with carry chains and cell accesses, with a width
  analysis that joins one-bit names at labels (`seedAt`, `imgGateBW_of_old` in
  `X86Backend/ImageAddrSimW.lean`). Inside `routeBW` the call of `ownedCheckMC` is the
  translation validation of register allocation and the other conjuncts are decided
  side conditions, so the route has one validated step. `straightRegW_bytes`
  (`X86Backend/ImageStraightRegW.lean`) takes a register-returning straight-line
  program over `printedAddrWB` to the bytes, and `straightRegW_bytes_ct` is its
  constant-time statement. No stage of `compileA` calls these image routes.
  The compare reload: `cmpReload`
  (`X86Backend/CmpSpillReload.lean`) rewrites a compare whose first operand is a spill
  slot into a copy to the scratch register and a compare on it, and the printed program
  `printedLprog` (`Haxc.BackHalfBase`) passes every body through it. Its semantic
  theorem `cmpReload_lsemFuelMemF` holds for a body accepted by the decidable check
  `cmpReloadOK` (the body is free of the scratch register and of `MULX`). `cmpReload_of_checked` (`X86Backend/CmpSpillEncodable.lean`) shows that the pass
  is the identity on a body the checked encoder accepts.
  `fieldChain_correct_auto` (`Haxc.FieldLowerChain`) composes the field chain front
  with `compileRegion` at every limb count and modulus record, with the front and compile
  equations as hypotheses.
  The constant-time conclusion of `haxc_ct_proved_all` is
  derived from constant time of the translation (`HaxToNFCTLOn`) through the region chain
  (`regionChain_bytes_ct`): the chain passes (`haxToNFCT_of_haxToNFCTB`), the export
  (the reference by `regionFused_memFCT_of_virtCT` and `regionRef_memFCT_of_virtCT`),
  allocation and printing by translation validation (the image by
  `regionImage_memFCT_of_virtCT`, `Haxc/RegionCtRun.lean`) and the bytes
  (`regionChain_bytes_ct`); `compileRegion` returns
  bytes only if the leakage checks `regionCtB` accept the printed body.
  On a module with linked functions, the calls of the calling body are covered by the
  leakage check `calleeCtB`, which runs `ctCheckRXT` on the calling body at the interface of
  the table of called functions, and `ctCheckRXT_sound` (`Haxc/CTRegionsCallOut.lean`) at
  the blocks of the region of their codes (`compileRegion_call_bytes_ct`,
  `Haxc/RegionCallCT.lean`); the region is the decode of the concatenated codes by the
  prefix property of the decoder (`decodeLinstr_ext`, `regionBlocks_of_decodes`,
  `X86Backend/LprogBytesLinkReloc.lean`). The instances `mpn_and_n_rc_proved` and
  `ltu_rc_proved` (`Haxc.WorkedKernelCorollaries`) are `haxc_rc_proved_all` at `mpn_and_n`
  (layout `andAbi4`) and at `ltu`, with the acceptance by `compileA` and the level check as
  hypotheses. For a loop of field multiplications, `fieldRegionFront_nfCT` (`Haxc.FieldLoopCT`) derives
  the constant-time property of the region program from the level check of the lowered
  program, and `regionChain_bytes_ct` carries it to the bytes of `compileRegion`.
- On `Lprog`, `LprogGpRealloc` re-allocates general-purpose
  registers with an untrusted allocator whose decisions a checked pass validates.
  `ConstIndexFold` rewrites each register-indexed load and store with a known index
  into displacement form (`gatherPrinted_constIndexFoldBody`). Two passes have a
  constant-time module: `LprogGpReallocCT` shows that the re-allocation introduces no
  register-indexed access, and `ConstIndexFoldCT` that the fold and the dead-move
  elimination leave the `runBlock` leakage trace unchanged. `OptimizeBasicBlocksCT`
  gives a body on which copy propagation followed by the gather introduces a
  secret-indexed load. `X86Backend/DecodedCT.lean` checks constant time at the
  shipped bytes.
- The tactic `kernel_rfl` (`CatCrypt/Tactic/KernelRfl.lean`) proves a straight-line
  `semScalar` run lemma by one kernel evaluation of `ScalarStraightRun.runProg`.
  `word_bound` (CatCrypt-core module `CatCryptCore.Tactics.WordBound`) closes
  word-bound side goals.

#### The Lean front

The fronts of the compiler and their theorems are listed in [PIPELINE.md](PIPELINE.md). A Lean
function enters through `reifyImp%` (`CatCrypt/Hax/ReifyImp.lean`), which reads its body
(`let` bindings, applications of named operations as calls, tuples and their projections,
conditionals, options and literals) as an `ImpExpr` literal in A-normal form.
No theorem covers the reifier; the tactic `ascend_reified` runs the ascent generator on each
literal and proves that it denotes the function (`FnCorres`). `leanFront_correct`
(`Haxc/LeanFront.lean`) states that the decoded bytes of `compileA` on the typed literal halt
with the encoding of the function's value, from every entry state whose canonical environment
is the entry environment of the ascent result at an argument in its guard; `leanFront_correct_mixed`
(`Haxc/LeanFrontMixed.lean`) is that statement at a layout without constants whose parameters
are `u64` scalars and word arrays in any order, each read from its register (`AbiArg.read`).

A Lean function over `ZMod p` enters through `reifyField%` (`CatCrypt/Hax/ReifyField.lean`), which reads
its field operations as calls of the tagged heads `m#p<p>`, an application of `Hax.index` or
`Hax.array_update` at an element type `ZMod p` with `p < 2^64` as the runtime operation `index` or
`array_update`, and a counted fold `Hax.foldRange` as a `for` loop. The instance `mix_bytes` (`Haxc/LeanFrontMixed.lean`) compiles a function over
BabyBear that reads two arrays at fixed indices and multiplies by a scalar. An element of `ZMod p` is encoded as the integer of its canonical representative below
`2^64` and as the array of its `fieldLimbs p` little-endian limbs at `p ≥ 2^64`
(`enc_zmod`, `enc_zmod_wide`), the values the table of `compileA` reads at a narrow and at a
wide tagged head. `leanFront_correct_field2` and `leanFront_correct_field1` state the
correctness of the bytes of one field operation under a layout with an output buffer at
`%rdi`, with the literal ascended by `fnCorres_fieldOp2` and `fnCorres_fieldOp1`.

The instances are in `Haxc/LeanFrontFields.lean`, the product, square, sum and difference at
the base primes, each `compileA` on the typed literal under `FieldRoute.fieldAbi` (output
buffer at `%rdi`, `y` at `%rsi`, `x` at `%rdx`; the square reads `x` at `%rsi`). The wide
template of the modulus is Solinas at the moduli `2^k - c` (secp256k1, Curve25519, P-521,
Poly1305) and canonical Montgomery at the others (`FieldWideInline.wideTemplateOf`). An accepted function has `<f>_compiles` (`native_decide`)
and `<f>_bytes` (the decoded bytes halt with the canonical limbs of the value); the rows
`field/<prime>_<op>` of `catcrypt-emit` write its object. The instances and their byte
theorems:

- Solinas: secp256k1 and Curve25519 (4 limbs), P-521 (9 limbs), Poly1305 (3 limbs), each
  `<prime>Mul_bytes`, `<prime>Sqr_bytes`, `<prime>Add_bytes`, `<prime>Sub_bytes`;
- canonical Montgomery: P-256 and BN254 (4 limbs), P-384 and BLS12-381 (6 limbs), each
  `<prime>Mul_bytes`, `<prime>Sqr_bytes`, `<prime>Add_bytes`, `<prime>Sub_bytes`.

The products by the limbs of `R^2 mod p` in the Montgomery template are widening products
whose low and high halves the `MULX` fusion pairs, so the e-graph rule set `jasminRules`
rewrites no 64-bit multiply (`Aegraph.asMersenne_of_le`): its rule for a multiply by `2^a - 1`
acts below width 64.

[HEADLINES.md](HEADLINES.md) lists the headline theorems, and
[NAVIGATION.md](NAVIGATION.md) the directories that hold them.

### Routes as runs of certified pass chains

`VIR/PassChain.lean` defines a chain `Chain P Q` of named steps, its run (the
composite of the steps in `Option`), a certificate `Cert c S T` with one step
certificate per step against semantics `S` and `T`, and `PassChain.Cert.sound`: when
the run of `c` on `p` returns `q`, inputs related by the certificate give outputs
related by it. `PassChain.Cert.ct` is the leakage form. Each high-tier route of `haxc`
is defined as the run of a chain, and the denotation theorem of the route is
`Cert.sound` of the chain's certificate. The shared pieces `comSemOf`, `routeSem`,
`straightStep` and `straightCert` are in `Haxc.RouteChain`.

| Route (module) | Chain and its steps | Certificate and `Cert.sound` consumer | Route theorem |
|---|---|---|---|
| `extChain D` (`Haxc.ExtChain`) | `extChain D`: tuple flattening `flatSameStep`, then `extChainCore D`: output-type check `outTyStep`, `dceStep`, `extCallStep D` (`nfToCatExt` at the declared procedures `D`), `aegraphStep catRules`, `mapStep catToJasmin`, `montifyStep`, `fieldDialectStep`, `lowerSelectsStep`, the range stage `synRangeStep` (`RangeAnnSyn.synRange`: `loopRange` at the intervals of the loop-carried variables that the synthesiser `synAnn` proposes and the stage checks, `forInductive`, `whileInductive`, at the full lane range where a proposal fails), `aegraphStep jasminRules`; on a program whose flattening `nfToCat` translates after `dceStep`, it returns what `nfChainPre` returns on the flattened program (`extChain_run_of_nfToCat`) | `extChainCert`, `extChain_denote` | `haxc_correct_auto` |
| `compileField P` (`Haxc.FieldRoute`) | `fieldChainId P` = `limbChainVia (Step.id _) (GoodVB P) (fieldCom P)`: optimisation slot, limb step, identity, `straightStep` | `limbChainViaCert`, `limbChainVia_denote` | `compileField_denote` |
| `compileFieldS S` (`Haxc.FieldRoute`) | `fieldChainSId S` = `limbChainVia (Step.id _) (GoodLB S) (fieldComOf (lowerOpL S))` | `limbChainViaCert`, `limbChainVia_denote` | `compileFieldS_denote` |

The optimisation slot of the field chains is the identity step. A route theorem that keeps
the compile hypothesis holds for every program the back half accepts on that route.
[FIAT_TEMPLATES.md](FIAT_TEMPLATES.md) has the tables per instance.

### Proofs, checks and translation validation in `haxc`

Each leg of `haxc` is a theorem whose hypothesis on the program is a check that the
compiler runs: for a body accepted by the check, the theorem gives the simulation. The
compiler returns `none` when a check fails, so the theorems range over the programs it
accepts. The route to the Jasmin dialect is the chain `extChain` of the previous
subsection, with `extChain_denote`. The checks are of two classes.

- Class D: a decidable predicate on one program, with a soundness theorem. It is the
  side condition of a proved pass.
- Class V: a check that compares the output of a transformation with its input, with a
  soundness theorem for accepted pairs. Register allocation is the class V step of the
  design.

In the table, a name given with a `Haxc.*` module is in
`CatCrypt/Crypto/SecureCompilation/Haxc/`.

| Statement proved | Programs | Check and class | Lean names |
|---|---|---|---|
| An accepted command lies in the guarded coverage fragment `IsCoveredSCtlGuarded` | `LowCT` commands accepted by `coveredGuardedB` | `coveredGuardedB`, D | [`isCoveredSCtlGuarded_of_coveredGuardedB`](CatCrypt/Crypto/SecureCompilation/Dialects/TranslateDialectGuarded.lean) |
| The typed chain of the export, run by `lsemFuelMemF` from the ABI entry, halts with the return register holding the denotation of the program | straight-line programs returning a register, accepted by `straightCertB` | `straightCertB`, D | [`straight_export_faithful_abi`](CatCrypt/Crypto/SecureCompilation/X86Backend/ExportCertStraight.lean) |
| The certified loop node halts under `lsemFuelMemF` from the ABI entry with the output array decoding to the denotation of the program | a program with one runtime-count loop accepted by `singleLoopB` | the export certificate `comLCertNB`, V: a certificate, per program, of a fixed export function | [`singleLoop_export_faithful_gate`](CatCrypt/Crypto/SecureCompilation/X86Backend/ExportCertGate.lean) |
| Every halting run of the checked machine on a body from program counter `0` is matched by a halting run of the optimised body from the same state, with at most the same fuel, to a state with the same function name and zero flag and a base equal up to the program counter | whole bodies with labels under the block optimiser `optimizeBasicBlocks`: bodies accepted by `optBlocksMoveFreeOKB`; bodies accepted by `optBlocksOKB`, from states of the bridge invariant `RelInv`; bodies accepted by `keepOKB` with register destinations, given `CopyPropSim` at each straight segment | `optBlocksMoveFreeOKB`, `optBlocksOKB`, D | [`optBlocksMoveFreeOKB_sound`](CatCrypt/Crypto/SecureCompilation/VIR/LsemBridgePass/BlocksCfg.lean), [`optBlocksOKB_sound`](CatCrypt/Crypto/SecureCompilation/X86Backend/OptBlocksComplete.lean), [`optimizeBasicBlocks_wholeBodySim_of_copyPropSim`](CatCrypt/Crypto/SecureCompilation/VIR/LsemBridgePass/BlocksCfg.lean) |
| A pass applied to the straight segments of a body gives the same simulation on the whole body; the scheduler, store-to-load forwarding, spill-pair removal and load CSE are instances | bodies with labels accepted by `keepOKB`, with register destinations for forwarding and load CSE | `keepOKB`, D | [`lsemFuelMemFk_blockRel`](CatCrypt/Crypto/SecureCompilation/VIR/LsemBridgePass/CfgLift.lean), [`mapStraightRuns_lsemFuelMemF`](CatCrypt/Crypto/SecureCompilation/VIR/LsemBridgePass/BlocksCfg.lean), [`scheduleBody_lsemFuelMemF`](CatCrypt/Crypto/SecureCompilation/VIR/LsemBridgePass/BlocksCfg.lean), [`elimReloads_lsemFuelMemF`](CatCrypt/Crypto/SecureCompilation/VIR/LsemBridgePass/BlocksCfg.lean), [`reloadElimBody_lsemFuelMemF`](CatCrypt/Crypto/SecureCompilation/VIR/LsemBridgePass/BlocksCfg.lean), [`loadCSE_lsemFuelMemF`](CatCrypt/Crypto/SecureCompilation/VIR/LsemBridgePass/BlocksCfg.lean) |
| The fold of a body gathers, and the two blocks run to the same machine state and have the same leakage trace from every initial state | bodies that gather under `gatherPrinted`, under the constant-index fold, on `runBlock` over `JInstr` | `gatherPrinted` | [`foldInstr_lower`](CatCrypt/Crypto/SecureCompilation/X86Backend/ConstIndexFold.lean), [`KEnv.Holds.stepK`](CatCrypt/Crypto/SecureCompilation/X86Backend/ConstIndexFold.lean), [`foldCore_gather`](CatCrypt/Crypto/SecureCompilation/X86Backend/ConstIndexFold.lean), [`gatherPrinted_constIndexFoldBody`](CatCrypt/Crypto/SecureCompilation/X86Backend/ConstIndexFold.lean), [`foldInstr_lower_leak`](CatCrypt/Crypto/SecureCompilation/X86Backend/ConstIndexFoldCT.lean), [`gatherPrinted_constIndexFoldBody_leak`](CatCrypt/Crypto/SecureCompilation/X86Backend/ConstIndexFoldCT.lean) |
| A body and its two-address form, run from one state, end with equal memory and equal values at every name other than the save slot | every body, at `lsemStraight`; `twoAddrBody` is the identity on a body accepted by the printer precondition `twoAddrOK` (`bodyTiedOk`) | `bodyTiedOk`, D | [`twoAddrBody_lsemStraight`](CatCrypt/Crypto/SecureCompilation/X86Backend/TwoAddrLegalize.lean), [`twoAddrBody_of_bodyTiedOk`](CatCrypt/Crypto/SecureCompilation/X86Backend/TwoAddrLegalize.lean) |
| Every halting run of `B` from a state at program counter `0` is matched by a halting run of `B'` from the same state, and the end states agree on the registers `outs`, on the arrays and on the word memory; `ownedCheckML` adds equal leakage traces. A block of `B` whose symbolic run fails from every state has no halting run, and `ownedCheckM` accepts it without a comparison; the observed names are the caller's. `ownedCheckMC` also requires an output to compare, an observed name, an array store of `B` or a call shadow whose destination is one of its operands (`hasOutsB`), and no block of `B` whose symbolic run fails between its call shadows (`blocksRunCB`); a call shadow has no step of the flag machine, and the segments between the calls of a calling body are compared by `calleeSegB`. `ownedCheckML`, which compares traces and may observe no name (the leak check `regionLeakB` of the region gate observes none), requires `blocksRunCB`. `ownedCheckTy` adds `hasOutB` and `blocksRunB`. The flag machine steps the narrow buffer moves `MOV:8` and `MOV:16` of the byte and halfword ABI, loads and stores of the cells `mem.<base>.<off>`, as the source conjoined with `0xFF` or `0xFFFF` at its width, the word semantics of `applyOpn` | pairs `B`, `B'` accepted by `ownedCheckM`, by `ownedCheckMC` (bounds-checked runs) or by `ownedCheckML` (traced runs): the output of register allocation `reallocLprog` against its input | `ownedCheckMC`, `ownedCheckML`, V | [`ownedCheckM_sound`](CatCrypt/Crypto/SecureCompilation/X86Backend/OwnedLprogTV.lean), [`ownedCheckMC_sound`](CatCrypt/Crypto/SecureCompilation/X86Backend/OwnedLprogTVChecked.lean), [`ownedCheckMC_hasOuts`](CatCrypt/Crypto/SecureCompilation/X86Backend/OwnedLprogTVChecked.lean), [`ownedCheckML_sound_leak`](CatCrypt/Crypto/SecureCompilation/X86Backend/OwnedTVLeak.lean), [`lsemStepN_narrow`](CatCrypt/Crypto/SecureCompilation/VIR/JasminLsemWidthN.lean) |
| The first functions of `P` and `P'` have one name, the source function has an output the check compares (a result register, a written output cell or an array store, `hasOutB`), no block of its typed body has a failing symbolic run (`blocksRunB`; `ownedCheckM` accepts such a block without a comparison), and every halting run of its typed body from program counter `0` is matched by a halting run of the typed body of `P'` from the same state, with end states that agree on the result registers, on every cell the source body writes at an argument pointer or at the output-store base `R14` (`resOuts`; `mem_resOuts_of_cell`), on the arrays and on the word memory | program pairs accepted by `ownedCheckTy`: a function and its owned back end `ownedLprog`; the ABI export `Com.toLprogPhysAbi` writes its outputs to the cells `mem.R14.<off>` | `ownedCheckTy`, V | [`ownedCheckTy_sound_mem`](CatCrypt/Crypto/SecureCompilation/X86Backend/OwnedLprogTV.lean), [`mem_resOuts_of_cell`](CatCrypt/Crypto/SecureCompilation/X86Backend/OwnedLprogTV.lean) |
| `ownedCheckM` accepts the fold of a body against the body, and a body against its two-address form | non-empty straight-line bodies whose symbolic run lies in the fragment of the checker; for the two-address form, instructions accepted by `twoAddrRouteWF` | `twoAddrRouteWF`, D | [`foldIndexed_ownedCheckM_complete`](CatCrypt/Crypto/SecureCompilation/X86Backend/OwnedLprogTVDeadImm.lean), [`twoAddr_ownedCheckM_complete`](CatCrypt/Crypto/SecureCompilation/X86Backend/OwnedLprogTVTwoAddr.lean) |
| Every halting run of a typed body `pre ++ loop` is matched by a halting run of `pre ++ fuseMulHiRM loop` from the same state, with at most four times the fuel | typed bodies accepted by `fuseOKL`, from a base whose registers in the checked list have width 64 | `fuseOKL`, D | [`fuseMulHi_lsemFuelMemF_pre`](CatCrypt/Crypto/SecureCompilation/VIR/JasminLsemFuseMulHi.lean) |
| Every halting run of a function body without its return is matched by a run of the body that the back end `ownedLprog` gives it (block optimiser, constant-index fold, register re-allocation, two-address form), with at most five times the fuel, to a state related to the source state by `OwnedObs` (equal function name, flags and word memory, equal arrays off the slot arrays, equal result registers, slot arrays held in their cells) | functions ending in a return whose bodies pass `optBlocksOKB`, `FoldIndexedOK`, `reallocCfgOKB` and `twoAddrOK` | `optBlocksOKB`, `reallocCfgOKB`, `twoAddrOK`, D | [`ownedLprog_lsemFuelMemF`](CatCrypt/Crypto/SecureCompilation/X86Backend/OwnedLprogFuel.lean) |
| The same for the printed program `printedLprog` (the back end `ownedLprog` followed by the compare reload `cmpReload`), with at most ten times the fuel; the deadWriteRet half and the whole fusion post-pass `regionPostFuse` on programs | as above, with `cmpReloadOK`; for the post-pass, bodies passing the dead-write checks and the fusion check, read through `normMulx` | `cmpReloadOK`, `fuseMulHiOK`, D | `printedLprog_lsemFuelMemF` (`Haxc.PrintedLprogFuel`), `regionPostFuse_lsemFuelMemF` (`Haxc.RegionPostFuseLift`) |
| The printed program of `compileRegion` is `regionPrinted (regionPostFuse P0)`, the printed program `printedLprog` with the frame of each body trimmed by `frameTrim`, for the allocation `P0` of the allocation stage `regionAllocC` | every program `compileRegion` accepts | none | `regionImage_split` (`Haxc.RegionLprogSplit`) |
| The image `virtImg sl b` of a physical body is the typed body of its image body `imgL sl b` at the tag `shapeTag` of the instruction shape, which satisfies `TagShape`; when the image body of `c` is a pass `f` of the image body of `b`, the images of `b` and `c` are the typed bodies of `imgL sl b` and `f (imgL sl b)` at one such tag, so a theorem of `f` on typed bodies holds between the two images; the dead-write elimination `deadWriteRet` and the block optimiser `optimizeBasicBlocks` hold between images, with `Obs outs` and as a whole-body simulation from states of `RelInv A` | physical bodies whose image tags are functions of the destinations and the mnemonic (`shapeFunB`); for the two passes, bodies whose image body the pass commutes with, under `deadWriteStepOK` and the symbolic fragment, or under `optBlocksOKB`, at the shape tag | `shapeFunB`, `deadWriteStepOK`, `optBlocksOKB`, D | [`virtImg_eq_typeBody_shapeTag`](CatCrypt/Crypto/SecureCompilation/X86Backend/PhysImgSem.lean), [`virtImg_eq_typeBody_of_imgL_eq`](CatCrypt/Crypto/SecureCompilation/X86Backend/PhysImgSem.lean), `deadWriteRet_virtImg`, `optimizeBasicBlocks_virtImg` (`Haxc.RegionPrintedFuel`) |
| Each instruction of the lowering core and its lowering simulate one another up to agreement off the two scratch registers | instructions accepted by `lowerCoreOKB`: two-address operations and conditional moves over registers, two-address operations with a register destination and a spilled second source, one-source legalisation, loads without a spilled base or index | `lowerCoreOKB`, D | [`simS_lowerCore`](CatCrypt/Crypto/SecureCompilation/X86Backend/LowerFuelMemF.lean) |
| A halting run of a body is matched by a halting run of the body framed by the prologue (with the saves of the third and later arguments) and the callee-save restore, with the callee-saved registers restored from their slots | bodies with labels and jumps accepted by `frameInstrOKB`: no scratch register, no save slot, no return, call or base reload | `frameInstrOKB`, D | [`frame_lsemFuelMemF`](CatCrypt/Crypto/SecureCompilation/X86Backend/FrameFuelMemFCfg.lean) |
| Every checked run of the image of the cell body is matched by a run of the address machine on the body, in the image relation with one-bit carries and with copies of one-bit names between general-purpose names (`copyInB`) | bodies free of conditional branches whose cell body is accepted by `imgGateBW` and `physImgB`, the physical half of the register-allocation pair | `imgGateBW`, `physImgB`, D | [`image_addr_simBW`](CatCrypt/Crypto/SecureCompilation/X86Backend/ImageAddrCells.lean) |
| Every terminating run of the address machine on the body is matched by a halting run of the machine on the decoded function bytes, with the stack register restored, from entry states related register by register and with equal memory, on runs whose indexed loads miss the red-zone word and whose reads are 64-bit except carry-ins, cast sources and the one-bit source of a frame-word store or of a register copy (`RunSafe`, which `image_addr_simBW` discharges on the route) | printed bodies in the class `printedAddrWB` (with carry chains) or `printedAddrB` | `printedAddrWB`, `printedAddrB`, D | [`printedAddr_simW`](CatCrypt/Crypto/SecureCompilation/X86Backend/DecodePrintedAddrW.lean), [`printedAddr_sim`](CatCrypt/Crypto/SecureCompilation/X86Backend/DecodePrintedCFG.lean) |
| The function bytes of a body decode to its layout `fundefLayout`, and the bytes of the gated encoder decode to the program `p` | bodies accepted by `decodableLcmd`; bodies accepted by `decodesToB` at `p` | `decodableLcmd`, `decodesToB`, D | [`decodeLprog_encodeLfundefBytes`](CatCrypt/Crypto/SecureCompilation/X86Backend/DecodeLayout.lean), [`decodeLprog_of_decodesToB`](CatCrypt/Crypto/SecureCompilation/X86Backend/DecodeLayout.lean) |
| Every halting run of `lsemFuelMemF` from a state whose registers satisfy the entry facts is in bounds | bodies accepted by the abstract interpretation `idxInvCheckB` | `idxInvCheckB`, D | [`runIdxOk_of_idxInvCheckB`](CatCrypt/Crypto/SecureCompilation/X86Backend/IdxInvCheck.lean) |
| The decoded function bytes of the printed body are constant time when the source events of the single-loop program are | printed bodies accepted by the route check `routeB` with `ownedCheckML`, with the branches of the loop guard and back edge | `routeB`, D, with `ownedCheckML`, V | [`route_bytes_ct_loop`](CatCrypt/Crypto/SecureCompilation/Haxc/ComposeCTProved.lean) |
| The bytes decode to a program whose runs from entry states that satisfy the regions of the layout, agree on its public data and from which the source runs have equal leakage traces | a source accepted by the level check, and a printed body accepted by `regionCtB` in the gate of `compileRegion` | preservation along the region chain, with translation validation at allocation and printing | `regionChain_bytes_ct` (`Haxc.ComposeCTStraight`) |
| A block holds no `call`, and every leaky run of it from its first index to its `ret`, from an entry state whose out windows are disjoint from the `G` bytes below its stack register, restores the stack register, keeps every register outside the clobber set and keeps every byte outside those `G` bytes and the out windows | the decoded code of a linked kernel, at its clobber set, the frame of its code (`blockFrame`) with the red zone within the kernel's frame, and the store policy `StorePol` the kernel declares (`Hax.LinkedFn.pol`): a red zone and out windows, each a base register with the bounds of its displacements | `keepCheckAtB` in `calleeCodeB` and `calleeCodeBT`, D | [`keepCheckAtB_sound`](CatCrypt/Crypto/SecureCompilation/X86Backend/CalleeSig.lean), [`keepCheckAtB_of_keepCheckSWB`](CatCrypt/Crypto/SecureCompilation/X86Backend/CalleeSig.lean) |

In `compileRegion` one pair is validated. The call of `ownedCheckMC` in the gate conjunct
`renImageB` (`Haxc.RegionGate`) compares the reference chain with the image of the
printed body, observing the result copy and the written cells (`regionCoParts`, `outs` and
`cellOuts`), and refuses a reference with no output to compare or with a block whose
symbolic run fails between its calls (`hasOutsB`, `blocksRunCB`); `ownedCheckML` in
`regionLeakB` is the same comparison on traced runs, observing the result copy only (none
for a kernel whose outputs are cells) and requiring `blocksRunCB`, and on a calling body
`calleeSegB` compares the segments between calls. The printed body is
`frameTrim` of the first body of `printedLprog (regionPostFuse P0)` for the allocation `P0`
(`regionImage_split`): the output of allocation, lowering, frame expansion, the post-pass,
the back end `ownedLprog`, the compare reload and the removal of the saves of the
registers the body does not write. For a pair accepted by these checks,
`ownedCheckMC_sound` gives the simulation across all of these passes together. The theorems
of the passes after the allocation in the table above are stated on typed bodies, which read
an array through the name of the base operand of an access; the allocation reloads every
array base into `R14` before the access, so on the image of an allocated body, which the
gate compares, they hold through `PhysImgSem.virtImg_eq_typeBody_of_imgL_eq` for a pass that
commutes with the image: `deadWriteRet_virtImg` and `optimizeBasicBlocks_virtImg` are the
two passes stated between images. `frameTrim` has no theorem, and no theorem on the path of
`compileA` uses these theorems. The
reference side applies the fusion as `fuseMulHiRM`; for a typed body accepted by
`fuseOKL`, `fuseMulHi_lsemFuelMemF_pre` gives its run. The image routes
`ImageAddrRoute.routeB` and `ImageStraightCells.straightCellB`, which are not stages of
`compileA`, make the same comparison with one call of `ownedCheckMC`.

For a result of `compileA`, under the hypotheses listed for them above (constant time of
the translation or the level check `haxToNFCTBL`, termination of the source at one fuel,
`PubLabelsOK` and distinct layout names), `haxc_ct_proved_all` and `haxc_rc_proved_all`
(`Haxc.ComposeCTStraight`, `Haxc.RCInstance`) give constant time and the gate conclusion
of every decoding of the bytes. `compileA` compiles a structured program, and constant
time of the decoded program follows from constant time of the translation through the
region chain (`regionChain_bytes_ct`).

### Robust compilation of `haxc`

Robust compilation (`RobustCompilation ε`, CatCrypt-core `CatCryptCore.Crypto.RC`) states that
the real observation of the compiled code and the ideal observation of the source behind a
simulator are at distance `ε` in every context. The statements below instantiate it for
`haxc` in three forms.

- Per call. `haxc_rc_proved_all` (`Haxc/RCInstance.lean`) and its form
  `haxc_rc_proved_all_of_checkB` (`Haxc/HtermOfKinds.lean`), which replaces the termination
  hypothesis by a run of the kind checker, relate one call of the decoded program to one run
  of the source at distance `0`; the observation, the simulator `RCGate.simLeak` and the
  context are those described above. `haxc_rc_proved_all_perState` (`Haxc/RCPerStateFuel.lean`)
  states the same with the termination hypothesis taken for each entry state that has a
  source run, at a pair of fuels chosen for that state. For modules with linked functions,
  `HandlerRC` (`Haxc/RCHandlerInstance.lean`) states robust compilation over the class of
  handlers that meet the separation contracts of the linked functions
  (`RobustCompilationH`, `robustCompilationH_iff_sdist` in CatCrypt-core
  `CatCryptCore.Crypto.RCHandler`): at bound `ε + δ`, with `ε` the failure weight of the
  target interpretation and `δ` that of the source read-back. `haxc_rcH` (same module) gives,
  for a result of `compileA`, the decoding of the bytes, the conclusion of
  `haxc_rc_proved_all` and `HandlerRC`, with the handlers of the intermediate dialects
  instantiated at the handlers of the linked functions (`linkedHandlerJ`, `linkedHandlerC`,
  `Haxc/NFCallTreeR3Handlers.lean`); `HandlerRC.zero` is the case of bound `0`.
  `HandlerRC.of_runs` and `haxc_rcH_of_runs` (`Haxc/RCHandlerSourceRun.lean`) take a run of the
  source relation and give the bound `ε` of the target alone. The source oracles of the linked
  functions can also be keyed with a key drawn before the run (`HandlerRCKeyed`,
  `haxc_rcHKeyed` in `Haxc/RCHandlerKeyed.lean`), keyed with the key drawn at the first call
  (`HandlerRCLazy`, `haxc_rcHLazy` in `Haxc/RCHandlerLazyKey.lean`), or stateful (`HandlerRCSt`,
  `haxc_rcHSt` in `Haxc/RCHandlerStateful.lean`), where source and target handlers are coupled
  up to failure. A keyed oracle is the stateful oracle whose state is the key (`keyedSt`), and
  `haxc_rcHKeyed` is derived from `haxc_rcHSt` at it.
  `HandlerRC.toω` (`Haxc/CallTreeInterpSPFuelSource.lean`) removes the source fuel: the
  source interpretations along the diagonal of the fuels form a chain whose supremum
  `interpSrcω` is attained at some fuel, and `HandlerRCω` states robust compilation at
  `ε + srcDiv`, with `srcDiv` the divergence mass of the source.
- Reactive. `haxc_rrc_proved_all_of_checkB` (`Haxc/RCReactive.lean`) regards the compiled
  module (`haxcTgtSys`) and the source (`haxcSrcSys`) as reactive systems that answer one ABI
  call per event and keep the machine state between calls. The target system realizes the
  source system behind the per-call leakage simulator `haxcLeakSim` at distance `0`
  (`UCTransparent.RealizesSim`), for every environment that chooses the calls adaptively and
  every initial kept state. A context observes per call only the ABI view: whether the entry
  state is in the domain, the result `σ` reads back and the leakage trace; the memory of the
  kept state, including the stack residue, is outside the view. `haxc_rrc_one_call` states
  that one call of the two systems is the real and the ideal observation of
  `haxc_rc_proved_all_of_checkB`. For modules with stateless linked functions,
  `haxc_rrcH` (`Haxc/RCReactiveLinked.lean`) gives, from the conclusion of `haxc_rcH`,
  realization at `Z.input.rounds * ε` for every handler coupled with the meanings of the
  linked functions, where `ε` bounds the failure weight of the target interpretation;
  `haxc_rrcH_of_handlerRC` takes `HandlerRC` and the gate conclusion as hypotheses, and
  `haxc_rrcH_zero` is the form at `0`. For linked functions answered by a key drawn once per
  run, `haxc_rrcHKeyed` (`Haxc/RCReactiveLinkedState.lean`) gives the statement from
  `HandlerRCKeyed`, and the stateless form is its instance at the point oracle
  (`Haxc/RCReactiveLinkedDet.lean`); for stateful oracles whose state persists across
  activations, `haxc_rrcHSt` (`Haxc/RCReactiveLinkedStateful.lean`) gives it. These are robust-compilation statements at the ABI
  view; the source system is not an ideal functionality, and the simulator replaces only the
  leakage trace by one computed from public data.
- Oracle answers. `R3StatementFA` (`Haxc/NFProgCallTreeOracle.lean`) relates the source call
  tree of a module to the target trees of the calling body of `compileA` at an answer
  predicate `A` of the linked functions. At the meaning predicate `SemAns` it is
  `R3StatementFG` (`r3StatementFA_sem_iff`); at the typing predicate `TypedAns`, which
  admits every answer that decodes at the result type of the linked function, it is the
  statement at oracle contexts, and it implies `R3StatementFG`
  (`r3StatementFG_of_r3StatementFA_typed`). The module states `R3StatementFA` as an
  interface and proves the consequences above. `r3FA_of_shape_int`
  (`Haxc/NFCallTreeR3TypedAns.lean`) gives the conclusion of `R3StatementFA TypedAns` at the
  result of `compileA` from the shape of the module, and `r3FA_of_shape_linkedHandlers`
  (`Haxc/NFCallTreeR3Handlers.lean`) gives it at the handlers of the linked functions.
  `r3FA_of_shape_linked` (`Haxc/NFCallTreeR3Linked.lean`) gives the same with the event and
  call premises discharged by conditions on the module: the events need no condition, at linked
  kernels with word or array parameters and results (`r3FA_typedK`,
  `Haxc/NFProgCallTreeModuleKinds.lean`), and every inlined call meets its signature when no function of the module takes an integer
  parameter, every body translates and no translated body applies a builtin to an integer
  argument (`goodCall_of_bodies`, from `goodCallB` in `Haxc/NFCallTreeGoodBody.lean`). The
  three conditions are one Bool check `goodBodiesB` (`goodBodiesB_sound`,
  `r3FA_of_shape_goodBodies` in `Haxc/NFCallTreeGoodCheck.lean`). These statements are at
  the calling branch. `r3FA_callFreeK_all` (`Haxc/R3UPair.lean`) gives the conclusion at the
  call-free branch, with or without linked functions, and `r3FA_compileA`
  (`Haxc/NFCallTreeR3Universal.lean`) gives it at every result of `compileA` when the linked
  functions have distinct names, each is a `LinkedKernel`, and `goodBodiesB` holds.

### Reference semantics of prime-ir calls

The hax interpreter reads a prime-ir field call under the builtin table
`primeirBuiltins p` (`CatCrypt/Hax/PrimeirBuiltins.lean`), which interprets the heads
`mul`, `add`, `sub`, `neg`, `square`, `double` and `inv` on integer arguments modulo
`p`. The extraction emits bare method names, so an integer `mul`, `add` or `sub` and
the field operation of the same name share a head. The field route's theorem
`field_correct_auto` (`Haxc.FieldCorrect`) is stated against
`primeirBuiltins p`, which is the semantics of the source for a function whose
integer-typed calls with these names are field calls. The name table
`defaultFieldTable` (`CatCrypt/Hax/PrimeirNames.lean`) lists the qualified names
beside the bare ones.

## Ascent: correspondence from given code to a specification

Ascent takes existing code, extracted or shipped, and proves a correspondence from
its runs to a Lean function. A second, ordinary proof equates that function with the
handwritten specification. Ascent has two instances, which share one calculus in the
style of AutoCorres.

- In the ascent on extracted Rust (the library `HaxAscent`, which imports Lean, Std,
  Batteries, hax-lean and the refinement module `CatCryptCore.Refinement.Programs` of
  CatCrypt-core; judgement and generator in `HaxAscent/Ascent/`, index
  [CatCrypt/Hax/AGENTS.md](CatCrypt/Hax/AGENTS.md)), `FnCorres bi e entry G f` relates
  the `denote'` run of an `ImpExpr` literal under the builtin table `bi` to a shallow
  function `f`. The generator `Hax.Ascent.Gen.ascendFn` produces `f` and its
  correspondence with no hand-written loop specification. The entry point
  `hax_ascend Ns` runs the generator over a whole haxpipeT extraction and declares
  `Ns.HaxGen.f.gen`, `Ns.HaxGen.f.corres` and `Ns.HaxGen.f.corres_full` per function.
  `#hax_coverage Ns` reports per function. For one literal, the entry points are
  `ascend_reified` and `hax_corres`. A function generic over a trait is monomorphised at
  the extraction's instances (`Monomorphise.lean`, `fnCorres_monomorphise_iff`), and
  `hax_ascend` declares `Ns.HaxGen.f.corres_generic` for the generic literal.
- In the ascent on `LowCT`, x86 and RV64
  (`CatCrypt/Crypto/SecureCompilation/Ascent/`), the judgements `Corres`, `CorresJ` and
  `CorresR` relate a `LowCT` command, an x86 block or an RV64 block to a function on words,
  integers or field elements. `CorresIsa` is the same judgement at the instruction-set
  interpreter `Isa.lsemFuelMemF` (x86-64, AArch64, RV64); `corresIsa_x86_of_corresJ` and
  `corresIsa_arm_of_corresJ` transport a `CorresJ` result to it for blocks whose
  registers and memory do not depend on the flags. Its tactics are `ascend!`, `ascend_expr!`,
  `corres_solve_scalar`, `corres_sym`, `corres_sym_rv` and `mont_bound`.
  [ASCENT.md](ASCENT.md) is the guide, [ASCENT_REFERENCE.md](ASCENT_REFERENCE.md) the
  reference, and [CERTIFYING_THIRD_PARTY_CODE.md](CERTIFYING_THIRD_PARTY_CODE.md) the
  procedure for third-party machine code.
  [ASCENT_OVERVIEW_HIGHLEVEL.md](ASCENT_OVERVIEW_HIGHLEVEL.md) gives the design, its
  categorical form and its relation to verification-condition generation;
  [ASCENT_OVERVIEW_LEAN.md](ASCENT_OVERVIEW_LEAN.md) maps it to the declarations.

## Transfer: parametricity across representations

Transfer moves a proved statement across a registered relation between an abstract
value and its representation (`ZMod p` and limbs, `UScalar` and in-range `Int`, a
group and its bytes). The engine is the
[ParamTransfer](https://github.com/spitters/ParamTransfer) package (namespace
`Transfer`), a port of Trocq's graded parametricity with `Param (m n) A B`,
`Related enc a b` and `RelatedBinOp`. Its tactics are `param_transfer` and `#transfer`,
which transfer statements and terms; `param_solve` and `rcongr`, which prove a
`Related` goal by descent through registered squares; and `param_auto`, the
coordinating cascade. The README and the tactic guide of that package document them.

A guarded square has a side condition that constrains the abstract operands, such as
`b ≤ a` at `a - b`; a total square is a guarded square with guard `True`. The engine
registers guarded squares as `RelatedBinOpOn`, `RelatedUnOpOn` and `RelatedRelOn`
(ParamTransfer module `Transfer.Base.RelatedOn`). The tactic `param_guard` composes
them and discharges each guard with `transfer_guard_disch` or leaves it as a goal.

In this package, `CatCrypt/Crypto/Bridges/Transfer/HaxIntTransfer.lean` registers bounded
field models of hax integer limbs as ParamTransfer relations,
`CatCrypt/Crypto/Bridges/Transfer/CompilerRegistry.lean` registers the compiler's
preservation lemmas, and `VIR/ParamDescent.lean` and `VIR/ParamDialectTransport.lean`
certify dialect-lowering squares by `param_solve`.

## Choosing a technique

| Situation | Technique |
|---|---|
| New kernel or Rust code that the compiler emits | descent; the source is the specification |
| Extracted Rust function `f` against a handwritten specification | ascent on `ImpExpr` (`hax_ascend`), then equate the generated function with the specification |
| Existing machine code (hand-written, CryptOpt, s2n-bignum) | ascent on x86 |
| Specification and code differ in representation | transfer, after ascent or descent |
| A proved fact needed at another representation | transfer |

For an extracted function `f`, the procedure has four steps: extract with haxpipeT
(`--emit-certified`, or `--emit-classes` for trait-generic code), run
`hax_ascend Ns`, read `#hax_coverage Ns`, and prove `Ns.HaxGen.f.gen` equal to the
specification. The last step uses transfer where the specification is stated over
`ZMod p` or `Int` and the code over words. When the generator reports a function as
failed, the report names the construct, leaf or loop that needs a new rule. Passing
the same extraction through the hax front also yields the emitted bytes.

## Jasmin in the framework

Jasmin meets the framework in three ways.

1. **Linked kernels.** A kernel that the compiler links, such as a bignum loop, a symmetric
   primitive or an NTT, is machine code produced by `jasminc` or another generator. The
   ascent on x86 (`CorresJ`, `CorresIsa`; [Ascent](#ascent-correspondence-from-given-code-to-a-specification),
   [ASCENT.md](ASCENT.md), [CERTIFYING_THIRD_PARTY_CODE.md](CERTIFYING_THIRD_PARTY_CODE.md))
   proves the bytes of the kernel against its specification, over the x86-64 model of the
   compiler's back end.
2. **`compileA`.** The structured dialect `jasminDialect` (`Com jasminDialect`) is the IR of
   the compiler's own back end: `extChain` lowers an `NFProg` to it, the export lowers it to
   `Lprog`, and the encoder produces bytes. The descent theorems
   ([Descent](#descent-the-verified-compiler)) cover each of these steps. The
   `.jinc` importer ([JINC_IMPORT.md](JINC_IMPORT.md)) reads Jasmin source into
   `Com jasminDialect` for statements about that source; its partial evaluator has no
   simulation theorem.
3. **Security.** A protocol theorem is stated over spec-level games, and uses a kernel
   through its functional correctness: the ascent result of route 1, joined to the
   specification function by an ordinary proof. The security statement is about the
   specification.

The mirror of the Coq semantics of Jasmin (`JasminCoqSemMirror`, `VIR/ExecAdequacy.lean`,
`VIR/ComJasminBridgeProgram.lean`) is the reference semantics against which the `.jazz` text
printed from `Com jasminDialect` is compared.

## Composition of the techniques

The welds are in `CatCrypt/Crypto/SecureCompilation/Ascent/`:

- Over one `LowCT` command that reads no entry variable, `Ascent.legWeld` joins the
  descent refinement `RRefines spec c`, the ascent square `Corres SRwordNT P fa c` and the
  emit leg `rustToJasminCom_endToEnd_unconditional`. Its conclusion is that the emitted
  closed Jasmin program denotes the source step's output word.
- `CorresDescentX86.corres_of_refines_x86` turns a relational-compiler result
  `Refines spec frag` into a simulation of the compiled `ScalarTarget` x86 block under
  `xrun`: from a state reflecting the view, the result register holds slot `dst` of `spec`
  applied to the view, given `ComOK` and `ShiftAmtOK`; `CorresDescentRiscv.corres_of_refines_riscv`
  is the RV64 form, given `ComOK`.
- `Ascent.feSub_raw_source_to_bytes` states hax-lean's `pipeline_correct` for an
  `ImpExpr` whose output word is the constant `feSubSourceWord`, next to the `feSub`
  source tower, which ends at the Jasmin-dialect denotation of the closed kernel `feJcom`;
  the two parts are joined only through that constant, and no conjunct reaches bytes.
- The ascent on `ImpExpr` and the compiler's theorems for the machine code meet at a
  common Lean function: `fnCorres_enc_unique` (`HaxAscent/Ascent/FnCorresUnique.lean`)
  states that two correspondences of the same extracted body, entry and guard have equal
  encoded results at every argument satisfying the guard.
  [ASCENT_OVERVIEW_LEAN.md](ASCENT_OVERVIEW_LEAN.md) and
  [CERTIFYING_THIRD_PARTY_CODE.md](CERTIFYING_THIRD_PARTY_CODE.md#the-ascent-against-a-hax-reference)
  give the composition.

Transfer enters both other techniques as a proof step: descent certifies dialect
lowerings by `param_solve`, and an ascent result over words reaches a specification
over `ZMod p` through a registered relation.

Descent and ascent meet in one judgement, the refinement square of the
[refinement-wp](https://github.com/spitters/refinement-wp) package (`Refines`), whose double
categories are in CatCrypt-core ([`WRPDouble`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Refinement/WRPDouble.lean),
[`WRPRelSemantics`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Refinement/WRPRelSemantics.lean)).
[RefinementSquares.lean](CatCrypt/Crypto/SecureCompilation/RefinementSquares.lean) maps the
lax squares of the pass chains and of the ascent levels into refinement squares by
`WRPRelSemantics.relDouble`, which is full on squares (`WRPRelSemantics.relDouble_sq_iff`).
The soundness of a certified pass chain is vertical pasting of refinement squares
(`PassChain.Cert.refSq`, `PassChain.Cert.refSq_append`), and an ascent judgement gives the
square in which the code refines its specification (`CLevel.refSq_spec_of_corres`,
`JLevel.corresJ_iff_refSq_spec`, `MLevel.refSq_spec_of_corresM`). In
[RustMLevel.lean](HaxAscent/RustSemantics/RustMLevel.lean) the `Std.WP` interpretation of
`RustM` is exact (`RustMLevel.instWPMonadExact`), so `RustM` is a level of the double
category, and a square with a specification on top and a `RustM` program at the bottom is a
total-correctness triple (`RustMLevel.sq_iff_triple_guard`).

## Axioms of a theorem

[BUILDING.md](BUILDING.md#check-axioms) describes how to print the axioms on which a
theorem rests; `AxiomAudit.lean` collects the commands for the end-to-end theorems.
