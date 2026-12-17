# The hax compiler `compileA`

`compileA` compiles a module, an entry function with the functions it may call and the linked
functions it calls, under an ABI layout to x86-64 bytes. The module comes from Rust through hax or
from a Lean function read by `reifyImp%`; [PIPELINE.md](../../../../PIPELINE.md) gives the stages
`haxToNF`, `extChain` and `compileRegion` with their checks. Kernels (bignum loops, symmetric
primitives, NTTs) are linked code called under a contract.

## Main theorems

Let the linked functions of a module have distinct names and each be a linked kernel. When
`compileA` returns bytes, they decode to a program, and every value of a source run from an entry
state satisfying `σ.Regions` is read back by the layout from a halting run of the program, at the
address machine or through its calls of the decoded linked kernels, with the entry stack register
and the entry memory outside the stack words and the pointer regions of the layout
([`haxc_correct_auto`](RegionLinkCall.lean)). Under the same hypotheses the program placed after an
arbitrary prefix and before an arbitrary suffix, with its targets raised by the length of the
prefix, halts through its calls in such a state ([`compileA_correct_at`](RegionLinkCall.lean)). Two
runs from entry states that satisfy `σ.Regions` and a precondition, agree on the public data and
have a source run have equal leakage traces, under constant time of the translation `haxToNF`,
termination of the source at one fuel, public labels that agree with the layout and distinct layout
names ([`haxc_ct_proved_all`](ComposeCTStraight.lean)); under the Boolean level check in place of
the first hypothesis, value correctness and constant time hold together as robust compilation
([`haxc_rc_proved_all`](RCInstance.lean)). [HEADLINES.md](../../../../HEADLINES.md#the-hax-compiler)
states the first, third and fourth in full, and the [main README](../../../../README.md) places them
in the compiler.

## Linked kernels

A linked kernel ([`LinkedKernel`](LinkedKernel.lean)) is a linked function whose result is no slice,
whose meaning returns values only on arguments of its parameter kinds, with parameter kinds that are
the kinds of the arguments of its layout, as many parameters as arguments of the layout, distinct
argument registers, a frame that fits with the return word below `2 ^ 64`, and a precondition that
holds at every call whose arguments the meaning is defined on; its code has one of two shapes
([`KernelShape`](LinkedKernel.lean)), scalars and read-only word arrays with a word result in a
register, or scalars and word arrays with a destination array as result, and its decoded code meets
the contract of its record under the constant-time regime
([`LinkedKernel.contract_code`](LinkedKernel.lean)).

A program compiled by `compileRegion` is packaged as a linked function by
[`LinkedFn.ofRegion`](RegionKernel.lean), at its name, typed parameters, result type, meaning,
clobbered registers, frame size and bytes, with the precondition and postcondition of the compiled
region, the hypothesis that the layout reads back the value of the meaning at every pair of states
that meet them, and a layout without public words. That function is a linked kernel when the program
has wide types and no narrow array result, its decoded bytes pass the keep check at the clobbered
registers and the frame, the source program is constant time at labels that agree with the public
data of the layout, the result registers are registers of the layout, and the facts of the record
that the bytes do not fix (a result that is no slice, kinds, arity, distinct argument registers, the
frame bound, the call-site precondition and the shape) hold
([`linkedKernel_ofRegion_of_compile`](RegionKernelCompiled.lean)). A module without linked
functions, pair tail or narrow words whose region front is a structured program, compiled by
`compileA`, is a linked kernel under the same facts
([`linkedKernel_of_compileA`](RegionKernelCompiled.lean)).

At a call of a linked function the gate checks the calling body against the table of the linked
functions ([`calleeBodyBT`](RegionGate.lean)). Its argument check holds exactly when the argument
registers of each function are the first registers of the System V sequence, in order
([`CalleeData.argsSysvB_iff`](RegionGate.lean)). The segment check
([`calleeSegB`](../X86Backend/CalleeSegCheck.lean)) validates the reference of a calling body
against its image segment by segment between the call sites, observing at a call the registers of
its word operands and reading an operand at an array position through the array. When it holds and
each array position it marks is an array argument of the callee, the callee at each site returns a
word or has its destination among the operands, and the validation of the cut programs is sound,
every halting run of the reference is matched by a halting run of the image from the same state that
agrees on the observed registers, the arrays and the word memory
([`calleeSegB_soundK`](../X86Backend/CalleeSegCheck.lean)).

Let the back half `regionBack` return bytes on a program with calls, let the decoded block of each
function of its callee table meet the specification of its kind, and let the procedure table agree
with the call environment of the source, give each callee the summary of its kind and give every
other procedure word arguments and a word result. From an entry state that satisfies `σ.Regions` and
holds the arguments of a source run that reaches a value, the bytes decode to a program that, placed
between an arbitrary prefix and suffix, halts through its calls with the stack register of the entry
state and its memory outside the stack words and the pointer regions of the layout
([`regionBack_linked_keep_at`](LinkKeep.lean)). When the program also passes the read-only check,
under which no store of the image writes the array of a read-only region and no call with an array
result has that array as destination, every byte of each pointer region other than that of an out
result keeps its value ([`regionBack_linked_keep_ro`](LinkKeepRO.lean)). When the first printed body
passes the restoration check ([`restoreCallB`](LinkRestoreRegs.lean)), which asks that the body save
each callee-saved register to its frame slot before any instruction writes it, that only the save
write the slot, that the linked calls lie strictly between the save and the restore and that no
instruction after the restore write the register, and when the frame range of the layout is at most
`2 ^ 64 - 8` bytes wide, every callee-saved register holds its entry value at the return
([`regionBack_linked_restore_regs_at`](LinkRestoreRegs.lean)).

The back half of `compileA` is `compileRegion` behind the read-only gate: on a program without a
call it is `compileRegion`, and on a program with a call it is `compileRegion` when the widened
program passes the read-only check and refuses otherwise
([`compileRegionRO_eq`](RegionROGate.lean)).

## Composition

For linked kernels with distinct names, a result of `compileA` gives a lax square of relations, the
decoded bytes on top and the source semantics of the module at the bottom: every source run of the
module is matched by a halting run of the decoded bytes, at the address machine or through the
calls, with the read-back of the value and the frame conjuncts of the main theorem
([`compileLinked_sq`](CompileSquaresLinked.lean)).

An extraction generic over a class of operations corresponds to a Lean function `f` under a table
that answers each operation by a field of an instance. Let the entry, whose spine has no lambda,
correspond to `f` under that table on a guard and call only names of a set of accepted names; let
the linked functions have distinct names, be linked kernels and return the value the table returns
at their names, and let the builtin table return it at every other accepted name. When `compileA`
returns bytes on the module of the entry and the linked functions without narrow words, under a
layout with distinct names, from every entry state that satisfies `σ.Regions` and whose canonical
environment binds the parameters to an argument `a` in the guard, the bytes decode to a program that
halts, at the address machine or through its calls, in a state from which the layout reads back the
encoding of `f a`; the proof pastes the ascent square of the correspondence below the compiler
square ([`leanFront_correct_deps`](LeanFrontDepsWeld.lean)).

## Locating a refusal

[`stagesReport`](LinkedStages.lean) evaluates the conjuncts of `compileA` on a module with linked
functions in the order and at the arguments at which `compileA` evaluates them, at the callee data
of the linked functions, and prints one line per conjunct with its value and its time in
milliseconds. It names each stage before evaluating it, so a stage that does not end is the last
line, and it stops at the first conjunct that is `false` or `none`. The functions of
[`RegionDiag`](RegionDiag.lean) return the first component of a check of the back half that is
`false`, such as the first refused component of the validation of register allocation
([`ownedWhy`](RegionDiag.lean)) or of the link check of the linked functions
([`calleeLinkWhy`](RegionDiag.lean)).

## Further reading

- [CORRECTNESS.md](../../../../CORRECTNESS.md#composition-of-the-techniques): descent, ascent and transfer, and their composition.
- [FIAT_TEMPLATES.md](../../../../FIAT_TEMPLATES.md): the templates that produce linked kernels.
- [NAVIGATION.md](../../../../NAVIGATION.md#the-hax-compiler): the modules of this directory by group.
- [BENCHMARKS.md](../../../../BENCHMARKS.md): timings of compiled code and linked kernels.
