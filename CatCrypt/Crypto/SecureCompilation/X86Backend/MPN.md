# Multi-precision kernels

The x86-64 backend emits kernels for the operations of the `mpn` layer of
[GMP](https://gmplib.org/manual/Low_002dlevel-Functions): addition, multiplication, division,
comparison, bitwise operations and shifts of limb arrays. Each kernel below is a `LowCT` program
compiled by the verified front ([PIPELINE.md](../../../../PIPELINE.md)); limbs are 64-bit words, and
`value(x[0..n)) = Σ x[i] · 2^(64i)`.

## Kinds of statement

Each kind is shown at `mpn_add_n`. The denotation of the front-compiled program is the arithmetic
result: for a count `n` at most the array size `N` of the model and a carry seed in `{0, 1}`, the
program denotes the carry `c ≤ 1` of `value(a[0..n)) + value(b[0..n)) + seed`
([`addRtProg_val`](MpnAddSubFrontDenote.lean)).

The exported loop computes that carry on the linear machine semantics, for `1 ≤ n ≤ N`, a start
state that agrees with the arguments and the seed, a counter register distinct from the others, and
trips that run with the back edge taken on all but the last
([`add_emitted_machine_carry`](MpnAddSubLsemTie.lean)).

The bytes run on the x86-64 model. The linked object is a literal, the ELF wrapping of function
bytes that decode to a program of the model ([`addText_decode`](MpnAddSubShipped.lean)); from every
entry state with the arguments in `%rdi`, `%rsi`, `%rdx`, `%rcx`, the words of `rp` distinct, each
`rp[i]` disjoint from the later source words `ap[j]`, `bp[j]` (`j > i`), and all words disjoint from
the frame, that program halts with the limb-wise sum in `rp` and its carry in `%rax`
([`add_halts`](MpnAddBytesValue.lean)). The linked statement joins the two ends: the encoder's
object for the front-compiled program is the linked object, and from every entry state with `n` in
`%rcx` and a numeric layout (no array wraps the address space; `rp` starts at or below `ap` and `bp`
or above their words, so the kernel runs in place; the arrays avoid the 80 frame bytes below `%rsp`)
the model halts with `value(rp'[0..n)) + %rax · 2^(64n) = value(ap[0..n)) + value(bp[0..n))`, `%rax
≤ 1`, the registers restored and the memory outside the frame and `rp` kept
([`mpn_add_n_linked_correct`](MpnAddSubExportTerm.lean)). Subtraction has the same layout with 96
frame bytes and halts with `value(rp'[0..n)) + value(bp[0..n)) = value(ap[0..n)) + %rax · 2^(64n)`,
`%rax ≤ 1` ([`mpn_sub_n_linked_correct`](MpnAddSubExportTerm.lean)).

## Kernel families

Unrolled addition, subtraction and multiply-accumulate are one front program each with an unroll
factor `u`: a trip handles `u` limbs and the count register holds the number of blocks `k`
([`addUProg`](MpnAddSubUnrollFront.lean), [`addmulUProg`](MpnAddmulUnrollFront.lean)). Each program
is exported with its fused carry chain written as `mov`/`adc` pairs, or with the fused `adcx` chain
kept, whose carry-in is the live carry flag ([`addUFObj`](MpnFusedUnrollFront.lean)). Linked
statements cover the first form at `u = 1, 2` and the second at `u = 1, 2, 4`; for instance, with
`k` in `%rcx` and a layout of the `4k` words and the 144 frame bytes, the four-limb `adcx` form of
`add_n` halts with `value(rp'[0..4k)) + %rax · 2^(256k) = value(ap[0..4k)) + value(bp[0..4k))`
([`mpn_add_n_u4F_linked_correct`](MpnAddU4FLinkedCorrect.lean)).

Multiply-accumulate reads the count in `%rdx` and the multiplier `v` in `%rcx`. For `rp` and `up`
disjoint from each other and from the 208 frame bytes, `addmul_1` halts with `value(rp'[0..n)) +
%rax · 2^(64n) = value(rp[0..n)) + value(up[0..n)) · v`
([`mpn_addmul_1_u1_linked_correct`](MpnAddmulU1LinkedCorrect.lean)) and `submul_1` with
`value(rp'[0..n)) + value(up[0..n)) · v = value(rp[0..n)) + %rax · 2^(64n)`
([`mpn_submul_1_u1_linked_correct`](MpnSubmulU1LinkedCorrect.lean)); the unrolled forms state the
same over `u · k` limbs.

The bitwise kernels hold for every count `n < 2^64` under the separation of `add_halts`, so `rp` may
equal a source: the encoder's bytes for the front-compiled `mpn_and_n` decode to a program that
halts with `rp'[j] = ap[j] & bp[j]` for `j < n`
([`mpn_and_n_direct_correct`](MpnBinBytesDirect.lean)); `ior` and `xor` are its siblings. The
comparison `mpn_cmp_ct` scans all limbs: from an entry state with `rp[0] = 0`, `rp[0]` disjoint from
the source words and the source words and `rp[0]` disjoint from the frame, for every `n < 2^64`, it
halts with `rp'[0]` equal to `1`, `-1` or `0` as `value(ap[0..n))` is greater than, less than or
equal to `value(bp[0..n))` ([`mpn_cmp_ct_direct_correct`](MpnCmpBytesDirect.lean)). The funnel shift
`mpn_shift_rt` serves both directions: for `0 < sh < 64` in `%rcx`, `n` in `%rdx` with `n + 1 <
2^64`, `rp[0] < 2^sh`, the words of `rp[0..n]` distinct, each `rp[i]` disjoint from `up[j]` for `j ≥
i`, and all words disjoint from the frame, it halts with `value(rp'[0..n]) = value(up[0..n)) · 2^sh
+ rp[0]` ([`mpn_shift_rt_direct_correct`](MpnShiftBytesDirect.lean)).

The schoolbook product `mpn_mul_basecase_rt` is stated about the object the Lean runtime below
links, given as a literal: for `un` in `%rcx`, `vn` in `%r8`, a layout of the arrays and the frame,
and the `un + vn + 1` words of `rp` zero, it halts with `value(rp'[0..un+vn)) = value(up[0..un)) ·
value(vp[0..vn))` and `rp'[un+vn] = 0` ([`mpn_mul_basecase_rt_correct`](MpnMulBytesCorrect.lean)),
and for `un + vn` below the output array size of the model and a valuation that agrees with the
entry state its output words are the cells of the denotation of the front-compiled program
([`mpn_mul_basecase_rt_denote`](MpnMulBytesCorrect.lean)). The product as rows of
multiply-accumulate is one nested front program; the encoder's object for it has the same statement
with a 240-byte frame ([`mpn_mul_basecase_am_linked_correct`](MpnMulAmLinkedCorrect.lean)).

On the linear machine, with the loop hypotheses of addition, for a count below the output size and a
zero carry seed, the exported `mpn_mul_1` loop halts with `value(out[0..n]) = value(up[0..n)) · v`
([`mul1_emitted_machine_val_closed`](../VIR/JasminLsemMemArrTripMul1.lean)), and the constant-time
checker accepts its decoded bytes ([`mul1Node_bytesCT`](DecodedCTKernels.lean)). For a divisor `d`
with bit 63 set, `dinv = ⌊(2^128 - 1) / d⌋ - 2^64`, at least one limb, and the remainder cell zero
and above the top limb index, the exported `mpn_divrem_1` loop halts with the quotient limbs and the
remainder below `d` of the dividend
([`divrem_emitted_machine_val_closed`](../VIR/JasminLsemMemArrTripDivRem.lean),
[`divFold_val`](MpnDivRem1FrontEmit.lean)).

Division by a multi-limb divisor (Algorithm D of [Knuth, TAOCP vol. 2,
§4.3.1](https://www-cs-faculty.stanford.edu/~knuth/taocp.html)) and Montgomery multiplication are
nested loops; when the front compiles their two bodies, the program denotes the outer fold of the
inner fold of the bodies ([`kdProg_denote`](MpnDivQrFrontEmit.lean),
[`montProg_denote`](MpnMontMulCiosFrontEmit.lean)). The word model of Algorithm D gives `quotient ·
divisor + remainder = dividend` with `remainder < divisor`, for a nonzero divisor, a dividend window
below `divisor · 2^(64·qn)` and windows inside the array
([`kdFold_div_qr`](MpnDivQrFrontEmit.lean)). The word model of the CIOS method of [Koç, Acar and
Kaliski](https://doi.org/10.1109/40.502403) gives `2^(64·|a|) · value(t') = value(t) + value(a) ·
value(b) + M · value(N)` when each pass clears its low word and each carry fits
([`ciosFold_val`](MpnMontMulCiosWordModel.lean)).

Karatsuba multiplication of operands of equal length equals the schoolbook product at every
crossover ([`karaD_eq_mulBaseD`](MpnKaratsubaDenote.lean)). On the machine it is a driver of halting
runs of the decoded one-limb `add_n`, `sub_n` and `addmul_1` objects: for every crossover and size
`n`, from a state with the `2n + 2` result words zero and a layout of the operands and the frame
`recFrameA k n` (at least 208 bytes), it reaches the `2n` words of the schoolbook product, with the
registers restored and the memory outside the frame and the result kept
([`karaRunA_spec`](MpnKaratsubaRecAll.lean)). The four-limb Karatsuba kernel is a straight-line
schedule of calls to front-generated leaf kernels ([`kara4Schedule`](MpnKara4SchedFrontEmit.lean)),
and the one-level kernel on scalar words is front-generated
([`karaComOpt`](MpnKaratsubaFrontEmit.lean)).

## The Rust crate and the Lean runtime

The crate [`catcrypt-mpn`](../../../../crates/catcrypt-mpn/README.md) packages the objects of
`add_n`, `sub_n`, `and_n`, `ior_n`, `xor_n`, `shift_rt`, `cmp_ct` and `mul_basecase_rt` with safe
Rust wrappers and a C ABI over 32-bit and 64-bit digit arrays; its README gives each kernel's
contract and the trust boundary of the wrappers. [Lean with verified
mpn](https://github.com/spitters/lean4/tree/catcrypt-mpn-4.36.0) is Lean whose non-GMP runtime runs
bignum addition, subtraction, comparison, multiplication, bitwise operations and shifts on these
eight kernels.

## Further reading

- [HEADLINES.md](../../../../HEADLINES.md#emitted-loops): the theorems on emitted loops.
- [CORRECTNESS.md](../../../../CORRECTNESS.md): descent, the technique of these statements.
