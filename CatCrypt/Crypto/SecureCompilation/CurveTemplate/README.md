# Curve template

The X25519 Montgomery ladder of [RFC 7748](https://www.rfc-editor.org/rfc/rfc7748) as straight-line
kernels of the Jasmin dialect over a field record, the limb blocks through which field operations
are lowered, in the manner of the ladder of [Fiat Cryptography](https://github.com/mit-plv/fiat-crypto)
over its synthesised field operations. The kernels hold the ladder state `(u, x2, z2, x3, z3, t)` in
one array, and swap by a secret bit with word masks.

## The ladder over a field record

The value theorems of the kernels hold for every field record of `n` limbs with `6n < 2^64`, at an
encoding whose lowering squares the blocks of a predicate that holds of field addition,
subtraction, multiplication, squaring and constants. Over a prime field, the double-and-add of the
ladder at the constant `a24` is the x-only doubling and differential addition at `a24 + 1`
([`daddF_eq_xDouble_xDiffAdd`](MontLadder.lean)). The step kernel maps the encoding of a state and
a bit to the encoding of the ladder step ([`stepBody_value`](MontLadder.lean)). At an input whose
words from index 4 are the limbs of `u`, the loop kernel returns the encoding of the 255 ladder
steps from the initial state of `u` at the scalar bits read from words 0 to 3
([`ladderLoopBody_value`](MontLadder.lean)); for `i ≤ 254` the bit of step `i` is bit
`(254 - i) % 64` of word `(254 - i) / 64` ([`scalarBitAt_eq_testBit`](MontLadder.lean)). The
inversion chain of 254 squarings and 11 products computes `z2^(2^255 - 21)` and keeps `x2`
([`chainF_invChain`](MontLadder.lean)), which at a prime `p = 2^255 - 19` is `z2⁻¹`
([`pow_invExp_eq_inv`](MontLadder.lean)). The single X25519 kernel, ladder loop, chain and product,
returns the limbs of `x2 · z2^(2^255 - 21)` of the final ladder state
([`x25519Body_value`](MontLadder.lean)), and of `x2 · z2⁻¹` at the prime `2^255 - 19`
([`x25519Body_value_inv`](MontLadder.lean)).

## X25519 on bytes

At `p = 2^255 - 19` and the constant `121665`, when the scalar bits read are bits 254 to 0 of the
clamped secret key, the affine coordinate of the ladder from the decoded u-coordinate encodes to
the X25519 function of RFC 7748 ([`ladderOut_x25519_spec`](X25519Spec.lean),
[`Spec.x25519_spec`](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/KeyAgreement/X25519Spec.lean)). The byte kernel clamps the scalar, decodes and reduces the
u-coordinate, runs the ladder and the chain, and writes the 32 result bytes over the secret-key
array. At every record of four limbs that satisfies the hypotheses above and encodes an element as
the four canonical 64-bit limbs of its value, it maps the byte arrays of `sk` and `pk` to the
bytes of X25519 at `sk` and `pk` ([`x25519BytesBody_spec`](X25519BytesSpec.lean)); at the
Solinas record of `2^255 - 19` this holds without hypothesis ([`x25519KProg_spec`](X25519Linked.lean)).

Compiled by the region back half, the byte kernel is a linked kernel in the sense of the
[hash templates](../HashTemplate/README.md#linked-kernels): where the decided check
[`x25519KCICheck`](X25519Linked.lean) holds, its code meets the contract whose meaning is X25519
on arguments whose words lie below 256 ([`x25519Kernel_meets`](X25519Linked.lean),
[`x25519Kernel_linked`](X25519Linked.lean)), and so does its System V form, whose clobber set has
no callee-saved register ([`x25519KernelAbi_linked`](X25519Linked.lean)). Under the same check,
for two byte lists of length 32 with entries below 256, a concrete entry state satisfies the
resources of a call, and the layout reads the two lists there
([`x25519KernelAbi_entryAt`](X25519KernelEntry.lean)).
