# Hash templates

The hash compressions and symmetric primitives of the compiler are templates in the sense of
[Fiat Cryptography](https://github.com/mit-plv/fiat-crypto): a Lean function from a parameter
record to a straight-line program of the Jasmin dialect, with one theorem for the value of the
program and one for its events, each over every parameter value. The programs have no branch and
no memory access at an index that depends on their inputs. The templates of prime fields, lattice
transforms, GHASH and extension towers are in [FIAT_TEMPLATES.md](../../../../FIAT_TEMPLATES.md).

## Templates

Each events theorem states that, at leakage parameters with no variable-time operation, the
program emits the same events at every two valuations of its inputs. The six hash functions of
[FIPS 180-4](https://doi.org/10.6028/NIST.FIPS.180-4) share one compression, parametric in the
word width, the round count, the rotation and shift amounts and the round constants; at every
parameter record the program returns the FIPS 180-4 compression of its chaining and message words
([`sha2CompressBody_value`](Sha2.lean), [`sha2CompressBody_events`](Sha2.lean)). BLAKE2b and
BLAKE2s share one compression, parametric in the word width, the round count, the rotation amounts,
the initialisation vector and the message permutation; the program returns the compression of
[RFC 7693](https://www.rfc-editor.org/rfc/rfc7693) §3.2 at its chaining, message and counter words
and finalisation flag ([`blake2CompressBody_value`](Blake2.lean),
[`blake2CompressBody_events`](Blake2.lean)). At an array of 25 lanes, lane `(x, y)` at index
`5y + x`, the Keccak program returns the lanes of Keccak-f[1600] of
[FIPS 202](https://doi.org/10.6028/NIST.FIPS.202) ([`keccakFBody_value`](Keccak.lean),
[`keccakFBody_events`](Keccak.lean)). The ChaCha20 program returns the block function of
[RFC 8439](https://www.rfc-editor.org/rfc/rfc8439) at its sixteen input words, whatever the output
array holds ([`chachaBlockBody_value`](ChaCha.lean), [`chachaBlockBody_events`](ChaCha.lean)).
The GF(2^128) program, Karatsuba over bit-serial carry-less products and two folds at the GCM
modulus, returns the low and high words of the product of its operands
([`gf128MulBody_value`](Gf128.lean), [`gf128MulBody_events`](Gf128.lean)).

AES is bitsliced on `w` blocks at once, one word per state bit and lane `j` of each word for
block `j`, as in E. Käsper and P. Schwabe ([CHES 2009](https://eprint.iacr.org/2009/129)), with
the depth-16 S-box circuit of J. Boyar and R. Peralta ([SEC 2012](https://eprint.iacr.org/2011/332)).
For every `w`, the AES-128 round returns in each lane the round of that lane's block under that
lane's round key ([`aesRoundBody_value`](AesBitslice.lean),
[`aesRoundBody_events`](AesBitslice.lean)). For every key length of `nk > 0` words with
`128 + 32 nk ≤ 2^64`, AES-128, AES-192 and AES-256 among them, the cipher of
[FIPS 197](https://doi.org/10.6028/NIST.FIPS.197-upd1) computes the key schedule on the key planes
and returns in each lane the encryption of that lane's block under that lane's key
([`aesEncBody_value`](AesCipher.lean), [`aesEncBody_events`](AesCipher.lean)), and the inverse
cipher the decryption ([`aesDecBody_value`](AesInvCipher.lean)).

SHA-256 of a message of any length ([`sha256Multi`](../../Primitives/HMACMulti.lean)) is the
serialisation of the Merkle–Damgård iteration of the template's compression at SHA-256, from its
initial hash value, over the blocks of the padded message ([`sha256Multi_eq_ref`](Sha256MultiRef.lean)).

## Linked kernels

The code of a linked function meets its contract ([`LinkedFn.Meets`](../X86Backend/LinkedFnContract.lean))
when its bytes decode to a block whose runs under the constant-time regime, from every state that
satisfies the precondition, halt, return in the result locations the meaning at the arguments the
layout reads, change no location outside the clobbered registers, the flags, the frame and the
result, and have equal leakage traces from states that agree on the stack pointer and the public
arguments. A linked kernel ([`LinkedKernel`](../Haxc/LinkedKernel.lean)) also has one of the two
call shapes of compiled code.

A template kernel has a decided check: the region back half compiles the program, and the layout,
the program and the decoded block pass the footprint, read-only and clobber checks. Where the check
holds, the code meets the contract of its record ([`TemplateKernelData.meets`](TemplateKernel.lean)),
and it is a linked kernel of the out shape when the parameters of the layout lie in general-purpose
registers and the destination is a parameter of the result's word count in the result register
([`TemplateKernelData.linked`](TemplateKernel.lean)). The code restores on every halting run the
System V callee-saved registers it writes ([`regionBack_restores`](TemplateKernelAbi.lean)), so the
same bytes are a linked kernel at the clobber set without them
([`TemplateKernelData.linked_abi`](TemplateKernelAbi.lean)). A result of the compilation at the frame
of the code is the result of the region back half and of its read-only check at the layout of that
frame and its red zone ([`frameCompile_spec`](TemplateKernel.lean)). A narrow-width template, on 8-,
16- or 32-bit words held zero extended in 64-bit slots, has as meaning its reference function on
arguments whose words lie below `2^w`, and its check adds the level check of the widened program;
where it holds, the same theorems hold ([`NarrowTemplateKernelData.meets`](NarrowKernel.lean),
[`NarrowTemplateKernelData.linked_abi`](NarrowKernel.lean)).

The SHA-512 compression ([`sha512Kernel_meets`](Sha2Linked.lean)), the BLAKE2b compression
([`blake2bKernel_meets`](Blake2Linked.lean)), Keccak-f[1600] ([`keccakF_linked`](KeccakLinked.lean))
and the GF(2^128) multiplication ([`gf128Kernel_meets`](Gf128Linked.lean)) are linked kernels on
64-bit words whose meaning is their template's reference function, with System V forms
([`keccakFKernelAbi_linked`](LinkedAbi.lean), [`gf128KernelAbi_linked`](Gf128Linked.lean)). The
SHA-256 compression, which serves SHA-224 as well, the ChaCha20 block and the BLAKE2s compression are
narrow-width linked kernels whose meaning is the reference function on arguments whose words lie
below `2^32` ([`sha256KernelAbi_linked`](Sha256Linked.lean),
[`chachaKernelAbi_linked`](ChaChaLinked.lean), [`blake2sKernelAbi_linked`](Blake2sLinked.lean)).
These theorems have no hypothesis: the check of each kernel is closed by `native_decide`, which puts
Lean's compiler in their [trusted base](../../../../README.md#trusted-base).

## Further reading

- [Curve template](../CurveTemplate/README.md): the X25519 ladder over a field record.
- [CORRECTNESS.md](../../../../CORRECTNESS.md): the techniques of the correctness proofs.
- [bench/hash_linked_compare](../../../../bench/hash_linked_compare/README.md) and
  [BENCHMARKS.md](../../../../BENCHMARKS.md): the objects of the linked kernels and their timings.
