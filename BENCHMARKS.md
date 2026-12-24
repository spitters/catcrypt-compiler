# Benchmarks

Kernels from parametric templates are competitive with the other parametric and portable methods. Our field arithmetic takes
about a fifth of the time of Fiat Cryptography compiled with CompCert, and our hash functions and lattice transforms take
0.6 to 2.8 times the time of portable C and Rust. Code tuned for one processor, by search or by hand, is faster; the
difference is largest against vector and dedicated instructions and, in the loops of multi-precision arithmetic, against
GMP. A program can use such code as a linked kernel once [ascent](ASCENT_OVERVIEW_HIGHLEVEL.md) proves it correct. We are
working on shorter times by both routes: a second carry chain in the field templates, 32-bit rotations in the hashes and
ciphers, and linked multi-precision loops.

A figure is our time divided by the reference's, so a figure below 1 means our code is faster. Where a row covers several
fields or lengths, a cell gives the geometric mean of the ratios, then their range and the number of ratios. The timings are
approximate: each comes from repeated calls on one pinned core of an AMD Ryzen 7 PRO 7840U (Zen 4), on kernels whose
outputs agree with those of the references on test vectors or random inputs.

## Techniques

### Templates

A template is a Lean function from parameters to a program, with one correctness theorem over all
parameters it admits ([FIAT_TEMPLATES.md](FIAT_TEMPLATES.md)). The program is straight-line code of the Jasmin dialect, an
SSA dialect with a Lean denotation. One proved back end turns it into bytes and checks each result
([`compileRegion_correct`](CatCrypt/Crypto/SecureCompilation/Haxc/RegionBackend.lean)).

| class | parameters | examples |
|---|---|---|
| prime fields | the modulus, in Montgomery form or of the form 2^k - c | base and scalar fields of the NIST, SEC, Edwards and pairing curves |
| extension and binary fields | the tower, or the reduction polynomial | quadratic extensions for pairings, GF(2^128) for GCM |
| lattice transforms | modulus, degree, number of layers and root of unity | number-theoretic transforms of ML-KEM and ML-DSA |
| hashes and ciphers | word size, round function and number of rounds | SHA-1, SHA-2, SHA-3, BLAKE2, BLAKE3, Ascon, SipHash, ChaCha20, Salsa20 |
| curve arithmetic | the field and the curve constants | point formulas, Montgomery ladder |

At the bytes, one theorem covers the field operations at every modulus
([`template_correct_bytes`](CatCrypt/Crypto/SecureCompilation/Haxc/FieldTemplateBytes.lean)) and one covers the round-based
hashes ([`RoundHash.kernelAbi_correct`](CatCrypt/Crypto/SecureCompilation/HashTemplate/RoundHashKernel.lean)). Their
hypothesis is that the back end accepts the program of the instance.

### Word programs

A word program is a loop over machine words written in Lean, with the length as an argument. The verified lowering takes it
to machine code. The [multi-precision kernels](CatCrypt/Crypto/SecureCompilation/X86Backend/MPN.md) are produced in this
way.

### Search with a verified checker

CryptOpt searches for a fast schedule of a field operation, and a verified checker
proves each result equivalent to its input. The search is untrusted and the outcome is verified. The same method in Lean is
[`searchIterate_runBlock`](CatCrypt/Crypto/Optimizer/RandomizedScheduleSearch.lean): every block that the search reaches is
equivalent to its input. Our timed kernels are compiled without a search.

### Linking proved code

Ascent decodes existing machine code and proves its meaning from its instructions. Two results concern code of the
references below: s2n-bignum's P-384 Montgomery multiplication, written by hand
([`s2nMontmulP384_correct_addr`](CatCrypt/Crypto/SecureCompilation/Ascent/Demos/S2nMontmulP384Addr.lean)), and
CryptOpt's Curve25519 multiplication, found by search
([`carryMul_correct_addr`](CatCrypt/Crypto/SecureCompilation/Ascent/CryptOptAddr.lean)). The first also meets the contract
under which a compiled program calls a kernel
([`montmulP384_linked`](CatCrypt/Crypto/SecureCompilation/Ascent/S2nMontmulP384Kernel.lean)). s2n-bignum's routine takes 90
cycles, and the multiplication from our template takes 218.

## Against verified implementations

The correctness proof of each reference in this table reaches its assembly. Fiat Cryptography uses templates with a verified
compiler, and CryptOpt uses search with a verified checker.

| kernel | fiat-crypto through CompCert | CryptOpt |
|---|---:|---:|
| base fields, multiplication | 0.22 (0.19 to 0.29, 6) | 1.69 (1.25 to 2.11, 5) |
| base fields, squaring | 0.22 (0.18 to 0.30, 6) | 1.57 (1.12 to 2.11, 4) |
| base fields, addition | 0.22 (0.16 to 0.30, 6) | |
| base fields, subtraction | 0.16 (0.12 to 0.21, 6) | |
| scalar fields, multiplication | 0.24 (0.22 to 0.27, 3) | |
| scalar fields, squaring | 0.21 (0.20 to 0.22, 3) | |
| scalar fields, addition | 0.26 (0.22 to 0.28, 3) | |
| scalar fields, subtraction | 0.19 (0.17 to 0.20, 3) | |

The base fields are those of P-224, P-256, P-384, secp256k1, SM2 and BN254, and for CryptOpt P-256, P-384, secp256k1,
BLS12-381 and, for multiplication, BN254. The scalar fields are those of P-256, P-384 and secp256k1. All are in Montgomery
form.

CompCert's C has neither a 128-bit type nor a high-multiply builtin, so fiat-crypto's code forms each product of two 64-bit
words from four 32-bit products. Compiled with gcc, which is not verified, the same multiplications give the ratios 0.62 to
1.07.

CryptOpt's code is shorter: its P-256 multiplication has 200 instructions and ours 391, and its P-384 multiplication has 474
and ours 1390. CryptOpt uses both carry chains of the processor and reads operands from memory in the multiplication
instruction; our code uses one chain and separate loads.

s2n-bignum's assembly is proved correct in HOL Light; our multiplication takes 1.40 to 2.43 times its time in the base
fields of P-256, P-384, secp256k1 and SM2.

## Against other implementations

The correctness of the assembly of these references is not proved, except where a section says so. HACL\* and libcrux are
verified at the level of their source; we compile them with gcc and rustc.

### Fields and curves

blst and OpenSSL are hand-written assembly; libsecp256k1 and arkworks are portable C and Rust.

| kernel | blst | OpenSSL | other |
|---|---:|---:|---:|
| base fields, multiplication | 2.06 (1.57 to 2.69, 2) | 1.61 | 1.15 (libsecp256k1) |
| base fields, squaring | 1.65 (1.53 to 1.77, 2) | 1.63 | 1.36 (libsecp256k1) |
| base fields, addition | 3.14 (3.10 to 3.17, 2) | 2.67 | |
| base fields, subtraction | 2.17 (2.05 to 2.29, 2) | 2.16 | |
| scalar fields, multiplication | | 1.55 | 0.95 (libsecp256k1) |
| scalar fields, squaring | | 1.66 | |
| quadratic extension, multiplication | | | 1.18 (arkworks) |
| quadratic extension, squaring | | | 1.05 (arkworks) |
| GF(2^128) multiplication | | 36 | 0.84 (portable C) |
| point doubling | | 6.28 | |

The blst rows are the base fields of BN254 and BLS12-381, the OpenSSL field and point rows are P-256, and the extension is
that of BN254. The libsecp256k1 rows of the base field use the template for 2^k - c. OpenSSL multiplies in GF(2^128) with
the carry-less multiplication instruction; our kernel uses word operations. The point doubling uses our group law in
Jacobian coordinates, with one compiled function per coordinate.

### Hashes and ciphers

HACL\*, RustCrypto and libcrux are portable C and Rust, libjade is hand-optimised Jasmin, and OpenSSL is hand-written
assembly. A row times one call of the compression function or permutation; for SipHash, a message of 64 bytes, and for
Poly1305, the whole code of a message of 1024 bytes.

| kernel | HACL\* | libjade | OpenSSL | other |
|---|---:|---:|---:|---:|
| SHA-1 | 1.03 | | 4.59 | 5.14 (RustCrypto) |
| SHA-256 | 1.87 | at least 1.25 | 9.81 | |
| SHA-512 | 0.95 | | 1.43 | |
| BLAKE2b | 0.97 | | | 1.04 (RustCrypto), 0.64 (libcrux) |
| BLAKE2s | 2.48 | | | 2.75 (RustCrypto) |
| BLAKE3 | | | | 2.62 (portable C), 3.39 (AVX-512) |
| Keccak-f1600 | 0.57 | at least 1.24 | | 1.60 (XKCP, 64-bit), 1.64 (XKCP, AVX2) |
| Ascon, 12 rounds | | | | 1.24 (RustCrypto) |
| Ascon, 8 rounds | | | | 1.23 (RustCrypto) |
| SipHash-2-4 | | | 0.54 | 1.47 (reference C), 1.54 (Rust) |
| ChaCha20 | 1.26 | at least 2.86 | 2.54 | |
| Salsa20 | 1.71 | | | 1.99 (libsodium) |
| HSalsa20 | | | | 2.27 (libsodium) |
| Poly1305 | 2.73 | 7.02 | | 5.79 (libsodium) |

OpenSSL's SHA-256 and RustCrypto's SHA-1 use the SHA instructions of x86-64. OpenSSL's ChaCha20 figure is the vectorised
stream function on one block. The libcrux arm calls the streaming interface, which copies each block into a buffer.

Our Poly1305 is the step on one block of 16 bytes, which contains the final reduction, called for each block from C. From
64 bytes to 16 KiB the ratio is 1.81 to 2.82 against HACL\*, 6.43 to 7.06 against libjade and 2.10 to 6.77 against
libsodium.

libjade's constant time is proved in EasyCrypt, and jasminc compiles its code. Its arms time the one-shot function on one
block (SHA-256 of 55 bytes, SHA3-256 of 135 bytes, ChaCha20 of 64 bytes). They include the padding, the absorb and squeeze
or the XOR, which our kernel does not do, so these three ratios are lower bounds.

### Lattice transforms

The number-theoretic transforms on 256 coefficients come from one template at two parameter records.

| kernel | PQClean |
|---|---:|
| ML-KEM, forward | 2.06 |
| ML-KEM, inverse | 1.00 |
| ML-DSA, forward | 2.74 |
| ML-DSA, inverse | 1.91 |

PQClean's portable C is compiled with gcc. Our kernel computes on one coefficient per 64-bit word; it takes 22 to 86 times
the time of the AVX2 transforms of mlkem-native and mldsa-native, which are proved in HOL Light, treat eight or sixteen
coefficients per instruction and keep them in an order suited to vector code.

### Multi-precision arithmetic

These kernels take the length as an argument, as do the references. GMP is hand-written assembly; s2n-bignum is
hand-written assembly proved correct in HOL Light.

| operation | GMP | s2n-bignum |
|---|---:|---:|
| addition and subtraction | 4.58 (4.13 to 4.85, 10) | 2.72 (2.06 to 3.65, 10) |
| multiply-accumulate by one word, adding or subtracting | 3.34 (3.15 to 3.56, 10) | 2.34 (1.94 to 2.59, 10) |
| bitwise and, or, exclusive or | 3.04 (2.67 to 3.48, 15) |  |
| shifts by less than a word | 7.44 (4.84 to 9.22, 10) | 1.84 (1.78 to 1.96, 10) |
| schoolbook product | 7.63 (7.38 to 8.14, 5) | 6.15 (5.80 to 6.38, 5) |
| three-way comparison in constant time | 15.50 (12.33 to 18.32, 5) | 15.96 (13.18 to 17.71, 5) |

The lengths are 8, 16, 32, 64 and 256 words of 64 bits. Each kernel has a theorem about its linked bytes that holds for every
length up to a bound on the address space, for example
[`mpn_add_n_u4F_linked_correct`](CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddU4FLinkedCorrect.lean),
[`mpn_addmul_1_u4F_linked_correct`](CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddmulU4FLinkedCorrect.lean),
[`mpn_shift_rt_direct_correct`](CatCrypt/Crypto/SecureCompilation/X86Backend/MpnShiftBytesDirect.lean) and
[`mpn_mul_basecase_am_linked_correct`](CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmLinkedCorrect.lean). Addition, subtraction and multiply-accumulate handle
four words per iteration, the other kernels one word, and all of them reload pointers and indices from the stack.

The figures for shifts and products are upper bounds: our call includes clearing the result words that the theorem requires to
be zero. In the comparison the operands differ in the lowest word only, because GMP stops at the first difference and ours
reads every word; s2n-bignum's function decides only whether the first operand is smaller.
