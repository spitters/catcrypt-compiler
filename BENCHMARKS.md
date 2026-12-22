# Benchmarks

These rows are timed on one host, an AMD Ryzen 7 PRO 7840U (Zen 4), with the process pinned to one core. A
figure is the ratio of our time to the reference's, so a figure below 1 means our code is faster. Each kernel
comes from its producer: the field kernels from the field templates, the hash and ChaCha20 kernels from the
hash templates, the Poly1305 and multi-precision kernels from the descent of their Lean definitions. Where a
kernel has several fields or sizes, a cell gives the geometric mean of the ratios, then their range and the
number of rows. The field, mpn_add_n and mpn_sub_n rows are one run of 101 samples (2026-12-19); the Poly1305
and other multi-precision rows are of 2026-11-07; the hash and ChaCha20 rows are the median of three runs of
2026-12-21. Except for the libjade arms, the harness
checks each object against the reference on test vectors before timing it. The harnesses are in the
development repository, which is not public, except the hash harness
([`bench/hash_linked_compare`](bench/hash_linked_compare)).

## Against implementations verified down to the assembly

| kernel | fiat-crypto through CompCert | CryptOpt | libjade |
|---|---:|---:|---:|
| field add | 0.21 (0.18 to 0.24, 2) |  |  |
| field sub | 0.15 (0.14 to 0.16, 2) |  |  |
| field mul | 0.35 (0.32 to 0.39, 4) | 2.41 (2.12 to 2.76, 5) |  |
| field sqr | 0.36 (0.32 to 0.44, 4) | 2.50 (2.19 to 2.80, 4) |  |
| SHA-256 compression |  |  | at least 1.25 |
| ChaCha20 block |  |  | at least 2.72 |
| Keccak-f1600 |  |  | at least 1.27 |
| X25519 |  |  | 6.09 |

The correctness proof of each reference in this table reaches its assembly. fiat-crypto's output is compiled with
CompCert, whose C has neither a 128-bit type nor a high-multiply builtin, so each product of two 64-bit words
is formed from four 32-bit products; the same field multiplications compiled with gcc, which is not verified, give
the ratios 1.10 to 1.43. CryptOpt's figures are for its published assembly, checked against fiat-crypto's
specification by CryptOpt's equivalence checker and assembled with nasm. libjade's code is compiled by jasminc. Its
hash and ChaCha20 arms time the one-shot function on one block (SHA-256 of 55 bytes, SHA3-256 of 135 bytes,
ChaCha20 of 64 bytes), which includes the padding, the absorb and squeeze or the XOR that our kernel does not do,
so these three ratios are lower bounds. Its X25519 figure is the MULX variant; against its portable variant (ref5)
the ratio is 4.56. The X25519 rows are the median of 101 samples in each of two runs of
[`bench/x25519_libjade_compare`](bench/x25519_libjade_compare), which checks the three implementations against
each other on 200 random inputs. Our field squaring calls the general multiplication, so the squaring figures
overstate the cost of a dedicated squaring.

s2n-bignum's assembly is proved correct in HOL Light. On P-256, secp256k1 and P-384 our multiplication takes 2.83 to
3.16 times its time. We re-verified its P-384 Montgomery multiplication by ascent
([`s2nMontmulP384_correct_addr`](CatCrypt/Crypto/SecureCompilation/Ascent/Demos/S2nMontmulP384Addr.lean)).

## Against other implementations

| kernel | HACL\* | libcrux | blst | OpenSSL | XKCP, 64-bit | XKCP, AVX2 | RustCrypto | libsodium | GMP |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| field add |  |  | 3.11 (3.02 to 3.20, 2) | 2.65 |  |  |  |  |  |
| field sub |  |  | 2.17 (2.06 to 2.29, 2) | 2.20 |  |  |  |  |  |
| field mul |  |  | 2.66 (2.63 to 2.70, 2) | 1.85 (1.36 to 3.25, 4) |  |  |  |  |  |
| field sqr |  |  | 2.70 (2.64 to 2.76, 2) | 1.96 (1.52 to 4.08, 4) |  |  |  |  |  |
| Poly1305, 34 bytes | 1.65 |  |  |  |  |  |  | 1.98 |  |
| SHA-256 compression | 1.87 |  |  | 9.27 |  |  |  |  |  |
| SHA-512 compression | 0.93 |  |  | 1.41 |  |  |  |  |  |
| ChaCha20 block | 1.19 |  |  | 2.30 |  |  |  |  |  |
| BLAKE2b compression | 0.98 | 0.58 |  |  |  |  | 0.91 |  |  |
| Keccak-f1600 | 0.59 |  |  |  | 1.62 | 1.50 |  |  |  |
| X25519 |  |  |  |  |  |  |  | 5.45 |  |
| mpn_add_n |  |  |  |  |  |  |  |  | 6.16 (2.43 to 8.85, 8) |
| mpn_lshift |  |  |  |  |  |  |  |  | 4.43 (2.25 to 7.06, 4) |
| mpn_mul_1 |  |  |  |  |  |  |  |  | 4.32 (3.30 to 4.96, 4) |
| mpn_mul_basecase |  |  |  |  |  |  |  |  | 9.08 (8.61 to 9.26, 4) |
| mpn_rshift |  |  |  |  |  |  |  |  | 4.76 (3.00 to 7.06, 4) |
| mpn_sub_n |  |  |  |  |  |  |  |  | 7.46 (3.17 to 9.90, 8) |

HACL\* and libcrux are verified at the level of their source: HACL\* is C compiled with gcc 13.3
at `-O3 -march=native`, and libcrux's BLAKE2b is Rust compiled with rustc. The libcrux arm calls the streaming interface,
which copies each block into a buffer. The other references are not verified. OpenSSL's SHA-256 uses
the SHA extensions of x86-64, which our compiler does not emit, and its ChaCha20 figure is the vectorised stream
function on one block.
