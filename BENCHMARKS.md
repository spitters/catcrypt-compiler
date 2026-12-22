# Benchmarks

These rows are timed on one host, an AMD Ryzen 7 PRO 7840U (Zen 4), with the process pinned to one core. A
figure is the ratio of our time to the reference's, so a figure below 1 means our code is faster. Each kernel
comes from its producer: the field kernels from the field templates, the hash, ChaCha20 and Poly1305 kernels
from the hash templates, the multi-precision kernels from the descent of their Lean definitions. Where a kernel
has several fields or sizes, a cell gives the geometric mean of the ratios, then their range and the number of
rows. The field and multi-precision rows are one run of 101 samples (2026-12-20); the hash and ChaCha20 rows
are the median of three runs of the objects emitted on 2026-12-21. Except for the libjade arms, the harness
checks each object against the reference on test vectors before timing it. The harnesses are in the
development repository, which is not public, except the hash harness
([`bench/hash_linked_compare`](bench/hash_linked_compare)).

## Against verified implementations

| kernel | fiat-crypto through CompCert | CryptOpt | libjade | HACL\* | libcrux |
|---|---:|---:|---:|---:|---:|
| field add | 0.21 (0.18 to 0.24, 2) |  |  |  |  |
| field sub | 0.15 (0.14 to 0.16, 2) |  |  |  |  |
| field mul | 0.35 (0.32 to 0.39, 4) | 2.41 (2.12 to 2.76, 5) |  |  |  |
| field sqr | 0.36 (0.32 to 0.44, 4) | 2.50 (2.19 to 2.80, 4) |  |  |  |
| Poly1305 |  |  |  | 1.65 |  |
| SHA-256 compression |  |  | 1.25 | 1.87 |  |
| SHA-512 compression |  |  |  | 0.93 |  |
| ChaCha20 block |  |  | 2.72 | 1.19 |  |
| BLAKE2b compression |  |  |  | 0.98 | 0.58 |
| Keccak-f1600 |  |  | 1.27 | 0.59 |  |
| X25519 |  |  | 6.09 |  |  |

fiat-crypto's output is compiled with CompCert, so that both sides are verified down to machine code.
CryptOpt's figures are for its published assembly, checked against fiat-crypto's specification by CryptOpt's
equivalence checker and assembled with nasm. libjade's code is compiled by jasminc. Its arms time the
one-shot function on one block (SHA-256 of 55 bytes, SHA3-256 of 135 bytes, ChaCha20 of 64 bytes), so its
figure includes the padding, the absorb and squeeze or the XOR that our kernel does not do. Its X25519 figure
is the MULX variant; against its portable variant (ref5) the ratio is 4.56. The X25519 rows are the median
of 101 samples in each of two runs of
[`bench/x25519_libjade_compare`](bench/x25519_libjade_compare), which checks the three implementations against
each other on 200 random inputs. HACL\* is C
compiled with gcc 13.3 at `-O3 -march=native`, and libcrux's BLAKE2b is Rust compiled with rustc; neither
compiler is verified. Our field squaring calls the general multiplication, so the squaring figures overstate
the cost of a dedicated squaring.

s2n-bignum's kernels are not compared here: we re-verified them by ascent
([`s2nMontmulP384_correct_addr`](CatCrypt/Crypto/SecureCompilation/Ascent/Demos/S2nMontmulP384Addr.lean)), so
they link as kernels under this compiler's model.

## Against unverified implementations

| kernel | blst | OpenSSL | XKCP, 64-bit | XKCP, AVX2 | RustCrypto | libsodium | GMP |
|---|---:|---:|---:|---:|---:|---:|---:|
| field add | 3.11 (3.02 to 3.20, 2) | 2.65 |  |  |  |  |  |
| field sub | 2.17 (2.06 to 2.29, 2) | 2.20 |  |  |  |  |  |
| field mul | 2.66 (2.63 to 2.70, 2) | 1.85 (1.36 to 3.25, 4) |  |  |  |  |  |
| field sqr | 2.70 (2.64 to 2.76, 2) | 1.96 (1.52 to 4.08, 4) |  |  |  |  |  |
| Poly1305 |  |  |  |  |  | 1.98 |  |
| SHA-256 compression |  | 9.27 |  |  |  |  |  |
| SHA-512 compression |  | 1.41 |  |  |  |  |  |
| ChaCha20 block |  | 2.30 |  |  |  |  |  |
| BLAKE2b compression |  |  |  |  | 0.91 |  |  |
| Keccak-f1600 |  |  | 1.62 | 1.50 |  |  |  |
| X25519 |  |  |  |  |  | 5.45 |  |
| mpn_add_n |  |  |  |  |  |  | 5.16 (1.83 to 9.83, 32) |
| mpn_lshift |  |  |  |  |  |  | 4.43 (2.25 to 7.06, 4) |
| mpn_mul_1 |  |  |  |  |  |  | 3.75 (2.80 to 4.96, 8) |
| mpn_mul_basecase |  |  |  |  |  |  | 9.08 (8.61 to 9.26, 4) |
| mpn_rshift |  |  |  |  |  |  | 4.76 (3.00 to 7.06, 4) |
| mpn_sub_n |  |  |  |  |  |  | 8.13 (3.17 to 11.93, 16) |

OpenSSL's SHA-256 uses the SHA extensions of x86-64, which our compiler does not emit, and its ChaCha20 figure
is the vectorised stream function on one block.

## P-384 ECDSA and DHKEM

The compiler emits the call sequence of each operation as Rust ([`bench/p384_ecdsa_rust`](bench/p384_ecdsa_rust/README.md)).
The arithmetic below that sequence is linked: the AUCurves group law over the fiat-crypto Rust field or the
CryptOpt assembly field, or AWS s2n-bignum assembly. The figures are medians of whole operations in one process;
a reference's figure varies by about 3 % between runs. `PERF.md` beside the crate holds the method and the full
tables of an earlier run.

| operation | ours, arithmetic | ours | reference | reference figure | ratio |
|---|---|---:|---|---:|---:|
| ECDSA sign | fiat-crypto | 75.9 µs | RustCrypto `p384` | 475.9 µs | 0.16 |
| ECDSA verify | fiat-crypto | 427.9 µs | RustCrypto `p384` | 873.8 µs | 0.49 |
| ECDSA verify | CryptOpt | 315.4 µs | Graviola | 201.4 µs | 1.57 |
| ECDSA sign, nonce supplied | s2n-bignum | 23.9 µs | AWS-LC | 62.8 µs | 0.38 |
| ECDSA verify | s2n-bignum | 124.3 µs | AWS-LC | 141.4 µs | 0.88 |
| DHKEM encapsulation | s2n-bignum | 124.5 µs | AWS-LC, reconstructed | 143.2 µs | 0.87 |
| DHKEM decapsulation | s2n-bignum | 103.3 µs | AWS-LC, reconstructed | 104.2 µs | 0.99 |
