# Benchmarks

These rows are timed on one host, an AMD Ryzen 7 PRO 7840U (Zen 4), with the process pinned to one core, on
2026-12-20. A figure is the ratio of our time to the reference's, so a figure below 1 means our code is faster.
Each row is one run of 101 samples, and the harness checks the object against the reference on test vectors
before timing it. Each kernel comes from its producer: the field kernels from the field templates,
Keccak-f1600 and Poly1305 from the hash templates, the multi-precision kernels from the descent of their Lean
definitions. Where a kernel has several fields or sizes, a cell gives the geometric mean of the ratios, their
range and the number of rows. The harnesses are in the development repository, which is not public.

## Against verified implementations

fiat-crypto's output is compiled with CompCert, so that both sides are verified down to machine code.
CryptOpt's figures are for its published assembly, checked against fiat-crypto's specification by
CryptOpt's equivalence checker and assembled with nasm; no C compiler is involved. Our field squaring calls
the general multiplication, so the squaring figures overstate the cost of a dedicated squaring.

| kernel | fiat-crypto through CompCert | CryptOpt | HACL\* |
|---|---:|---:|---:|
| field add | 0.21 (0.18 to 0.24, 2 rows) |  |  |
| field mul | 0.35 (0.32 to 0.39, 4 rows) | 2.41 (2.12 to 2.76, 5 rows) |  |
| field sqr | 0.36 (0.32 to 0.44, 4 rows) | 2.50 (2.19 to 2.80, 4 rows) |  |
| field sub | 0.15 (0.14 to 0.16, 2 rows) |  |  |
| keccak_f1600 |  |  | 0.59 |
| poly1305 |  |  | 1.65 |

s2n-bignum's kernels are not compared here: we re-verified them by ascent
([`s2nMontmulP384_correct_addr`](CatCrypt/Crypto/SecureCompilation/Ascent/Demos/S2nMontmulP384Addr.lean)), so
they link as kernels under this compiler's model.

## Against unverified implementations

| kernel | blst | OpenSSL | XKCP, 64-bit | XKCP, AVX2 | libsodium | GMP |
|---|---:|---:|---:|---:|---:|---:|
| field add | 3.11 (3.02 to 3.20, 2 rows) | 2.65 |  |  |  |  |
| field mul | 2.66 (2.63 to 2.70, 2 rows) | 1.85 (1.36 to 3.25, 4 rows) |  |  |  |  |
| field sqr | 2.70 (2.64 to 2.76, 2 rows) | 1.96 (1.52 to 4.08, 4 rows) |  |  |  |  |
| field sub | 2.17 (2.06 to 2.29, 2 rows) | 2.20 |  |  |  |  |
| keccak_f1600 |  |  | 1.67 | 1.54 |  |  |
| poly1305 |  |  |  |  | 1.98 |  |
| mpn_add_n |  |  |  |  |  | 5.16 (1.83 to 9.83, 32 rows) |
| mpn_lshift |  |  |  |  |  | 4.43 (2.25 to 7.06, 4 rows) |
| mpn_mul_1 |  |  |  |  |  | 3.75 (2.80 to 4.96, 8 rows) |
| mpn_mul_basecase |  |  |  |  |  | 9.08 (8.61 to 9.26, 4 rows) |
| mpn_rshift |  |  |  |  |  | 4.76 (3.00 to 7.06, 4 rows) |
| mpn_sub_n |  |  |  |  |  | 8.13 (3.17 to 11.93, 16 rows) |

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
