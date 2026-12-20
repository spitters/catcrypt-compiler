# Benchmarks

These rows are timed on one host, an AMD Ryzen 7 PRO 7840U (Zen 4), with the process pinned to one core, on
2026-12-20. A ratio is ours over the reference, so a ratio below 1 means our code is faster. Each row is one run of
101 samples, and the harness checks the object against the reference on test vectors before timing it. The
harnesses are in the development repository, which is not public.

## Kernels

Each kernel comes from its producer: the field kernels from the field templates, Keccak-f1600 and Poly1305
from the hash templates, the multi-precision kernels from the descent of their Lean definitions. A row is
one field or size; the table gives the geometric mean of the ratios over the rows of a kernel and reference,
and their range. fiat-crypto appears with two C compilers: gcc, which is not verified, and CompCert, which
is; the comparison in which both sides are verified down to machine code is the CompCert one.

| kernel | reference | reference verified | rows | geometric mean of ratios | range |
|---|---|---|---:|---:|---|
| field add | blst | no | 2 | 3.11 | 3.02 to 3.20 |
| field add | fiat-bedrock2 | yes | 1 | 1.30 | 1.30 to 1.30 |
| field add | fiat-bedrock2-compcert | yes | 2 | 0.21 | 0.18 to 0.24 |
| field add | fiat-c | yes | 1 | 0.80 | 0.80 to 0.80 |
| field add | openssl | no | 1 | 2.65 | 2.65 to 2.65 |
| field add | s2n | yes | 1 | 2.69 | 2.69 to 2.69 |
| field mul | blst | no | 2 | 2.66 | 2.63 to 2.70 |
| field mul | cryptopt | no | 5 | 2.41 | 2.12 to 2.76 |
| field mul | fiat-bedrock2 | yes | 1 | 1.38 | 1.38 to 1.38 |
| field mul | fiat-bedrock2-compcert | yes | 4 | 0.35 | 0.32 to 0.39 |
| field mul | fiat-c | yes | 3 | 1.25 | 1.10 to 1.43 |
| field mul | openssl | no | 4 | 1.85 | 1.36 to 3.25 |
| field mul | s2n | yes | 3 | 3.01 | 2.83 to 3.16 |
| field sqr | blst | no | 2 | 2.70 | 2.64 to 2.76 |
| field sqr | cryptopt | no | 4 | 2.50 | 2.19 to 2.80 |
| field sqr | fiat-bedrock2 | yes | 1 | 1.32 | 1.32 to 1.32 |
| field sqr | fiat-bedrock2-compcert | yes | 4 | 0.36 | 0.32 to 0.44 |
| field sqr | fiat-c | yes | 3 | 1.29 | 1.09 to 1.43 |
| field sqr | openssl | no | 4 | 1.96 | 1.52 to 4.08 |
| field sqr | s2n | yes | 3 | 3.61 | 3.30 to 4.21 |
| field sub | blst | no | 2 | 2.17 | 2.06 to 2.29 |
| field sub | fiat-bedrock2 | yes | 1 | 1.02 | 1.02 to 1.02 |
| field sub | fiat-bedrock2-compcert | yes | 2 | 0.15 | 0.14 to 0.16 |
| field sub | fiat-c | yes | 1 | 1.03 | 1.03 to 1.03 |
| field sub | openssl | no | 1 | 2.20 | 2.20 to 2.20 |
| field sub | s2n | yes | 1 | 2.50 | 2.50 to 2.50 |
| keccak_f1600 | hacl | yes | 1 | 0.59 | 0.59 to 0.59 |
| keccak_f1600 | xkcp-avx2 | no | 1 | 1.54 | 1.54 to 1.54 |
| keccak_f1600 | xkcp-avx512 | no | 1 | 1.43 | 1.43 to 1.43 |
| keccak_f1600 | xkcp-opt64 | no | 1 | 1.67 | 1.67 to 1.67 |
| poly1305_mac | hacl | yes | 1 | 1.65 | 1.65 to 1.65 |
| poly1305_mac | libsodium | no | 1 | 1.98 | 1.98 to 1.98 |
| mpn_add_n | gmp | no | 32 | 5.16 | 1.83 to 9.83 |
| mpn_add_n | s2n | yes | 32 | 4.31 | 1.71 to 7.59 |
| mpn_lshift | gmp | no | 4 | 4.43 | 2.25 to 7.06 |
| mpn_mul_1 | gmp | no | 8 | 3.75 | 2.80 to 4.96 |
| mpn_mul_basecase | gmp | no | 4 | 9.08 | 8.61 to 9.26 |
| mpn_rshift | gmp | no | 4 | 4.76 | 3.00 to 7.06 |
| mpn_sub_n | gmp | no | 16 | 8.13 | 3.17 to 11.93 |
| mpn_sub_n | s2n | yes | 16 | 6.12 | 2.71 to 9.11 |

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

## Comparison with `jasminc`

`jasminOfA` prints the program `compileA` compiles, and `jasminOfA_same_program` states that the two come from
one structured program. Three modules in the tree have such a text and a layout.

| program | `compileA` | `jasminc` | ratio |
|---|---:|---:|---:|
| `maj` | 7.22 ticks | 6.70 ticks | 1.08 |
| `fri_fold_fixed_bb` | 868 bytes | register allocation refused | none |
| `mpn_mul_1` | declined under its layout | not compared | none |

The `maj` figures are the median of three runs. `compileA` saves every callee-saved register on entry; the
`jasminc` code saves none.
