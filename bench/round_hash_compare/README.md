# Round-hash template kernels against OpenSSL, HACL\*, BLAKE3 C, SipHash C and Rust peers

This directory compares six ELF objects written by `lake exe linked-kernel-emit` with
implementations of the same functions. `conform` is test evidence that each object agrees
with its peers on vectors and random inputs; it is not a proof.

## Arms

`ours` is the object called under the System V convention, through the wrappers of
`tramp.c` where the interface differs (message loads, 32-bit words in 64-bit slots,
composition). C peers and wrappers are compiled with `OPTFLAGS` (`-O3 -march=native`), Rust
peers with opt-level 3, LTO and `-C target-cpu=native`.

| kernel | arm | source and version | verified | vectorised or special instructions |
|---|---|---|---|---|
| SHA-1 compression | openssl | `SHA1_Transform`, system libcrypto (OpenSSL 3.0.13) | no | chosen at run time by libcrypto |
| SHA-1 compression | rustcrypto | `compress` of the `sha1` crate 0.10.7 | no | SHA extensions when the CPU has them |
| SHA-1 compression | hacl | `Hacl_Hash_SHA1_update_multi` on one block, HACL\* C from libcrux `sys/hacl/c` | yes (HACL\*) | no |
| BLAKE3 compression | c_portable, c_sse41, c_avx512 | `blake3_compress_xof_*`, C and assembly shipped in the `blake3` crate 1.8.7 | no | none, SSE4.1, AVX-512 |
| Ascon-p[12], Ascon-p[8] | ascon_core | `permute_12`, `permute_8` of the `ascon-core` crate 0.4.1 | no | no |
| SipHash-2-4, 64-byte message | reference_c | `siphash.c` of Aumasson and Bernstein (copy among the Jasmin compiler examples) | no | no |
| SipHash-2-4, 64-byte message | openssl | `SIPHASH` through `EVP_MAC`, system libcrypto; includes the key setup and the EVP layer | no | no |
| SipHash-2-4, 64-byte message | rust_std | `std::hash::SipHasher` | no | no |

## Comparability

- SHA-1 and BLAKE3: one compression per call on the same inputs. The BLAKE3 peers are the
  extended-output form, 64 bytes out, as is our kernel. Our arms convert between bytes and
  64-bit slots inside the timed loop.
- Ascon: one permutation per call. The peer adapter copies the five words into the crate's
  state and back.
- SipHash: no peer on this machine exports a single compression. The compression objects
  with 2 and 4 rounds are compared with a transcription of SipRound in `compare.c`, for
  conformance only. The timed arm composes them into SipHash-2-4: nine calls of the 2-round
  object (eight message words and the length word), then one call of the 4-round object at
  message word 0. The composition is C code of this directory, outside the kernels.
- No verified peer of BLAKE3, the Ascon permutation or SipHash is used; none was found on
  the machine the harness was written on.

## Running

The objects are read from `GEN` (default `bench/hash_linked_compare/gen`). Peer locations are
`LIBCRUX`, `BLAKE3_C` and `SIPHASH_REF_DIR`. The Rust peers are built offline from the local
cargo registry.

```
make -C bench/round_hash_compare conform
make -C bench/round_hash_compare run LABEL="..."
```

Timings are TSC ticks per call, two chained calls per loop step; `run` pins the process to
`CPU`, makes three runs and writes `results/summary.md`.
