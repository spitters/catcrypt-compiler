# MPN-FAST-2 report (checkpoint)

The basecase product on the `addmul_1` position, in linked-bytes form without `adcOfFused`;
Karatsuba at machine level at every size; run 1's kernels without `adcOfFused`. Base:
catcrypt-compiler `work/mpn-fast-2-base` 8f191319 (compiler master 655f5cdf with run 1's modules,
the ExportTerm modules in the front call-site baseline, VeriHax's B2a 43d9c6d6); branch
`work/mpn-fast-2` on the remote `work`. Lean v4.36.0. Module paths are relative to
`CatCrypt/Crypto/SecureCompilation/X86Backend/`. Start 2026-12-01 09:39:33Z.

## Summary

* **Task 1 — done.** `MpnMulAmFront.amRowsLprog` is GMP's row schedule as one front program: the
  carry-selecting nested route over the bodies of `MpnMulBasecaseCSFront.bcProgC` (an outer
  runtime loop over the rows of `vp`; an inner runtime loop of `un + 1` positions, each the
  one-limb `addmul_1` position of run 1 — chain A `s1 := lo + cy`, chain B
  `s2 := s1 + rp[jd + t]`, carry limb `hi + kA + kB` — with the carry limb in the scratch cell
  `rp[un + vn]` and a masked flush trip), exported with the `mulx` and chain fusions and
  **without `adcOfFused`**. The object (1272 B, SHA-256 `0f004c29…`) has a theorem in the form
  of `mpn_mul_basecase_rt_correct` for every `un`, `vn` (`mpn_mul_basecase_am_correct`), and the
  front's object is proved equal to it (`amRowsObj_eq`; together
  `mpn_mul_basecase_am_linked_correct`).
* **Task 2 — the measurement.** Run 1's report contains task 4 (per kernel and limb count,
  MPN-CHAIN, GMP, Karatsuba's crossover). This run measured the new basecase object and the
  kernels without `adcOfFused` with the MPN-BENCH method: 0 mismatches everywhere. The basecase
  program is 7.1–7.7× GMP `mpn_mul_basecase` from 64 limbs (MPN-CHAIN 10.5–11.7×, the row
  driver over the u1 `addmul_1` 3.5–3.9×).
* **Task 3 — run 1's "Remaining", in order.**
  1. The basecase as one front program with a theorem in the form of
     `mpn_mul_basecase_rt_correct`: done (task 1).
  2. The machine proof of the one-program carry-select basecase: done (task 1 is that program
     without the `ADC` rewrite).
  3. Karatsuba at odd sizes above the crossover: **done**
     (`MpnKaratsubaRecAll.karaRunA_spec`, every size, every crossover).
  4. Linked bytes for the drivers by calls: sized, does not fit (ATTEMPTS).
  5. One u2 object for odd counts: sized, does not fit (ATTEMPTS).
  6. Drop `adcOfFused`: **done** for the four kernels at u = 1 (every limb count) and u = 2
     (every block count): eight linked theorems over the objects without the rewrite.
  7. u = 4 linked theorems: not started at this checkpoint.
* **Finding.** Without `adcOfFused` the encoder accepts `add_n`, `sub_n` and `addmul_1` at
  eight limbs per trip (the rewrite had blocked `u = 8`); `submul_1` at u = 8 is still refused.
* **Axioms.** Every main theorem: `propext`, `Classical.choice`, `Quot.sound`.

## Setup

* `cloud-setup-dev.sh` (dev cache `dev-2026-11-24-l436`; the core package release for the
  checkout's manifest was missing, the setup took the package release `ccf58a0fab36`) with
  `CATCRYPT_PRUNE_TARGETS` naming the run-1 linked and frame modules, `MpnMulBytesCorrect`,
  `MpnMulBasecaseCSFront`, `CalleeSig`, `LinkedFnCallee`, `ImageAddrCallOut`. 4017 modules
  unpacked in 516 s. catcrypt-compiler stayed at 8f19131 (a descendant of the snapshot).
* First build (`MpnMulAmFront`): 126 modules rebuilt in 3.5 min, no Mathlib module compiled.
* The language server (`lean-query.py`) worked throughout; the pre-commit hook was installed by
  the setup.
* Heads: catcrypt-compiler base 8f191319 (as expected); `work/mpn-fast` 6a05b550 (as expected).

## Task 1: the basecase on the `addmul_1` position, linked

### Construction

* `MpnMulAmFront.amRowsLprog`: `bcProgC` exported by `ComL.toLprogPhysAbi` (the five-argument
  ABI `rp, up, vp, un, vn`), `FuseMulHi.fuseMulHiLprog` and `AdxChainFuse.fuseAdxChain`; no
  `adcOfFused`. `#guard amRowsObj.isSome`.
* `MpnMulAmShipped`: the object and the text as literals (`amObj_eq`, `amText_decode` by
  `kernel_rfl`). The decoded program has 147 instructions: prologue 25, `je 139`, outer head 7
  (run 1's `mulOHead`), `je 129`, inner trip 94, `jne 34`, outer tail 9, `jne 26`, epilogue 7,
  `ret`. The skeleton is that of `MpnMulShipped.mulDec`; the frame is 112 bytes (128 there), the
  row index lives in the frame word `0` (`%rax` there), and the trip has two chains, each
  `bt $0` (carry flag `0`), `adcx` of the summands, `adcx` of two zero words for the carry-out.
* `MpnMulAmTrip`: the trip as six segments; the flush mask is `MpnMulTrip.tS1` unchanged.
  `adcx_pair`: the seeded pair gives `x + y` and `bSltu (x + y) x`, so the trip computes the
  front's `mulAddLimb`.
* `MpnMulAmBytesValue`: the invariant `MulMem` (with the row-index word), `mul_trip` (one trip is
  `bcStep`), `inner_loop` (`bcRow`), `outer_loop` (`bcFold`, the row index stepped in memory),
  `pre_run`, `post_run`, `mul_halts`; the structure of `MpnMulBytesValue`.
* `MpnMulAmBytesCorrect`: the product from `MpnMulFoldHand.bcFold_val_zero_hand` (no
  `bv_decide`), `MulLayout` with the 240 frame bytes below the entry `%rsp`, `mulSep_of_layout`.
* `MpnMulAmExportTerm`: the front's object is the literal object, by run 1's staged route: the
  nested front split at its two compiled bodies (`bcProgC_eq`, the bodies' `isSome` by
  `kernel_rfl`), `lfundefPhysAbiOfVirt` copied as `physAbiOfCanon` with the canonical body as an
  input (`lfundefPhysAbiOfVirt_eq_ofCanon`, `rfl`), the alias map by `arrChainAlias_eq_foldl`
  over the literal split at its two stores (the rest checked store-free by the kernel), the
  canonicalisation through the map-free renaming `canonG` (no `simp` over the 80-instruction
  literal), the physical body, fusion, encodability and bytes by `kernel_rfl`. About 18 s.
* `MpnMulAmLinkedCorrect`: the combined theorem.

### Theorems

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmLinkedCorrect.lean:55`

```lean
theorem mpn_mul_basecase_am_linked_correct :
    MpnMulAmFront.amRowsObj = some amObj
    ∧ amObj = ElfObject.buildElfObjectMulti [{ name := "mpn_mul_basecase_am", text := amText }]
    ∧ decodeLprog amText = some amDec
    ∧ ∀ (s0 : AState) (un vn : Nat),
      s0.regs "%rcx" = BitVec.ofNat 64 un → s0.regs "%r8" = BitVec.ofNat 64 vn →
      MulLayout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") un vn →
      (∀ i, i ≤ un + vn → wordsOf s0.mem (s0.regs "%rdi") i = 0) →
      ∃ s', Halts aMachine amDec 0 s0 s'
        ∧ bignumVal ((List.range (un + vn)).map (wordsOf s'.mem (s0.regs "%rdi")))
            = bignumVal ((List.range un).map (wordsOf s0.mem (s0.regs "%rsi")))
              * bignumVal ((List.range vn).map (wordsOf s0.mem (s0.regs "%rdx")))
        ∧ wordsOf s'.mem (s0.regs "%rdi") (un + vn) = 0
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (un + vn + 1) s0.mem s'.mem := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmBytesCorrect.lean:189`

```lean
theorem mpn_mul_basecase_am_correct :
    amObj = ElfObject.buildElfObjectMulti [{ name := "mpn_mul_basecase_am", text := amText }]
    ∧ decodeLprog amText = some amDec
    ∧ ∀ (s0 : AState) (un vn : Nat),
      s0.regs "%rcx" = BitVec.ofNat 64 un → s0.regs "%r8" = BitVec.ofNat 64 vn →
      MulLayout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") un vn →
      (∀ i, i ≤ un + vn → wordsOf s0.mem (s0.regs "%rdi") i = 0) →
      ∃ s', Halts aMachine amDec 0 s0 s'
        ∧ bignumVal ((List.range (un + vn)).map (wordsOf s'.mem (s0.regs "%rdi")))
            = bignumVal ((List.range un).map (wordsOf s0.mem (s0.regs "%rsi")))
              * bignumVal ((List.range vn).map (wordsOf s0.mem (s0.regs "%rdx")))
        ∧ wordsOf s'.mem (s0.regs "%rdi") (un + vn) = 0
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (un + vn + 1) s0.mem s'.mem := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmExportTerm.lean:847`

```lean
theorem amRowsObj_eq : MpnMulAmFront.amRowsObj = some MpnMulAmShipped.amObj := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmBytesValue.lean:692`

```lean
theorem mul_halts (s0 : AState) (un vn : Nat)
    (hrcx : s0.regs "%rcx" = BitVec.ofNat 64 un) (hr8 : s0.regs "%r8" = BitVec.ofNat 64 vn)
    (hS : MulSep (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx")
      un vn) :
    ∃ s', Halts aMachine amDec 0 s0 s'
      ∧ (∀ i, i ≤ un + vn → wordsOf s'.mem (s0.regs "%rdi") i
          = memGetDyn (bcFold (arr un (wordsOf s0.mem (s0.regs "%rsi")))
              (arr vn (wordsOf s0.mem (s0.regs "%rdx"))) un (un + vn) vn
              (arr (un + vn + 1) (wordsOf s0.mem (s0.regs "%rdi")))) i)
      ∧ s'.regs "%rsp" = s0.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
      ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (un + vn + 1) s0.mem s'.mem := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmTrip.lean:129`

```lean
theorem adcx_pair (x y : BitVec 64) :
    (x86_ADCX x y false).2 = x + y
    ∧ (x86_ADCX 0#64 0#64 ((x86_ADCX x y false).1.getD false)).2 = bSltu (x + y) x := …
```


## Task 2: measurement

Harness `bench/mpn_fast_compare/ambasebench.c` (objects from `emit_am.lean`; SHA-256 of the
shipped literals: `0f004c29` basecase, `cbbf4c9f` u1 `addmul_1`, `354d68ce` u2). Method of
MPN-BENCH: outputs compared with `__gmpn_mul` on 10 inputs (random and all ones) with the scratch
word checked zero, minimum over 7 trials of a ~2 ms batch; clang-18 -O2, GMP 6.3.0 of the Lean
release, Intel Xeon 2.1 GHz (4 vCPU, shared; ±20%). 0 mismatches in every row. ns per call, in
parentheses the ratio to GMP `mpn_mul_basecase`; `rows-uK` is run 1's row driver over the `K`-limb
`addmul_1` object in C glue (`rp` zeroed in the timing), `chain_basecase` MPN-CHAIN's
`mpn_mul_basecase_rt`.

| un × vn | gmp_basecase | chain_basecase | am_basecase | rows-u1 | rows-u2 | rows-u4 |
|---|---|---|---|---|---|---|
| 1 × 1 | 6.2 | 33.7 (5.48) | 27.5 (4.47) | 15.3 (2.48) | 14.5 (2.35) | 14.3 (2.33) |
| 2 × 2 | 10.9 | 80.0 (7.31) | 61.4 (5.62) | 20.8 (1.91) | 20.1 (1.84) | 34.1 (3.11) |
| 4 × 4 | 18.0 | 174.0 (9.64) | 120.9 (6.70) | 59.1 (3.27) | 56.0 (3.10) | 56.0 (3.10) |
| 8 × 8 | 53.7 | 621.0 (11.56) | 415.4 (7.73) | 201.0 (3.74) | 184.6 (3.44) | 174.8 (3.25) |
| 16 × 16 | 180.6 | 2330.2 (12.90) | 1575.4 (8.72) | 769.3 (4.26) | 701.3 (3.88) | 647.4 (3.58) |
| 32 × 32 | 724.1 | 8894.6 (12.28) | 6056.4 (8.36) | 3001.7 (4.15) | 2945.7 (4.07) | 2550.3 (3.52) |
| 64 × 64 | 2976.9 | 34732.2 (11.67) | 23623.5 (7.94) | 11708.9 (3.93) | 11254.6 (3.78) | 10114.9 (3.40) |
| 128 × 128 | 12441.9 | 139369.1 (11.20) | 95429.1 (7.67) | 46622.2 (3.75) | 43713.3 (3.51) | 38352.9 (3.08) |
| 256 × 256 | 51082.1 | 567703.8 (11.11) | 381382.2 (7.47) | 297500.9 (5.82) | 245668.1 (4.81) | 253354.7 (4.96) |
| 512 × 512 | 284434.6 | 2217726.0 (7.80) | 1474261.5 (5.18) | 743275.8 (2.61) | 658705.0 (2.32) | 601775.0 (2.12) |
| 1024 × 1024 | 841216.2 | 8837561.0 (10.51) | 5944971.0 (7.07) | 2954899.0 (3.51) | 2614190.0 (3.11) | 2377289.0 (2.83) |
| 2048 × 2048 | 3366140.0 | 35226049.0 (10.46) | 24489967.0 (7.28) | 12955381.0 (3.85) | 10501551.0 (3.12) | 9523926.0 (2.83) |

| un × vn | gmp_basecase | chain_basecase | am_basecase | rows-u1 | rows-u2 | rows-u4 |
|---|---|---|---|---|---|---|
| 3 × 1 | 6.2 | 40.2 (6.46) | 29.2 (4.70) | 14.8 (2.37) | 14.9 (2.40) | 14.9 (2.40) |
| 7 × 5 | 31.6 | 397.7 (12.56) | 259.0 (8.18) | 133.3 (4.21) | 114.5 (3.62) | 117.6 (3.72) |
| 13 × 2 | 17.8 | 241.3 (13.59) | 181.1 (10.20) | 82.7 (4.66) | 81.9 (4.61) | 80.5 (4.53) |
| 33 × 17 | 468.3 | 5024.0 (10.73) | 3282.3 (7.01) | 1632.9 (3.49) | 1579.3 (3.37) | 1714.8 (3.66) |
| 100 × 3 | 215.7 | 2601.6 (12.06) | 1763.3 (8.17) | 892.5 (4.14) | 832.8 (3.86) | 692.8 (3.21) |
| 257 × 129 | 25668.5 | 278111.4 (10.83) | 188132.0 (7.33) | 91791.0 (3.58) | 94271.7 (3.67) | 94797.4 (3.69) |
| 1000 × 31 | 24566.6 | 261734.0 (10.65) | 187056.6 (7.61) | 159201.4 (6.48) | 147886.8 (6.02) | 135304.6 (5.51) |

The one-program basecase is about 1.45× faster than MPN-CHAIN's and about 2× slower than the row
driver over the u1 `addmul_1` object: the carry limb goes through the scratch cell `rp[un + vn]`
on every position (the nested route threads one memref accumulator) and every row has a flush
trip.

**Run 1's kernels with `adcOfFused` (`adc`) and without (`adcx`)** (`fusedbench.c`, objects from
`emit.lean` and `emit_fused.lean`, the latter's symbols renamed by `objcopy`; 0 mismatches in 155
rows; `wip/MPN-FAST-2/fused-run1.tsv`):

**add_n** (ns per call; ratio to GMP in parentheses)

| n | gmp | u1 adc | u1 adcx | u2 adc | u2 adcx | u4 adc | u4 adcx | u8 adcx |
|---|---|---|---|---|---|---|---|---|
| 8 | 6.2 | 16.4 (2.63) | 16.4 (2.63) | 12.8 (2.04) | 12.4 (1.99) | 14.2 (2.27) | 14.2 (2.28) | 16.3 (2.61) |
| 32 | 11.6 | 54.4 (4.68) | 52.6 (4.53) | 40.0 (3.44) | 39.9 (3.43) | 48.8 (4.20) | 51.5 (4.43) | 54.9 (4.72) |
| 128 | 43.3 | 206.4 (4.76) | 206.1 (4.76) | 149.0 (3.44) | 149.3 (3.44) | 224.2 (5.17) | 199.7 (4.61) | 212.0 (4.89) |
| 512 | 177.1 | 822.2 (4.64) | 818.1 (4.62) | 593.0 (3.35) | 593.7 (3.35) | 704.5 (3.98) | 645.8 (3.65) | 776.5 (4.38) |
| 2048 | 727.7 | 3252.5 (4.47) | 3260.6 (4.48) | 2376.5 (3.27) | 2353.6 (3.23) | 2526.0 (3.47) | 2418.1 (3.32) | 3091.6 (4.25) |

**sub_n** (ns per call; ratio to GMP in parentheses)

| n | gmp | u1 adc | u1 adcx | u2 adc | u2 adcx | u4 adc | u4 adcx | u8 adcx |
|---|---|---|---|---|---|---|---|---|
| 8 | 9.3 | 21.5 (2.32) | 21.7 (2.34) | 16.7 (1.80) | 16.7 (1.80) | 16.1 (1.74) | 16.0 (1.72) | 16.7 (1.80) |
| 32 | 14.6 | 76.4 (5.25) | 76.0 (5.21) | 57.6 (3.96) | 58.6 (4.02) | 55.5 (3.81) | 56.4 (3.87) | 56.9 (3.91) |
| 128 | 44.7 | 294.1 (6.58) | 294.0 (6.58) | 230.3 (5.15) | 228.3 (5.11) | 238.7 (5.34) | 238.3 (5.33) | 231.3 (5.17) |
| 512 | 181.7 | 1192.3 (6.56) | 1179.1 (6.49) | 856.4 (4.71) | 846.3 (4.66) | 805.3 (4.43) | 812.5 (4.47) | 852.5 (4.69) |
| 2048 | 740.4 | 4737.4 (6.40) | 4680.8 (6.32) | 3361.1 (4.54) | 3372.8 (4.56) | 3148.6 (4.25) | 3156.4 (4.26) | 3411.6 (4.61) |

**addmul_1** (ns per call; ratio to GMP in parentheses)

| n | gmp | u1 adc | u1 adcx | u2 adc | u2 adcx | u4 adc | u4 adcx | u8 adcx |
|---|---|---|---|---|---|---|---|---|
| 8 | 13.2 | 26.0 (1.97) | 26.0 (1.97) | 23.4 (1.77) | 23.6 (1.79) | 22.3 (1.69) | 21.9 (1.66) | 22.3 (1.69) |
| 32 | 26.4 | 93.6 (3.54) | 93.6 (3.54) | 93.9 (3.55) | 95.7 (3.62) | 78.0 (2.95) | 77.4 (2.93) | 78.3 (2.96) |
| 128 | 102.6 | 362.8 (3.54) | 362.8 (3.54) | 337.7 (3.29) | 333.1 (3.25) | 294.7 (2.87) | 299.6 (2.92) | 308.6 (3.01) |
| 512 | 410.0 | 1448.2 (3.53) | 1452.6 (3.54) | 1266.9 (3.09) | 1267.8 (3.09) | 1154.3 (2.82) | 1150.8 (2.81) | 1189.3 (2.90) |
| 2048 | 1644.8 | 5764.7 (3.50) | 5821.4 (3.54) | 5108.8 (3.11) | 5104.2 (3.10) | 4604.7 (2.80) | 4641.6 (2.82) | 4952.9 (3.01) |

**submul_1** (ns per call; ratio to GMP in parentheses)

| n | gmp | u1 adc | u1 adcx | u2 adc | u2 adcx | u4 adc | u4 adcx | u8 adcx |
|---|---|---|---|---|---|---|---|---|
| 8 | 13.5 | 31.9 (2.36) | 31.9 (2.36) | 26.2 (1.94) | 29.9 (2.21) | 24.9 (1.84) | 24.9 (1.85) | – |
| 32 | 26.5 | 118.0 (4.45) | 118.1 (4.46) | 106.3 (4.01) | 119.6 (4.51) | 88.9 (3.35) | 91.6 (3.45) | – |
| 128 | 102.9 | 462.0 (4.49) | 462.0 (4.49) | 376.0 (3.65) | 442.5 (4.30) | 347.7 (3.38) | 350.2 (3.40) | – |
| 512 | 412.0 | 1847.1 (4.48) | 1843.1 (4.47) | 1447.3 (3.51) | 1695.9 (4.12) | 1358.4 (3.30) | 1358.2 (3.30) | – |
| 2048 | 1641.6 | 7365.9 (4.49) | 7370.8 (4.49) | 5797.2 (3.53) | 6545.9 (3.99) | 5492.7 (3.35) | 5446.7 (3.32) | – |

The two forms take the same time within the noise, except `submul_1` at u2, where the form
without the rewrite is about 13% slower. u8 is slower than u4 for every kernel. Karatsuba's
crossover on this machine is in run 1's report (one level beats the rows basecase from about
28–36 limbs; best crossover parameter 16–32 at 512 and 1024 limbs); it is reported, not used in
any proof.

## Task 3: run 1's "Remaining"

### Item 3: Karatsuba at odd sizes above the crossover

* On `n = 2m + 1`: `a = a₀ + W^(2m) aₜ`, `b = b₀ + W^(2m) bₜ`,
  `a · b = a₀ b₀ + W^(2m) (b₀ aₜ + a bₜ)`. `oddRun Sub` runs `Sub` on the low `2m` limbs into
  `RP`, then the linked u1 `addmul_1` on the window `RP + 16m` with `up := VP`, `v := UP[2m]` over
  `2m` limbs, its carry stored at `RP[4m]`, then the same window with `up := UP`, `v := VP[2m]` over
  `2m + 1` limbs, its carry stored at `RP[4m + 1]` — two rows of run 1's `RowsRun1` shape
  (`rowEntry`, `rowStore1`).
* `oddStep_eq_mulBaseD` (denotation, by values and `eq_of_val`), `one_row` (one row on any window,
  from `mpn_addmul_1_u1_linked_correct` and `row_frame_gen`), `odd_sub`, `odd_rows`,
  `oddRun_spec` (`ProdSpecAt` on `2m` limbs with frame `F' ≤ F` gives `ProdSpecAt` on `2m + 1`).
* `karaRunA k`: the row driver at `n ≤ max k 3`, the odd step at odd `n` above, run 1's level
  (`lvlRun`) at even `n` above; `karaRunA_spec` by strong induction. The basecase now runs only
  at `n ≤ max k 3`.

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnKaratsubaOddDenote.lean:56`

```lean
theorem oddStep_eq_mulBaseD (m : Nat) (a b : List (BitVec 64)) (ha : a.length = 2 * m + 1)
    (hb : b.length = 2 * m + 1) :
    rowStep a (rowStep (b.take (2 * m))
        (mulBaseD (a.take (2 * m)) (b.take (2 * m)) ++ [0#64, 0#64])
        (a.getD (2 * m) 0#64) (2 * m)) (b.getD (2 * m) 0#64) (2 * m)
      = mulBaseD a b := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnKaratsubaOdd.lean:65`

```lean
theorem one_row (t : AState) (RP UP VP : BitVec 64) (n j N : Nat)
    (hE : 208 ≤ (t.regs "%rsp").toNat) (hRP : RP.toNat + 8 * N < 2 ^ 64) (hjn : j + n + 1 ≤ N)
    (hUP : UP.toNat + 8 * n < 2 ^ 64)
    (hrf : RP.toNat + 8 * N ≤ (t.regs "%rsp").toNat - 208 ∨ (t.regs "%rsp").toNat ≤ RP.toNat)
    (hru : RP.toNat + 8 * N ≤ UP.toNat ∨ UP.toNat + 8 * n ≤ RP.toNat)
    (huf : UP.toNat + 8 * n ≤ (t.regs "%rsp").toNat - 208 ∨ (t.regs "%rsp").toNat ≤ UP.toNat) :
    ∃ u, Halts aMachine MpnAddmulU1Shipped.amU1Dec 0 (rowEntry t RP UP VP n j) u
      ∧ (ws (rowStore1 u RP n j).mem RP N)
          = rowStep (ws t.mem UP n) (ws t.mem RP N) (read64 t.mem (ix VP (BitVec.ofNat 64 j))) j
      ∧ (rowStore1 u RP n j).regs "%rsp" = t.regs "%rsp"
      ∧ (∀ R ∈ calleeSavedL, (rowStore1 u RP n j).regs R = t.regs R)
      ∧ (∀ x, ¬ InFrT (t.regs "%rsp") x → ¬ InIv RP N x → (rowStore1 u RP n j).mem x = t.mem x) := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnKaratsubaOdd.lean:250`

```lean
theorem oddRun_spec (Sub : RunT) (F F' m : Nat) (hF' : 208 ≤ F') (hFF : F' ≤ F)
    (hP : ProdSpecAt Sub F' (2 * m)) : ProdSpecAt (oddRun Sub) F (2 * m + 1) := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnKaratsubaRecAll.lean:83`

```lean
theorem karaRunA_spec (k : Nat) : ProdSpecF (karaRunA k) (recFrameA k) := …
```


### Item 6: run 1's kernels without `adcOfFused`

* `MpnFusedUnrollFront`: `exportUF`/`exportAmF`, run 1's exports without the rewrite;
  `addUFObj`, `subUFObj`, `addmulUFObj`, `submulUFObj` for every `u` (`#guard` at 1, 2, 4, and
  `addmul_1` at 8).
* Per kernel and `u ∈ {1, 2}`: `*FShipped` (the literals; run 1's prologue and epilogue reused
  by name, checked through `decodeLprog` by `kernel_rfl`), `*FBytesValue` (the segments where
  `adcOfFused` had rewritten a carry-in now have `adcx`; they meet run 1's segment statements —
  `uAF_run` states run 1's `uA_run` through `adc_adcx_word`/`adc_adcx_cf`, the carry-outs go
  through `adcx_zero`; the trip, loop and run are run 1's proof text over the new programs),
  `*FLinkedCorrect` (the fused body, encodability and bytes by `kernel_rfl` after run 1's
  `*PhysAbi_eq`, and the linked theorem with run 1's statement over the new object).
* The modules are generated from run 1's modules by the scripts in `wip/MPN-FAST-2/`
  (`genF.py`, `genKF.py`, `genKFL.py` with the `*.json` configurations); every generated module
  is checked by the language server and built.

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddmulU1FLinkedCorrect.lean:187`

```lean
theorem mpn_addmul_1_u1F_linked_correct :
    MpnFusedUnrollFront.addmulUFObj 1 = some amU1FObj
    ∧ amU1FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_addmul_1_u1_loop_owned", text := amU1FText }]
    ∧ decodeLprog amU1FText = some amU1FDec
    ∧ ∀ (s0 : AState) (n : Nat), s0.regs "%rdx" = BitVec.ofNat 64 n →
      AM1Layout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") n →
      ∃ s', Halts aMachine amU1FDec 0 s0 s'
        ∧ bignumVal ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ n
          = bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdi")))
            + bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddmulU1BytesValue.Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") n
            s0.mem s'.mem := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubmulU1FLinkedCorrect.lean:194`

```lean
theorem mpn_submul_1_u1F_linked_correct :
    MpnFusedUnrollFront.submulUFObj 1 = some smU1FObj
    ∧ smU1FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_submul_1_u1_loop_owned", text := smU1FText }]
    ∧ decodeLprog smU1FText = some smU1FDec
    ∧ ∀ (s0 : AState) (n : Nat), s0.regs "%rdx" = BitVec.ofNat 64 n →
      AM1Layout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") n →
      ∃ s', Halts aMachine smU1FDec 0 s0 s'
        ∧ bignumVal ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
          = bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ n
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddmulU1BytesValue.Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") n
            s0.mem s'.mem := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddU1FLinkedCorrect.lean:161`

```lean
theorem mpn_add_n_u1F_linked_correct :
    MpnFusedUnrollFront.addUFObj 1 = some addU1FObj
    ∧ addU1FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_add_n_u1_loop_owned", text := addU1FText }]
    ∧ decodeLprog addU1FText = some addU1FDec
    ∧ ∀ (s0 : AState) (n : Nat), s0.regs "%rcx" = BitVec.ofNat 64 n →
      ArgLayout 80 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n →
      ∃ s', Halts aMachine addU1FDec 0 s0 s'
        ∧ bignumVal ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ n
          = bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
            + bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdx")))
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddBytesValue.Keeps (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") n s0.mem
            s'.mem := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubU1FLinkedCorrect.lean:173`

```lean
theorem mpn_sub_n_u1F_linked_correct :
    MpnFusedUnrollFront.subUFObj 1 = some subU1FObj
    ∧ subU1FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_sub_n_u1_loop_owned", text := subU1FText }]
    ∧ decodeLprog subU1FText = some subU1FDec
    ∧ ∀ (s0 : AState) (n : Nat), s0.regs "%rcx" = BitVec.ofNat 64 n →
      ArgLayout 80 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") n →
      ∃ s', Halts aMachine subU1FDec 0 s0 s'
        ∧ bignumVal ((List.range n).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rdx")))
          = bignumVal ((List.range n).map (wordsOf s0.mem (s0.regs "%rsi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ n
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddBytesValue.Keeps (at' (s0.regs "%rsp") (-64)) (s0.regs "%rdi") n s0.mem
            s'.mem := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddmulU2FLinkedCorrect.lean:211`

```lean
theorem mpn_addmul_1_u2F_linked_correct :
    MpnFusedUnrollFront.addmulUFObj 2 = some amU2FObj
    ∧ amU2FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_addmul_1_u2_loop_owned", text := amU2FText }]
    ∧ decodeLprog amU2FText = some amU2FDec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rdx" = BitVec.ofNat 64 k →
      AMLayout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (2 * k) →
      ∃ s', Halts aMachine amU2FDec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnAddmulU2BytesValue.Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k)
            s0.mem s'.mem := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubmulU2FLinkedCorrect.lean:222`

```lean
theorem mpn_submul_1_u2F_linked_correct :
    MpnFusedUnrollFront.submulUFObj 2 = some smU2FObj
    ∧ smU2FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_submul_1_u2_loop_owned", text := smU2FText }]
    ∧ decodeLprog smU2FText = some smU2FDec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rdx" = BitVec.ofNat 64 k →
      AMLayout (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (2 * k) →
      ∃ s', Halts aMachine smU2FDec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
              * (s0.regs "%rcx").toNat
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ Keeps (at' (s0.regs "%rsp") (-112)) (s0.regs "%rdi") (2 * k) s0.mem s'.mem := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddU2FLinkedCorrect.lean:176`

```lean
theorem mpn_add_n_u2F_linked_correct :
    MpnFusedUnrollFront.addUFObj 2 = some addU2FObj
    ∧ addU2FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_add_n_u2_loop_owned", text := addU2FText }]
    ∧ decodeLprog addU2FText = some addU2FDec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rcx" = BitVec.ofNat 64 k →
      ArgLayout 96 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") (2 * k) →
      ∃ s', Halts aMachine addU2FDec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdx")))
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnSubBytesValue.Keeps (at' (s0.regs "%rsp") (-80)) (s0.regs "%rdi") (2 * k) s0.mem
            s'.mem := …
```

`CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubU2FLinkedCorrect.lean:194`

```lean
theorem mpn_sub_n_u2F_linked_correct :
    MpnFusedUnrollFront.subUFObj 2 = some subU2FObj
    ∧ subU2FObj = ElfObject.buildElfObjectMulti
      [{ name := "mpn_sub_n_u2_loop_owned", text := subU2FText }]
    ∧ decodeLprog subU2FText = some subU2FDec
    ∧ ∀ (s0 : AState) (k : Nat), s0.regs "%rcx" = BitVec.ofNat 64 k →
      ArgLayout 112 (s0.regs "%rsp") (s0.regs "%rdi") (s0.regs "%rsi") (s0.regs "%rdx") (2 * k) →
      ∃ s', Halts aMachine subU2FDec 0 s0 s'
        ∧ bignumVal ((List.range (2 * k)).map (wordsOf s'.mem (s0.regs "%rdi")))
            + bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rdx")))
          = bignumVal ((List.range (2 * k)).map (wordsOf s0.mem (s0.regs "%rsi")))
            + (s'.regs "%rax").toNat * (2 ^ 64) ^ (2 * k)
        ∧ (s'.regs "%rax").toNat ≤ 1
        ∧ s'.regs "%rsp" = s0.regs "%rsp"
        ∧ (∀ R ∈ calleeSavedL, s'.regs R = s0.regs R)
        ∧ MpnSubU2BytesValue.Keeps (at' (s0.regs "%rsp") (-96)) (s0.regs "%rdi") (2 * k) s0.mem
            s'.mem := …
```


### Items 4 and 5: sized, not attempted

See `ATTEMPTS-MPN-FAST-2.md`.

### Item 7: u = 4

Not started at this checkpoint. The u4 `addmul_1` without the rewrite has a 176-byte frame, the
index and the carry limb spilled to the frame and a 145-instruction trip; its proof is a new one
of the size of run 1's u2 proof (estimate 2–3 h for one kernel).

## `#print axioms`

```
mpn_mul_basecase_am_linked_correct, mpn_mul_basecase_am_correct,
mpn_mul_basecase_am_bytes_correct, amRowsObj_eq, mul_halts, mul_trip, adcx_pair,
karaRunA_spec, oddRun_spec, one_row, oddStep_eq_mulBaseD,
mpn_addmul_1_u1F_linked_correct, mpn_submul_1_u1F_linked_correct, mpn_add_n_u1F_linked_correct,
mpn_sub_n_u1F_linked_correct, mpn_addmul_1_u2F_linked_correct, mpn_submul_1_u2F_linked_correct,
mpn_add_n_u2F_linked_correct, mpn_sub_n_u2F_linked_correct:
  depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Modules, glob lines, build cost

35 new leaf modules under `CatCrypt.Crypto.SecureCompilation.X86Backend`; no existing module
edited. Each has a module docstring with `## Main results`, is clean under `lean-query.py check`
and has no `maxHeartbeats`/`maxRecDepth`, `sorry`, `decide` on bytes or `native_decide`.

Glob lines (not committed; `wip/MPN-FAST-2/lakefile-globs.diff`):

```
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmFront,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmShipped,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmTrip,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesValue,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmBytesCorrect,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmExportTerm,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnMulAmLinkedCorrect,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaOddDenote,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaOdd,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnKaratsubaRecAll,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnFusedUnrollFront,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FShipped,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FBytesValue,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU1FLinkedCorrect,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1FShipped,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1FBytesValue,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU1FLinkedCorrect,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FShipped,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FBytesValue,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU1FLinkedCorrect,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FShipped,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FBytesValue,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU1FLinkedCorrect,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FShipped,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FBytesValue,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddmulU2FLinkedCorrect,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2FShipped,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2FBytesValue,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubmulU2FLinkedCorrect,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2FShipped,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2FBytesValue,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnAddU2FLinkedCorrect,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FShipped,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FBytesValue,
    Lake.Glob.one `CatCrypt.Crypto.SecureCompilation.X86Backend.MpnSubU2FLinkedCorrect,
```

`build-cost-baseline.tsv` rows (target, elaboration ms, import ms, peak MB). `/usr/bin/time` is
absent in this container, so `build-cost-ratchet.sh record` cannot run; the rows were measured as
run 1's were: `lean --profile` (the cumulative `elaboration` category), `LEAN_NUM_THREADS=1`, one
run each, peak memory from `getrusage` of the child (script `wip/MPN-FAST-2/cost.py`, rows also in
`wip/MPN-FAST-2/build-cost-rows.tsv`). `MpnMulAmExportTerm` spends a further ~20 s in the kernel
(`kernel_rfl` evaluations), outside the `elaboration` category. Every peak is below the 4000 MB cap
of `check-build-cost.sh`.

```
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddU1FBytesValue.lean	506	1800	2126
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddU1FLinkedCorrect.lean	78	1510	2286
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddU1FShipped.lean	1660	1550	2015
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddU2FBytesValue.lean	433	1700	2136
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddU2FLinkedCorrect.lean	104	1660	2330
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddU2FShipped.lean	1750	1290	2025
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddmulU1FBytesValue.lean	418	1760	2127
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddmulU1FLinkedCorrect.lean	90	1650	2341
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddmulU1FShipped.lean	1760	1540	2029
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddmulU2FBytesValue.lean	477	1730	2140
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddmulU2FLinkedCorrect.lean	135	1400	2477
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnAddmulU2FShipped.lean	1650	1340	2051
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnFusedUnrollFront.lean	34	1580	2055
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnKaratsubaOdd.lean	214	1700	2201
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnKaratsubaOddDenote.lean	21	577	983
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnKaratsubaRecAll.lean	20	1740	2120
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmBytesCorrect.lean	99	2040	2150
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmBytesValue.lean	1030	2330	2175
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmExportTerm.lean	704	1440	3089
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmFront.lean	9	1740	2059
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmLinkedCorrect.lean	21	1670	2095
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmShipped.lean	3970	1430	2053
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnMulAmTrip.lean	102	1670	2119
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubU1FBytesValue.lean	392	1640	2125
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubU1FLinkedCorrect.lean	97	1730	2325
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubU1FShipped.lean	1730	1550	2019
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubU2FBytesValue.lean	526	1580	2144
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubU2FLinkedCorrect.lean	122	1640	2398
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubU2FShipped.lean	1920	1310	2033
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubmulU1FBytesValue.lean	486	1560	2143
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubmulU1FLinkedCorrect.lean	165	1630	2393
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubmulU1FShipped.lean	1730	1730	2037
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubmulU2FBytesValue.lean	534	1740	2152
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubmulU2FLinkedCorrect.lean	165	1630	2528
CatCrypt/Crypto/SecureCompilation/X86Backend/MpnSubmulU2FShipped.lean	1640	1370	2054
```

| module | elaboration ms | import ms | peak MB |
|---|---|---|---|
| `MpnAddU1FBytesValue` | 506 | 1800 | 2126 |
| `MpnAddU1FLinkedCorrect` | 78 | 1510 | 2286 |
| `MpnAddU1FShipped` | 1660 | 1550 | 2015 |
| `MpnAddU2FBytesValue` | 433 | 1700 | 2136 |
| `MpnAddU2FLinkedCorrect` | 104 | 1660 | 2330 |
| `MpnAddU2FShipped` | 1750 | 1290 | 2025 |
| `MpnAddmulU1FBytesValue` | 418 | 1760 | 2127 |
| `MpnAddmulU1FLinkedCorrect` | 90 | 1650 | 2341 |
| `MpnAddmulU1FShipped` | 1760 | 1540 | 2029 |
| `MpnAddmulU2FBytesValue` | 477 | 1730 | 2140 |
| `MpnAddmulU2FLinkedCorrect` | 135 | 1400 | 2477 |
| `MpnAddmulU2FShipped` | 1650 | 1340 | 2051 |
| `MpnFusedUnrollFront` | 34 | 1580 | 2055 |
| `MpnKaratsubaOdd` | 214 | 1700 | 2201 |
| `MpnKaratsubaOddDenote` | 21 | 577 | 983 |
| `MpnKaratsubaRecAll` | 20 | 1740 | 2120 |
| `MpnMulAmBytesCorrect` | 99 | 2040 | 2150 |
| `MpnMulAmBytesValue` | 1030 | 2330 | 2175 |
| `MpnMulAmExportTerm` | 704 | 1440 | 3089 |
| `MpnMulAmFront` | 9 | 1740 | 2059 |
| `MpnMulAmLinkedCorrect` | 21 | 1670 | 2095 |
| `MpnMulAmShipped` | 3970 | 1430 | 2053 |
| `MpnMulAmTrip` | 102 | 1670 | 2119 |
| `MpnSubU1FBytesValue` | 392 | 1640 | 2125 |
| `MpnSubU1FLinkedCorrect` | 97 | 1730 | 2325 |
| `MpnSubU1FShipped` | 1730 | 1550 | 2019 |
| `MpnSubU2FBytesValue` | 526 | 1580 | 2144 |
| `MpnSubU2FLinkedCorrect` | 122 | 1640 | 2398 |
| `MpnSubU2FShipped` | 1920 | 1310 | 2033 |
| `MpnSubmulU1FBytesValue` | 486 | 1560 | 2143 |
| `MpnSubmulU1FLinkedCorrect` | 165 | 1630 | 2393 |
| `MpnSubmulU1FShipped` | 1730 | 1730 | 2037 |
| `MpnSubmulU2FBytesValue` | 534 | 1740 | 2152 |
| `MpnSubmulU2FLinkedCorrect` | 165 | 1630 | 2528 |
| `MpnSubmulU2FShipped` | 1640 | 1370 | 2054 |


## Language-server calls and build times

* Task 1 (09:41Z–10:27Z): `diag` 22, `multi` 1, `goal` 0, `auto` 0, `check` 6 (9 files), `stop` 6.
* Measurement and item 3 (10:28Z–10:38Z): `diag` 7, `check` 3, `stop` 3.
* Item 6 (10:40Z–11:05Z): `diag` 21, `goal` 1, `check` 6 (25 files), `stop` 9.
* One query failed right after a server stop (socket race); the retry succeeded.
* Builds: the first closure 3.5 min (126 modules); each new module 2–18 s (`MpnMulAmExportTerm`
  18 s, the kernel evaluations); no Mathlib module compiled.

## What remains

* Item 7: u = 4 linked theorems.
* Items 4 and 5 (ATTEMPTS).
* The basecase program's denotation theorem (as `mpn_mul_basecase_rt_denote` for the plain
  route): `MpnMulBasecaseFrontDenote` covers `bcProgOpt` only.
* A faster one-program basecase: the nested route threads one memref accumulator, so the carry
  goes through memory on every position; a scalar inner accumulator would remove it.

## Lessons

Lessons: a `kernel_rfl` through an exporter needs the full `import all` block of run 1's
`*ExportTerm` modules (`Init.Data.Repr` among them, since register names are built with
`toString`); without it every kernel check is rejected while `lean-query.py multi` reports the
tactic as closed, because the kernel check comes at the declaration. `simp` over an 80-instruction
literal hits the recursion limit; split the literal at the few instructions that matter by a
kernel-checked equation and discharge the rest with a kernel-checked `List.all`. Replace a
`HashMap String` lookup by an explicit renaming function proved equal pointwise, then let the
kernel evaluate. A language-server worker opened before its import was built stays failed:
`lean-query.py stop` and query again. When only some instructions of a verified kernel change,
generate the new proof from the old proof text and prove only the changed segments against the old
segment statements.
