/* Vendored timing helpers; MIT License, Copyright (c) 2024-2026 CatCrypt Contributors (see the LICENSE file at the repository root). */
/* tscbench.h -- serialized RDTSC cycle counting for short kernels.
 *
 * Reference: Gabriele Paoloni, "How to Benchmark Code Execution Times on
 * Intel IA-32 and IA-64 Instruction Set Architectures" (Intel white paper,
 * September 2010).  The recipe is:
 *
 *   start:  CPUID         (full pipeline stop / serialization barrier)
 *           RDTSC         (read TSC into edx:eax)
 *           save edx:eax  (memory clobber blocks reordering past this point)
 *
 *   end:    RDTSCP        (serializing read; waits for prior insns to retire)
 *           save edx:eax
 *           CPUID         (block subsequent insns from beginning before save)
 *
 * On modern x86 (constant_tsc + nonstop_tsc + rdtscp in /proc/cpuinfo) the
 * TSC ticks at a fixed reference frequency independent of P-states / C-states
 * and survives sleep transitions, so the delta is a clean cycle count for
 * the reference clock (NOT the current core clock — see caveat in README).
 *
 * The functions are static inline so each call site inlines its own asm
 * block: this avoids a CALL/RET pair between the fences and the measured
 * code, which would otherwise show up as ~3-5 cycle jitter.
 *
 * USAGE (typical: MIN-of-REPS over an N-iteration inner loop):
 *
 *   uint64_t best = ~0ULL;
 *   for (long rep = 0; rep < REPS; rep++) {
 *       uint64_t t0 = rdtsc_start();
 *       for (int i = 0; i < INNER; i++) kernel(...);
 *       uint64_t t1 = rdtsc_end();
 *       uint64_t dt = (t1 - t0) / (uint64_t)INNER;
 *       if (dt < best) best = dt;
 *   }
 *
 * The MIN-of-REPS reduces context-switch / cache-effect noise; the inner
 * batch amortizes the ~30-cycle fence cost over INNER kernel calls.
 */

#ifndef MEASLIB_TSCBENCH_H
#define MEASLIB_TSCBENCH_H

#include <stdint.h>

#if defined(__x86_64__) || defined(_M_X64) || defined(__i386__) || defined(_M_IX86)

/* Serialized TSC read at the BEGINNING of a region: CPUID fences prior
 * ops, then RDTSC reads the TSC.  edx:eax shifted into a single uint64_t. */
static inline uint64_t rdtsc_start(void) {
    unsigned int cycles_low, cycles_high;
    /* The "%rbx" clobber list works whether or not -fPIC is in effect on
     * x86_64; on i386 we'd need the EBX-preserve dance, but we don't care
     * about i386 hosts here. */
    __asm__ __volatile__(
        "cpuid\n\t"
        "rdtsc\n\t"
        "mov %%edx, %0\n\t"
        "mov %%eax, %1\n\t"
        : "=r" (cycles_high), "=r" (cycles_low)
        :: "%rax", "%rbx", "%rcx", "%rdx", "memory");
    return ((uint64_t)cycles_high << 32) | cycles_low;
}

/* Serialized TSC read at the END of a region: RDTSCP waits for all prior
 * insns to retire AND reads the TSC atomically; then a trailing CPUID
 * blocks subsequent insns from entering the pipeline before we've saved. */
static inline uint64_t rdtsc_end(void) {
    unsigned int cycles_low, cycles_high;
    __asm__ __volatile__(
        "rdtscp\n\t"
        "mov %%edx, %0\n\t"
        "mov %%eax, %1\n\t"
        "cpuid\n\t"
        : "=r" (cycles_high), "=r" (cycles_low)
        :: "%rax", "%rbx", "%rcx", "%rdx", "memory");
    return ((uint64_t)cycles_high << 32) | cycles_low;
}

#else
/* Non-x86: fall back to clock_gettime read scaled to "fake cycles".
 * Callers that genuinely need cycle counts on ARM/RISCV should add a
 * dedicated path here (e.g., CNTVCT_EL0 on ARMv8).  For now we return
 * nanoseconds; cycles_per_ns() then returns 1.0 so the units line up. */
#include <time.h>
static inline uint64_t rdtsc_start(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
static inline uint64_t rdtsc_end(void) { return rdtsc_start(); }
#endif

/* Calibrate the TSC-tick-to-ns ratio by reading both clocks across a fixed
 * busy-wait window.  Returns ratio "cycles per nanosecond".  Used to
 * cross-check ns-derived numbers against cycle-derived numbers; on modern
 * x86 the ratio is the *base* clock (e.g., ~3 GHz => ~3.0 cycles/ns) and
 * does NOT track turbo / P-state changes.  The wall-clock-derived ns/op
 * is what reflects real elapsed time at boost. */
double cycles_per_ns(void);

#endif /* MEASLIB_TSCBENCH_H */
