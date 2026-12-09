/* Vendored timing helpers; MIT License, Copyright (c) 2024-2026 CatCrypt Contributors (see the LICENSE file at the repository root). */
/* tscbench.c -- TSC calibration only; the rdtsc_start/end pair is in the
 * header as static inline. */

#define _POSIX_C_SOURCE 200809L
#include "tscbench.h"
#include <time.h>
#include <stdint.h>

static double ns_from_ts(const struct timespec *ts) {
    return (double)ts->tv_sec * 1e9 + (double)ts->tv_nsec;
}

double cycles_per_ns(void) {
    /* Calibrate over a ~50 ms window: long enough to absorb scheduler
     * jitter, short enough that we don't notice it interactively. */
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t c0 = rdtsc_start();
    /* Busy-wait until ~50 ms have passed; re-read TSC at the end. */
    double ns_target = ns_from_ts(&t0) + 50.0 * 1e6;
    struct timespec tn;
    do {
        clock_gettime(CLOCK_MONOTONIC, &tn);
    } while (ns_from_ts(&tn) < ns_target);
    uint64_t c1 = rdtsc_end();
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dns = ns_from_ts(&t1) - ns_from_ts(&t0);
    if (dns <= 0.0) return 1.0;
    return (double)(c1 - c0) / dns;
}
