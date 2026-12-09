/* Vendored timing helpers; MIT License, Copyright (c) 2024-2026 CatCrypt Contributors (see the LICENSE file at the repository root). */
/* affinity.h -- CPU pinning + best-effort frequency lock.
 *
 * Pinning: sched_setaffinity(2) restricts the calling thread to a single
 * core.  This is the cheapest way to remove cross-core migration noise
 * from bench numbers (TSC is invariant on modern x86 so migration doesn't
 * break the cycle count, but cache state and PMU counter ownership do
 * follow the thread, so a migration mid-region throws off both).
 *
 * Turbo / frequency:
 *   * On Intel intel_pstate driver: /sys/devices/system/cpu/intel_pstate/no_turbo
 *   * On generic acpi-cpufreq:      /sys/devices/system/cpu/cpufreq/boost
 *   * On AMD pstate:    /sys/devices/system/cpu/cpufreq/boost
 *
 * These writes need root.  We probe the path and silently return -1 if
 * we can't write.  Callers can report this in their preamble; the bench
 * itself still produces a valid number, it just has more frequency-drift
 * noise.
 *
 * Frequency read is best-effort from /sys/devices/system/cpu/cpu<N>/cpufreq/scaling_cur_freq
 * (kHz, converted to MHz).  Returns -1 if not available.
 */

#ifndef MEASLIB_AFFINITY_H
#define MEASLIB_AFFINITY_H

/* Pin the calling thread to one CPU.  Returns 0 on success, -1 on error. */
int pin_to_cpu(int cpu);

/* Best-effort turbo disable.  Returns 0 on success, -1 if not root or path
 * not found.  Affects ALL cores on the system; restore on shutdown if you
 * care about wall-clock impact afterwards. */
int disable_turbo(void);

/* Read current CPU frequency in MHz from sysfs.  Returns -1 on error. */
int read_cpu_freq_mhz(int cpu);

#endif /* MEASLIB_AFFINITY_H */
