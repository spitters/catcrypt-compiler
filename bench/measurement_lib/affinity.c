/* Vendored timing helpers; MIT License, Copyright (c) 2024-2026 CatCrypt Contributors (see the LICENSE file at the repository root). */
/* affinity.c -- pin/turbo/freq.  See affinity.h. */

#define _GNU_SOURCE
#include "affinity.h"

#include <stdio.h>
#include <sched.h>
#include <unistd.h>
#include <fcntl.h>
#include <errno.h>
#include <string.h>

int pin_to_cpu(int cpu) {
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(cpu, &set);
    if (sched_setaffinity(0, sizeof(set), &set) != 0) {
        fprintf(stderr, "pin_to_cpu(%d): %s\n", cpu, strerror(errno));
        return -1;
    }
    return 0;
}

/* Write "1" to one of:
 *   /sys/devices/system/cpu/intel_pstate/no_turbo  (Intel pstate)
 *   /sys/devices/system/cpu/cpufreq/boost          (generic; AMD/acpi-cpufreq)
 *
 * Note that intel_pstate uses INVERTED semantics: no_turbo=1 disables it.
 * acpi-cpufreq uses straight semantics: boost=0 disables.  We handle both. */
int disable_turbo(void) {
    /* Try intel_pstate first. */
    int fd = open("/sys/devices/system/cpu/intel_pstate/no_turbo", O_WRONLY);
    if (fd >= 0) {
        ssize_t w = write(fd, "1\n", 2);
        close(fd);
        return (w > 0) ? 0 : -1;
    }
    /* Generic boost knob (present on some hosts). */
    fd = open("/sys/devices/system/cpu/cpufreq/boost", O_WRONLY);
    if (fd >= 0) {
        ssize_t w = write(fd, "0\n", 2);
        close(fd);
        return (w > 0) ? 0 : -1;
    }
    return -1;
}

int read_cpu_freq_mhz(int cpu) {
    char path[128];
    snprintf(path, sizeof(path),
             "/sys/devices/system/cpu/cpu%d/cpufreq/scaling_cur_freq", cpu);
    FILE *f = fopen(path, "r");
    if (!f) return -1;
    long khz = -1;
    if (fscanf(f, "%ld", &khz) != 1) khz = -1;
    fclose(f);
    if (khz < 0) return -1;
    return (int)(khz / 1000);
}
