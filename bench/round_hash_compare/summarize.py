#!/usr/bin/env python3
"""Summarise results/run*.tsv: per (kernel, arm) the median over runs of the per-run
median ticks per call, the range over runs, and the ratio ours/arm."""
import sys
from statistics import median

rows = {}
for path in sys.argv[1:]:
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if line.startswith("#") or f[0] == "run":
            continue
        rows.setdefault((f[1], f[2]), []).append(float(f[3]))

print("| kernel | arm | ticks per call | range | ours/arm |")
print("|---|---|---|---|---|")
for (kernel, arm), v in rows.items():
    ours = rows.get((kernel, "ours"))
    ratio = "-" if arm == "ours" or not ours else f"{median(ours) / median(v):.2f}"
    print(f"| {kernel} | {arm} | {median(v):.1f} | {min(v):.1f}-{max(v):.1f} | {ratio} |")
