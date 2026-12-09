# Timing helpers (CPU pinning, TSC cycle counts) linked by the harnesses under bench/.
# MIT License, Copyright (c) 2024-2026 CatCrypt Contributors (see the LICENSE file at the
# repository root).

CC     ?= cc
CFLAGS ?= -O2 -Wall -Wextra -std=c11

OBJS := affinity.o tscbench.o

.PHONY: all clean
all: $(OBJS)

affinity.o: affinity.c affinity.h
	$(CC) $(CFLAGS) -c affinity.c -o affinity.o

tscbench.o: tscbench.c tscbench.h
	$(CC) $(CFLAGS) -c tscbench.c -o tscbench.o

clean:
	rm -f $(OBJS)
