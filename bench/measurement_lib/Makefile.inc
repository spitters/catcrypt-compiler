# Includable Makefile fragment. Provides MEASLIB_DIR, MEASLIB_CFLAGS and MEASLIB_OBJS.
# MIT License, Copyright (c) 2024-2026 CatCrypt Contributors (see the LICENSE file at the
# repository root).

MEASLIB_DIR    := $(abspath $(dir $(lastword $(MAKEFILE_LIST))))
MEASLIB_CFLAGS := -I$(MEASLIB_DIR)
MEASLIB_OBJS   := $(MEASLIB_DIR)/affinity.o $(MEASLIB_DIR)/tscbench.o
