# The round-hash template kernels SHA-1 compression, BLAKE3 compression, Ascon-p[12],
# Ascon-p[8] and the SipHash compressions with 2 and 4 rounds (ELF objects written by
# `lake exe linked-kernel-emit`) against OpenSSL, HACL*, the BLAKE3 C code, the SipHash
# reference C and Rust crates.  README.md states the arms and the method.
#
# Targets, from the repository root:
#   make -C bench/round_hash_compare                  # build
#   make -C bench/round_hash_compare conform          # vectors + random inputs
#   make -C bench/round_hash_compare run LABEL="..."  # conform, then timing runs
#   make -C bench/round_hash_compare provenance       # hashes and versions
# GEN names the directory of the objects (default: that of bench/hash_linked_compare,
# whose `gen` target writes them).

CC        ?= cc
OPTFLAGS  ?= -O3 -march=native
WARNFLAGS ?= -Wall -Wextra
LDFLAGS   ?= -Wl,-z,noexecstack

CPU      ?= 2
LABEL    ?= unlabelled
SAMPLES  ?= 501
INNER    ?= 500
NRAND    ?= 10000
RUNS     ?= 1 2 3

COMPILER := $(abspath $(CURDIR)/../..)
GEN      ?= $(COMPILER)/bench/hash_linked_compare/gen

# Peers; override the directories as needed.
LIBCRUX  ?= $(abspath $(COMPILER)/../libcrux)
HACL     := $(LIBCRUX)/sys/hacl/c
HACL_CFLAGS := -I$(HACL)/src -I$(HACL)/include -I$(HACL)/include/internal \
  -I$(HACL)/karamel/include -I$(HACL)/karamel/krmllib/dist/minimal
BLAKE3_C ?= $(firstword $(wildcard $(HOME)/.cargo/registry/src/*/blake3-1.8.7/c))
# Directory of siphash.c (the SipHash reference C of Aumasson and Bernstein); the default
# is the copy among the examples of a libjade checkout in the development repository.
SIPHASH_REF_DIR ?= $(abspath $(COMPILER)/../SSProve-lean/bench/reference_install/libjade/submodules/formosa-mlkem/jasmin/compiler/examples/siphash/x86-64)
OPENSSL_LIBS ?= -lcrypto

CC_VERSION := $(shell $(CC) --version 2>/dev/null | head -n1)
HDR_DEFS = -DHARNESS_CC='"$(CC_VERSION)"' -DHARNESS_CFLAGS='"$(OPTFLAGS)"'

MEASLIB_DIR := $(COMPILER)/bench/measurement_lib
include $(MEASLIB_DIR)/Makefile.inc

OURS := $(addprefix $(GEN)/,sha1_compress.o blake3_compress.o ascon_p12.o ascon_p8.o \
  siphash_c2.o siphash_c4.o)

BUILD := build

.PHONY: all conform run provenance clean

all: $(BUILD)/compare

$(BUILD):
	mkdir -p $(BUILD) results

$(MEASLIB_OBJS):
	$(MAKE) -C $(MEASLIB_DIR)

$(BUILD)/refs.o: refs.c arms.h | $(BUILD)
	$(CC) $(OPTFLAGS) $(WARNFLAGS) -Wno-deprecated-declarations $(HACL_CFLAGS) -c $< -o $@
$(BUILD)/tramp.o: tramp.c arms.h | $(BUILD)
	$(CC) $(OPTFLAGS) $(WARNFLAGS) -c $< -o $@
$(BUILD)/hacl_sha1.o: $(HACL)/src/Hacl_Hash_SHA1.c | $(BUILD)
	$(CC) $(OPTFLAGS) -w $(HACL_CFLAGS) -c $< -o $@
$(BUILD)/blake3_portable.o: $(BLAKE3_C)/blake3_portable.c | $(BUILD)
	$(CC) $(OPTFLAGS) -c $< -o $@
$(BUILD)/blake3_sse41.o: $(BLAKE3_C)/blake3_sse41_x86-64_unix.S | $(BUILD)
	$(CC) -c $< -o $@
$(BUILD)/blake3_avx512.o: $(BLAKE3_C)/blake3_avx512_x86-64_unix.S | $(BUILD)
	$(CC) -c $< -o $@
$(BUILD)/siphash_ref.o: $(SIPHASH_REF_DIR)/siphash.c | $(BUILD)
	$(CC) $(OPTFLAGS) -w -c $< -o $@

PEER_OBJS := $(BUILD)/refs.o $(BUILD)/hacl_sha1.o $(BUILD)/blake3_portable.o \
  $(BUILD)/blake3_sse41.o $(BUILD)/blake3_avx512.o $(BUILD)/siphash_ref.o

RUST_REFS := $(BUILD)/rust/release/libround_hash_rust_refs.a
$(RUST_REFS): rust_refs/Cargo.toml rust_refs/lib.rs | $(BUILD)
	cd rust_refs && RUSTFLAGS="-C target-cpu=native" CARGO_TARGET_DIR=$(abspath $(BUILD))/rust \
	  cargo build --release --offline

$(BUILD)/compare: compare.c arms.h Makefile $(OURS) $(BUILD)/tramp.o $(PEER_OBJS) $(RUST_REFS) $(MEASLIB_OBJS) | $(BUILD)
	$(CC) $(OPTFLAGS) $(WARNFLAGS) $(HDR_DEFS) $(MEASLIB_CFLAGS) compare.c $(BUILD)/tramp.o \
	  $(OURS) $(PEER_OBJS) $(RUST_REFS) $(MEASLIB_OBJS) $(OPENSSL_LIBS) -lpthread -ldl -lm \
	  $(LDFLAGS) -o $@

conform: $(BUILD)/compare
	mkdir -p results
	./$(BUILD)/compare conform $(NRAND) > results/conform.txt; s=$$?; \
	  cat results/conform.txt; exit $$s

run: conform
	@for k in $(RUNS); do \
	  taskset -c $(CPU) ./$(BUILD)/compare bench --cpu $(CPU) --samples $(SAMPLES) \
	    --inner $(INNER) --run $$k --label "$(LABEL)" > results/run$$k.tsv || exit 1; \
	  cat results/run$$k.tsv; \
	done
	python3 -I summarize.py $(foreach k,$(RUNS),results/run$(k).tsv) | tee results/summary.md

provenance:
	@openssl version
	@echo "HACL*: libcrux $$(git -C $(LIBCRUX) rev-parse HEAD 2>/dev/null) (sys/hacl/c)"
	@md5sum $(SIPHASH_REF_DIR)/siphash.c $(OURS)
	@stat -c '%y  %n' $(OURS)

clean:
	rm -rf $(BUILD)
