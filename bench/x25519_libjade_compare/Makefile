# X25519 scalar multiplication: the ladder of the curve template (row x25519 of the executable
# linked-kernel-emit) against libjade (ref5 and mulx, jasminc output) and libsodium, on one core.
# The harness first checks the three implementations against each other on 200 random inputs.
COMPILER := $(abspath $(CURDIR)/../..)
-include ../../bench/local.mk
DEV      := $(or $(CATCRYPT_DEV_ROOT),$(COMPILER))
OURS     ?= $(DEV)/bench/hash_linked_compare/gen/x25519.o
LIBJADE_OBJ ?= $(DEV)/bench/reference_install/libjade-verified/obj
# libsodium: -lsodium where its development package is installed; else the runtime library.
SODIUM   ?= $(firstword $(wildcard /usr/lib/x86_64-linux-gnu/libsodium.so) -l:libsodium.so.23)
CPU      ?= 2

build/bench: bench.c tramp.S $(OURS) $(LIBJADE_OBJ)/x25519_ref.o $(LIBJADE_OBJ)/x25519_mulx.o
	mkdir -p build
	$(CC) -O2 -o $@ bench.c tramp.S $(OURS) $(LIBJADE_OBJ)/x25519_ref.o $(LIBJADE_OBJ)/x25519_mulx.o $(SODIUM) -Wl,-z,noexecstack

run: build/bench
	for r in 1 2 3; do taskset -c $(CPU) ./build/bench; done

clean:
	rm -rf build

.PHONY: run clean
