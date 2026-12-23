//! C interface to the Rust peers of `bench/round_hash_compare`.
#![allow(deprecated)]

use ascon_core::State;
use std::hash::{Hasher, SipHasher};

/// One SHA-1 compression with the `sha1` crate (SHA extensions when the CPU has them).
///
/// # Safety
/// `h` points to 5 words and `blk` to 64 bytes.
#[no_mangle]
pub unsafe extern "C" fn rc_sha1_compress(h: *mut [u32; 5], blk: *const [u8; 64]) {
    sha1::compress(&mut *h, &[(*blk).into()]);
}

macro_rules! ascon {
    ($name:ident, $permute:ident) => {
        /// The Ascon permutation of the `ascon-core` crate on five words, in place.
        ///
        /// # Safety
        /// `s` points to 5 words.
        #[no_mangle]
        pub unsafe extern "C" fn $name(s: *mut [u64; 5]) {
            let mut st = State::from(&*s);
            st.$permute();
            for i in 0..5 {
                (*s)[i] = st[i];
            }
        }
    };
}
ascon!(rc_ascon_p12, permute_12);
ascon!(rc_ascon_p8, permute_8);

/// SipHash-2-4 with `std::hash::SipHasher`.
///
/// # Safety
/// `key` points to 16 bytes and `msg` to `len` bytes.
#[no_mangle]
pub unsafe extern "C" fn rs_siphash24(key: *const [u8; 16], msg: *const u8, len: usize) -> u64 {
    let k = u128::from_le_bytes(*key);
    let mut h = SipHasher::new_with_keys(k as u64, (k >> 64) as u64);
    h.write(std::slice::from_raw_parts(msg, len));
    h.finish()
}
