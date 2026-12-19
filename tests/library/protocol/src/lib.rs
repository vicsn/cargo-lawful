//! A protocol built on the kernel, whose proofs reuse the kernel's.

pub mod formal;

use kernel::{bump, side, Counter, Side};

/// Two steps of the protocol: the counter bumped twice.
pub fn advance(c: Counter) -> Counter {
    bump(bump(c))
}

/// Whether the protocol may still advance the counter.
pub fn open(c: Counter) -> bool {
    match side(c) {
        Some(Side::Below) => true,
        Some(Side::At) | None => false,
    }
}

/// The protocol's machine, which stops at zero.
pub struct Halt;

impl kernel::Named for Halt {
    fn id(&self) -> u32 {
        1
    }
}

impl kernel::Machine for Halt {
    const START: u32 = 5;

    fn step(&self, _state: u32) -> u32 {
        0
    }
}
