//! An app built on a kernel from another repository, whose proofs reuse the kernel's.

pub mod formal;

use kernel::{bump, Counter};

/// Two steps of the app: the counter bumped twice.
pub fn advance(c: Counter) -> Counter {
    bump(bump(c))
}

/// The app's machine, which stops at zero.
pub struct Stop;

impl kernel::Named for Stop {
    fn id(&self) -> u32 {
        2
    }
}

impl kernel::Machine for Stop {
    const START: u32 = 3;

    fn step(&self, _state: u32) -> u32 {
        0
    }
}
