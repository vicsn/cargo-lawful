//! The claims of the protocol: every function here returns `true` on every input.

use crate::{advance, open};
use kernel::{Counter, LIMIT};

/// **Advancing stays within the limit.** A counter within the limit stays within it after two
/// steps of the protocol.
pub fn advance_within(c: Counter) -> bool {
    c.value > LIMIT || advance(c).value <= LIMIT
}

/// **An open counter is below the limit.**
pub fn open_below(c: Counter) -> bool {
    !open(c) || c.value < LIMIT
}

/// **The halting machine halts.** The kernel's run of the protocol's machine ends at zero, from
/// any state and from its start.
pub fn halt_halts(state: u32) -> bool {
    kernel::twice(&crate::Halt, state) == 0 && kernel::Machine::first(&crate::Halt) == 0
}
