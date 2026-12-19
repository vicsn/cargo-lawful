//! The claims of the kernel: every function here returns `true` on every input.

use crate::{bump, side, Counter, Side, LIMIT};

/// **Bumping stays within the limit.** A counter within the limit stays within it.
pub fn bump_within(c: Counter) -> bool {
    c.value > LIMIT || bump(c).value <= LIMIT
}

/// **A counter at the limit is at the limit.**
pub fn side_at_limit(c: Counter) -> bool {
    c.value != LIMIT || matches!(side(c), Some(Side::At))
}

/// **An idle machine stays.**
pub fn idle_stays(state: u32) -> bool {
    crate::twice(&crate::Idle, state) == state && crate::Machine::first(&crate::Idle) == 1
}
