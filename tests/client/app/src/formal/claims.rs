//! The claims of the app: every function here returns `true` on every input.

use crate::{advance, Stop};
use kernel::{Counter, LIMIT};

/// **Advancing stays within the limit.** A counter within the limit stays within it after two
/// steps of the app.
pub fn advance_within(c: Counter) -> bool {
    c.value > LIMIT || advance(c).value <= LIMIT
}

/// **The app's machine stops.** The kernel's run of the app's machine ends at zero.
pub fn stop_stops(state: u32) -> bool {
    kernel::twice(&Stop, state) == 0
}
