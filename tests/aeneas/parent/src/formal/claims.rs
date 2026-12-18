//! The claims of the parent library: every function here returns `true` on every input.

use super::flip;

/// **Flipping twice.** Flipping a flag twice gives back the flag.
pub fn flip_twice(b: bool) -> bool {
    flip(flip(b)) == b
}
