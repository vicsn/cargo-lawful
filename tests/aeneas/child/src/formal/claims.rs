//! The claims about switches: every function here returns `true` on every input.

use crate::Switch;
use parent::LawfulToggle;

/// **Toggling changes a switch.** A switch toggled is on exactly when it was off.
pub fn toggle_flips(s: Switch) -> bool {
    s.toggle().on != s.on
}
