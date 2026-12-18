//! A child library whose type implements the parent's lawful trait.

use parent::LawfulToggle;

// The claims, compiled only for cargo lawful (which sets cfg(lawful)) and for tests.
#[cfg(any(lawful, test))]
pub mod formal;

/// A switch that is on or off.
#[derive(Clone, Copy)]
pub struct Switch {
    /// Whether the switch is on.
    pub on: bool,
}

impl LawfulToggle for Switch {
    fn toggle(self) -> Self {
        Switch { on: !self.on }
    }

    fn same(self, other: Self) -> bool {
        self.on == other.on
    }
}

/// Marks the invariant of the loop it is called in, for `cargo lawful`: it holds at the start of
/// every iteration.
fn lawful_invariant(_holds: bool) {}

/// How many switches are on, or `None` past 100.
pub fn count_on(switches: &[Switch]) -> Option<u8> {
    let mut rest = switches;
    let mut count: u8 = 0;
    while !rest.is_empty() {
        lawful_invariant(count <= 100);
        if count == 100 {
            return None;
        }
        if rest[0].on {
            count += 1;
        }
        rest = &rest[1..];
    }
    Some(count)
}

/// Contract of [`count_on`]: a count is at most 100.
pub fn contract_count_on(switches: &[Switch]) -> bool {
    match count_on(switches) {
        Some(count) => count <= 100,
        None => true,
    }
}

/// Contract of [`Switch::toggle`]: it turns the switch the other way.
pub fn contract_toggle(s: Switch) -> bool {
    let t = s.toggle();
    t.on != s.on
}
