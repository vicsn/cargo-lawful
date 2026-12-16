//! A child library whose type implements the parent's lawful trait.

use parent::LawfulToggle;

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
