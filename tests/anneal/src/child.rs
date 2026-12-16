//! The child: a switch that meets the parent's law.

use crate::parent::LawfulToggle;

/// A switch that is on or off.
#[derive(Clone, Copy)]
pub enum Switch {
    /// Off.
    Off,
    /// On.
    On,
}

impl LawfulToggle for Switch {
    fn toggle(self) -> Self {
        match self {
            Switch::Off => Switch::On,
            Switch::On => Switch::Off,
        }
    }

    fn same(self, other: Self) -> bool {
        matches!(
            (self, other),
            (Switch::Off, Switch::Off) | (Switch::On, Switch::On)
        )
    }
}
