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

    // Nested matches rather than a match on a pair: Anneal's scalar profile has no tuples.
    fn same(self, other: Self) -> bool {
        match self {
            Switch::Off => match other {
                Switch::Off => true,
                Switch::On => false,
            },
            Switch::On => match other {
                Switch::Off => false,
                Switch::On => true,
            },
        }
    }
}
