//! The child: booleans meet the parent's law.
//!
//! The child implements the law for `bool` rather than an enum: building an enum value is an
//! aggregate, which Anneal's scalar profile (Profile v1) does not have, and proofs in that profile
//! can run the program.

use crate::parent::LawfulToggle;

impl LawfulToggle for bool {
    fn toggle(self) -> Self {
        !self
    }

    fn same(self, other: Self) -> bool {
        self == other
    }
}
