//! A parent library that states a trait law for its children to meet.

pub mod lawful;

/// A value with an involution: a toggle that, applied twice, gives back the value.
///
/// The trait law is the provided method [`LawfulToggle::involutive`]. An implementation supplies
/// `toggle` and `same` and must not override the trait law.
pub trait LawfulToggle: Copy {
    /// The value toggled.
    fn toggle(self) -> Self;

    /// Whether two values are the same.
    fn same(self, other: Self) -> bool;

    /// **Involution.** Toggling `x` twice gives back `x`.
    fn involutive(x: Self) -> bool {
        x.toggle().toggle().same(x)
    }
}
