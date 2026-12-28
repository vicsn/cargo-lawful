//! A law of the parent library, which implements no lawful trait.

/// Negates a flag.
pub fn flip(b: bool) -> bool {
    !b
}

#[path = "lawful/laws.rs"]
pub mod laws;
