//! A claim of the parent library, which implements no lawful trait.

/// Negates a flag.
pub fn flip(b: bool) -> bool {
    !b
}

#[path = "formal/claims.rs"]
pub mod claims;
