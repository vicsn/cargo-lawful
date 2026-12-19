//! A kernel that other libraries build their models on, with its own proof library.

pub mod formal;

/// The most a counter counts to.
pub const LIMIT: u32 = 100;

/// A counter that stops at [`LIMIT`].
#[derive(Clone, Copy)]
pub struct Counter {
    /// How far the counter is.
    pub value: u32,
}

/// Which side of the limit a counter is on.
pub enum Side {
    /// Below the limit.
    Below,
    /// At the limit.
    At,
}

/// The counter one step further, or the same counter at the limit.
pub fn bump(c: Counter) -> Counter {
    if c.value < LIMIT {
        Counter { value: c.value + 1 }
    } else {
        c
    }
}

/// Which side of the limit the counter is on, or `None` past it.
pub fn side(c: Counter) -> Option<Side> {
    if c.value < LIMIT {
        Some(Side::Below)
    } else if c.value == LIMIT {
        Some(Side::At)
    } else {
        None
    }
}

/// Something with a number that names it.
pub trait Named {
    /// The number that names it.
    fn id(&self) -> u32;
}

/// A machine that a run steps.
pub trait Machine: Named {
    /// The state a run starts from.
    const START: u32;

    /// The state after one step from `state`.
    fn step(&self, state: u32) -> u32;

    /// The state after the first step.
    fn first(&self) -> u32 {
        self.step(Self::START)
    }
}

/// The state after two steps of the machine.
pub fn twice<M: Machine>(m: &M, state: u32) -> u32 {
    m.step(m.step(state))
}

/// The machine that stays where it is.
pub struct Idle;

impl Named for Idle {
    fn id(&self) -> u32 {
        0
    }
}

impl Machine for Idle {
    const START: u32 = 1;

    fn step(&self, state: u32) -> u32 {
        state
    }
}
