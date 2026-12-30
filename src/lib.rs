//! cargo lawful: find, extract and prove the implementations of Lawful* traits and the laws of a Cargo workspace.

pub mod assumptions;
pub mod audit;
pub mod auditing;
pub mod changes;
pub mod cli;
pub mod config;
pub mod derive;
pub mod error;
pub mod extraction;
pub mod initialize;
pub mod lean;
pub mod lint;
pub mod linters;
pub mod models;
pub mod patterns;
pub mod proofs;
pub mod reducing;
pub mod rustdoc;
pub mod scaffold;
pub mod specs;
pub mod steps;
pub mod store;
pub mod term;
pub mod tools;
