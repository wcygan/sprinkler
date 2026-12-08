#![no_std]
// Keep MIR free of closures and RangeInclusive trait calls for clean Charon/Aeneas extraction.
#![allow(
    clippy::collapsible_if,
    clippy::manual_abs_diff,
    clippy::manual_map,
    clippy::manual_range_contains
)]

pub mod bimodal;
pub mod correlate;
pub mod guardrails;
pub mod histogram;
pub mod pacer;
pub mod rx_classify;
pub mod sink;
pub mod sweep;
pub mod time;
pub mod wire;
