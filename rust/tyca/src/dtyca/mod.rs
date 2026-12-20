//! Two evidence models: independent missing measurements and jointly constrained margins.
mod claims;
pub use claims::{Certification, Entry, Extension, Group, Register, Witnesses};
mod infer;
mod refit;
mod research;
pub use infer::{Completion, Decision, Fill, Inference, Stop, Support};
pub use refit::{Audit, Block, Interval, Release, Witness};
pub use research::{
    Design, Event, Finding, History, Measurement, Operation, Scenario, Step, Strategy,
};
use serde::Serialize;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Proved,
    Refuted,
    Underdetermined,
    Inapplicable,
}
