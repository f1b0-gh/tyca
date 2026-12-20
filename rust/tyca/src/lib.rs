//! Field-preserving TYCA computation and evidence-based DTYCA inference.
//! All commands take the same checked policy. See the worked JSON requests in examples/.
pub mod audit;
pub mod csv;
mod domain;
mod exact;
mod record;
pub use exact::Ratio;
pub use record::{Record, RecordError, MAX_BYTES};
pub use tyca_core::decide_bytes;
pub mod dtyca;
pub mod fuzzy;
pub mod mv;
mod score;
mod search;

pub use domain::{Case, Column, Exclusion, Field, Problem, Regime, Scope, Study, Typing, Value};
pub use score::{Counts, Cube, Policy, Score};
pub use search::{Fit, Minimum, ObservedCover, Search};
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Malformed evidence and computational limits are separate from scientific verdicts.
#[derive(Debug, PartialEq, Eq, Error)]
pub enum Error {
    #[error("missing or duplicate {kind}: {name:?}")]
    Identifier { kind: &'static str, name: String },
    #[error("unknown column {0:?}")]
    UnknownColumn(String),
    #[error("invalid number of conditions (expected 1..=63)")]
    Width,
    #[error("wrong number of values in case {0:?}")]
    RowWidth(String),
    #[error("expected field-width 0/1/- patterns")]
    Rule,
    #[error("expected 0 <= numerator <= denominator, positive denominator and minimum support")]
    Policy,
    #[error("target contains inapplicable observations: {0:?}")]
    Inapplicable(Vec<Exclusion>),
    #[error("configuration {cell} has only {count} observations")]
    Unsupported { cell: usize, count: u64 },
    #[error("invalid cube dimensions, target bits, or source counts")]
    Shape,
    #[error("invalid declaration: {0}")]
    Schema(&'static str),
    #[error("reported totals have no joint completion")]
    Inconsistent,
    #[error("work limit reached for {0}")]
    Limit(&'static str),
    #[error("internal invariant failed: {0}")]
    Invariant(&'static str),
}

/// No partial results are returned when the requested computation exceeds the budget.
struct Budget(u64);
impl Budget {
    fn spend(&mut self, n: usize, task: &'static str) -> Result<(), Error> {
        self.0 = tyca_core::charge(self.0, n as u64).ok_or(Error::Limit(task))?;
        Ok(())
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum Request {
    ImportCsv {
        schema: csv::CsvSchema,
        csv: String,
    },
    Design {
        problem: Problem,
        rule: Vec<Cube>,
        budget: u64,
    },
    History {
        problem: Problem,
        rule: Vec<Cube>,
        events: Vec<dtyca::Event>,
        budget: u64,
    },
    Recode {
        problem: mv::MultiProblem,
        predicates: Vec<Option<Vec<String>>>,
        budget: u64,
    },
    Cover {
        problem: Problem,
        budget: u64,
    },
    Audit {
        problem: Problem,
        rule: Vec<Cube>,
        declaration: audit::Declaration,
    },
    Certify {
        problem: Problem,
        term: Cube,
    },
    Extend {
        problem: Problem,
        source: Vec<String>,
        rule: Vec<Cube>,
        budget: u64,
    },
    Register {
        problem: Problem,
        groups: Vec<dtyca::Group>,
        rules: Vec<Vec<Cube>>,
        budget: u64,
    },
    Mv {
        problem: mv::MultiProblem,
        term: Vec<Option<String>>,
        budget: u64,
    },
    MvSearch {
        problem: mv::MultiProblem,
        budget: u64,
    },
    Fuzzy {
        problem: fuzzy::FuzzyProblem,
        rule: Vec<Cube>,
    },
    FuzzySearch {
        problem: fuzzy::FuzzyProblem,
        budget: u64,
    },
    Inspect {
        problem: Problem,
    },
    Score {
        problem: Problem,
        rule: Vec<Cube>,
    },
    Search {
        problem: Problem,
        budget: u64,
    },
    Fit {
        problem: Problem,
        budget: u64,
    },
    Infer {
        problem: Problem,
        rule: Vec<Cube>,
        budget: u64,
    },
    Refit {
        release: dtyca::Release,
    },
}

#[derive(Debug, Serialize)]
#[serde(tag = "op", content = "result", rename_all = "snake_case")]
pub enum Report {
    ImportCsv(Box<csv::Imported>),
    Design(dtyca::Design),
    History(Box<dtyca::History>),
    Recode(Box<mv::MultiReport>),
    Cover(ObservedCover),
    Audit(Box<audit::Check>),
    Certify(dtyca::Certification),
    Extend(Box<dtyca::Extension>),
    Register(dtyca::Register),
    Mv(Box<mv::MultiReport>),
    MvSearch(Vec<mv::MultiMinimum>),
    Fuzzy(fuzzy::FuzzyReport),
    FuzzySearch(Vec<fuzzy::FuzzyMinimum>),
    Inspect(Field),
    Score(Score),
    Search(Search),
    Fit(Fit),
    Infer(dtyca::Inference),
    Refit(dtyca::Audit),
}

impl Request {
    pub fn run(&self) -> Result<Report, Error> {
        match self {
            Self::ImportCsv { schema, csv } => {
                schema.parse(csv).map(Box::new).map(Report::ImportCsv)
            }
            Self::Design {
                problem,
                rule,
                budget,
            } => problem.design(rule, *budget).map(Report::Design),
            Self::History {
                problem,
                rule,
                events,
                budget,
            } => problem
                .history(rule, events, *budget)
                .map(Box::new)
                .map(Report::History),
            Self::Recode {
                problem,
                predicates,
                budget,
            } => {
                let terms: Vec<_> = predicates.iter().map(Option::as_deref).collect();
                problem
                    .recode(&terms, *budget)
                    .map(Box::new)
                    .map(Report::Recode)
            }
            Self::Cover { problem, budget } => problem.cover(*budget).map(Report::Cover),
            Self::Audit {
                problem,
                rule,
                declaration,
            } => problem
                .audit(rule, declaration)
                .map(Box::new)
                .map(Report::Audit),
            Self::Certify { problem, term } => problem.certify(*term).map(Report::Certify),
            Self::Extend {
                problem,
                source,
                rule,
                budget,
            } => problem
                .extend(source, rule, *budget)
                .map(Box::new)
                .map(Report::Extend),
            Self::Register {
                problem,
                groups,
                rules,
                budget,
            } => problem
                .register(groups, rules, *budget)
                .map(Report::Register),
            Self::Mv {
                problem,
                term,
                budget,
            } => problem.analyse(term, *budget).map(Box::new).map(Report::Mv),
            Self::MvSearch { problem, budget } => problem.search(*budget).map(Report::MvSearch),
            Self::Fuzzy { problem, rule } => problem.score(rule).map(Report::Fuzzy),
            Self::FuzzySearch { problem, budget } => {
                problem.search(*budget).map(Report::FuzzySearch)
            }
            Self::Inspect { problem } => problem.inspect().map(Report::Inspect),
            Self::Score { problem, rule } => problem.score(rule).map(Report::Score),
            Self::Search { problem, budget } => problem.search(*budget).map(Report::Search),
            Self::Fit { problem, budget } => problem.fit(*budget).map(Report::Fit),
            Self::Infer {
                problem,
                rule,
                budget,
            } => problem.infer(rule, *budget).map(Report::Infer),
            Self::Refit { release } => release.audit().map(Report::Refit),
        }
    }
}
