//! Questions and histories on independent, binary measurements. Each response
//! is one truthful bit. The threshold, scope and outcome remain fixed.
use super::{Decision, Inference, Stop, Verdict};
use crate::domain::Lookup;
use crate::{Budget, Cube, Error, Problem, Value};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Finding {
    Proved,
    Refuted,
    Inapplicable,
    InsufficientSupport,
    UncertainSupport,
    Underdetermined,
}
impl Inference {
    pub fn finding(&self) -> Finding {
        match self.verdict() {
            Some(Verdict::Inapplicable) => Finding::Inapplicable,
            Some(Verdict::Proved) => Finding::Proved,
            Some(Verdict::Refuted) => Finding::Refuted,
            Some(Verdict::Underdetermined) => Finding::Underdetermined,
            None if matches!(self.decision, Decision::InsufficientSupport) => {
                Finding::InsufficientSupport
            }
            None => Finding::UncertainSupport,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
#[serde(deny_unknown_fields)]
pub struct Measurement {
    pub case: String,
    pub column: String,
}

#[derive(Debug, Serialize)]
pub struct Design {
    pub initial: Finding,
    pub worst_case: usize,
    pub strategy: Strategy,
}

#[derive(Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Strategy {
    Decided {
        finding: Finding,
    },
    Count {
        stop: Stop,
    },
    Ask {
        measurement: Measurement,
        zero: Box<Strategy>,
        one: Box<Strategy>,
    },
}

#[derive(Clone, Copy)]
struct Location {
    case: usize,
    column: Option<usize>,
}
impl Location {
    fn cell<'a>(&self, p: &'a mut Problem) -> &'a mut Value {
        let r = &mut p.study.cases[self.case];
        match self.column {
            Some(j) => &mut r.values[j],
            None => &mut r.outcome,
        }
    }
    fn name(self, p: &Problem) -> Measurement {
        let name = match self.column {
            Some(j) => &p.study.conditions[j].name,
            None => &p.study.outcome.name,
        };
        Measurement {
            case: p.study.cases[self.case].id.clone(),
            column: name.clone(),
        }
    }
}

#[derive(Clone, Copy)]
enum Action {
    Leaf(Finding),
    Branch(usize),
}
type State = (usize, usize);

struct Planner<'a> {
    rule: &'a [Cube],
    variables: Vec<Location>,
    memo: BTreeMap<State, (usize, Action)>,
    work: Budget,
}
impl Planner<'_> {
    /// State is the set of asked bits and its subset of yes answers. Only
    /// choice and cost are memoized. Emit the selected tree once at the end.
    fn solve(&mut self, p: &mut Problem, (asked, yes): State) -> Result<usize, Error> {
        self.work.spend(1, "design branch")?;
        if let Some((cost, _)) = self.memo.get(&(asked, yes)) {
            return Ok(*cost);
        }
        self.work.spend(p.study.cases.len(), "design field")?;
        let finding = p.infer_with(self.rule, &mut self.work)?.finding();
        let mut result = (0, Action::Leaf(finding));
        if matches!(
            finding,
            Finding::Underdetermined | Finding::UncertainSupport
        ) {
            let mut best = None;
            for i in 0..self.variables.len() {
                let bit = 1 << i;
                if asked & bit != 0 {
                    continue;
                }
                let loc = self.variables[i];
                *loc.cell(p) = Value::Zero;
                let no = self.solve(p, (asked | bit, yes))?;
                *loc.cell(p) = Value::One;
                let positive = self.solve(p, (asked | bit, yes | bit))?;
                *loc.cell(p) = Value::Unknown;
                let cost = 1 + no.max(positive);
                if best.is_none_or(|(c, _)| cost < c) {
                    best = Some((cost, Action::Branch(i)));
                }
                if cost == 1 {
                    break;
                }
            }
            result = best.ok_or(Error::Invariant("no remaining decision question"))?;
        }
        self.memo.insert((asked, yes), result);
        Ok(result.0)
    }
    fn emit(&self, p: &Problem, (asked, yes): State) -> Result<Strategy, Error> {
        match self
            .memo
            .get(&(asked, yes))
            .ok_or(Error::Invariant("incomplete strategy"))?
            .1
        {
            Action::Leaf(finding) => Ok(Strategy::Decided { finding }),
            Action::Branch(i) => {
                let bit = 1 << i;
                Ok(Strategy::Ask {
                    measurement: self.variables[i].name(p),
                    zero: Box::new(self.emit(p, (asked | bit, yes))?),
                    one: Box::new(self.emit(p, (asked | bit, yes | bit))?),
                })
            }
        }
    }
}

impl Problem {
    /// Minimum worst-case number of individual measurements to resolve either
    /// the claim or the absence of support. No unapproved filling of outside cells.
    pub fn design(&self, rule: &[Cube], budget: u64) -> Result<Design, Error> {
        let mut work = Budget(budget);
        let inf = self.infer_with(rule, &mut work)?;
        let initial = inf.finding();
        if let Decision::Supported {
            stop: Some(stop), ..
        } = inf.decision
        {
            return Ok(Design {
                initial,
                worst_case: stop.outcome_cases.len(),
                strategy: Strategy::Count { stop },
            });
        }
        if !matches!(
            initial,
            Finding::Underdetermined | Finding::UncertainSupport
        ) {
            return Ok(Design {
                initial,
                worst_case: 0,
                strategy: Strategy::Decided { finding: initial },
            });
        }
        let eligible: BTreeSet<_> = inf.field.eligible.iter().collect();
        let relevant = rule.iter().fold(0, |mask, t| mask | t.mask);
        let mut variables = Vec::new();
        let mut lookup = Lookup::default();
        for (case, r) in self.study.cases.iter().enumerate() {
            if !eligible.contains(&r.id) {
                continue;
            }
            for (j, name) in self.field.iter().rev().enumerate() {
                if relevant & (1 << j) == 0 {
                    continue;
                }
                let column = lookup.column(&self.study, name)?;
                if r.values[column] == Value::Unknown {
                    variables.push(Location {
                        case,
                        column: Some(column),
                    });
                }
            }
            if r.outcome == Value::Unknown {
                variables.push(Location { case, column: None });
            }
            if variables.len() > 12 {
                return Err(Error::Limit("at most 12 unknown cells for adaptive design"));
            }
        }
        let mut planner = Planner {
            rule,
            variables,
            memo: BTreeMap::new(),
            work,
        };
        let worst_case = planner.solve(&mut self.clone(), (0, 0))?;
        Ok(Design {
            initial,
            worst_case,
            strategy: planner.emit(self, (0, 0))?,
        })
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Event {
    pub id: String,

    pub operation: Operation,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Operation {
    Observe {
        measurement: Measurement,
        value: bool,
    },
    Withdraw {
        previous: String,
    },
    Correct {
        previous: String,
        value: bool,
    },
    Announce {
        claim: Finding,
    },
    /// Analyse every joint withdrawal at this point without changing the log.
    Explain {},
}

/// One partition of the live event IDs. Minimality is by set inclusion,
/// relative to the actual finding and the fixed initial observations.
#[derive(Debug, Serialize, PartialEq, Eq)]
pub struct Scenario {
    pub retained: Vec<String>,
    pub withdrawn: Vec<String>,
    pub finding: Finding,
    pub minimal_support: bool,
    pub minimal_withdrawal: bool,
}

#[derive(Debug, Serialize)]
pub struct Step {
    pub event: String,
    pub finding: Finding,
    pub justified: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub scenarios: Option<Vec<Scenario>>,
}
#[derive(Debug, Serialize)]
pub struct History {
    pub initial: Finding,
    pub steps: Vec<Step>,
    pub current: Inference,
}

/// For each mask, propagate existence of a qualifying subset from its
/// immediate predecessors. The finding itself need not be monotone.
fn minimal_sets(size: usize, qualifies: impl Fn(usize) -> bool) -> Vec<bool> {
    let mut contains = vec![false; size];
    let mut minimal = vec![false; size];
    for mask in 0..size {
        let mut bits = mask;
        while bits != 0 {
            let bit = 1 << bits.trailing_zeros();
            if contains[mask ^ bit] {
                contains[mask] = true;
                break;
            }
            bits ^= bit;
        }
        if !contains[mask] && qualifies(mask) {
            contains[mask] = true;
            minimal[mask] = true;
        }
    }
    minimal
}

fn scenarios(
    current: &Problem,
    rule: &[Cube],
    live: &BTreeMap<&str, Location>,
    actual: Finding,
    work: &mut Budget,
    space: &mut Budget,
) -> Result<Vec<Scenario>, Error> {
    if live.len() > 12 {
        return Err(Error::Limit("at most 12 live observations per explanation"));
    }
    let size = 1usize << live.len();
    // Account for repeated identifiers across all explanations before copying.
    for id in live.keys() {
        space.spend(id.len().saturating_mul(size), "history explanation IDs")?;
    }
    space.spend(256 * size, "history explanation rows")?;
    let mut findings = Vec::with_capacity(size);
    // Keep one working copy. Every trial resets all live cells from the
    // snapshot so that no hypothetical withdrawal affects a later trial.
    let mut alternative = current.clone();
    let cells: Vec<_> = live
        .values()
        .rev()
        .map(|&loc| (loc, *loc.cell(&mut alternative)))
        .collect();
    for mask in 0..size {
        work.spend(1 + live.len() + current.study.cases.len(), "withdrawal")?;
        for (i, &(loc, original)) in cells.iter().enumerate() {
            *loc.cell(&mut alternative) = if mask & (1 << i) == 0 {
                original
            } else {
                Value::Unknown
            };
        }
        findings.push(alternative.infer_with(rule, work)?.finding());
    }
    let full = size - 1;
    let losses = minimal_sets(size, |removed| findings[removed] != actual);
    let supports = minimal_sets(size, |kept| findings[full ^ kept] == actual);
    let mut result = Vec::with_capacity(size);
    for (mask, finding) in findings.into_iter().enumerate() {
        let mut retained = Vec::new();
        let mut withdrawn = Vec::new();
        for (i, id) in live.keys().enumerate() {
            if mask & (1 << (live.len() - 1 - i)) == 0 {
                retained.push((*id).to_owned());
            } else {
                withdrawn.push((*id).to_owned());
            }
        }
        result.push(Scenario {
            retained,
            withdrawn,
            finding,
            minimal_support: supports[full ^ mask],
            minimal_withdrawal: losses[mask],
        });
    }
    Ok(result)
}

impl Problem {
    /// Only measurements unknown in the initial dataset may be updated.
    /// A correction supersedes the prior ID, which can never be reused.
    pub fn history(&self, rule: &[Cube], events: &[Event], budget: u64) -> Result<History, Error> {
        let mut work = Budget(budget);
        let mut current = self.infer_with(rule, &mut work)?;
        let initial = current.finding();
        let mut p = self.clone();
        let mut seen = BTreeSet::new();
        let mut live = BTreeMap::new();
        let mut space = Budget(16 * 1024 * 1024);
        let mut lookup = Lookup::default();
        let mut steps = Vec::new();
        let value = |x: bool| if x { Value::One } else { Value::Zero };
        for event in events {
            work.spend(1, "history")?;
            if event.id.trim().is_empty() || !seen.insert(&event.id) {
                return Err(Error::Identifier {
                    kind: "event",
                    name: event.id.clone(),
                });
            }
            let mut justified = None;
            let mut explanation = None;
            match &event.operation {
                Operation::Observe {
                    measurement,
                    value: v,
                } => {
                    let case = lookup
                        .find(
                            p.study.cases.iter().map(|r| r.id.as_str()),
                            &measurement.case,
                        )
                        .ok_or(Error::Schema("unknown case in observation"))?;
                    let column = if measurement.column == p.study.outcome.name {
                        None
                    } else if !p.field.contains(&measurement.column) {
                        return Err(Error::UnknownColumn(measurement.column.clone()));
                    } else {
                        Some(lookup.column(&p.study, &measurement.column)?)
                    };
                    let loc = Location { case, column };
                    if *loc.cell(&mut p) != Value::Unknown {
                        return Err(Error::Schema("observation requires an unknown cell"));
                    }
                    *loc.cell(&mut p) = value(*v);
                    live.insert(event.id.as_str(), loc);
                }
                Operation::Withdraw { previous } | Operation::Correct { previous, .. } => {
                    let loc = live
                        .remove(previous.as_str())
                        .ok_or(Error::Schema("stale or absent evidence ID"))?;
                    if let Operation::Correct { value: v, .. } = &event.operation {
                        *loc.cell(&mut p) = value(*v);
                        live.insert(event.id.as_str(), loc);
                    } else {
                        *loc.cell(&mut p) = Value::Unknown;
                    }
                }
                Operation::Announce { claim } => justified = Some(*claim == current.finding()),
                Operation::Explain {} => {
                    explanation = Some(scenarios(
                        &p,
                        rule,
                        &live,
                        current.finding(),
                        &mut work,
                        &mut space,
                    )?);
                }
            }
            if justified.is_none() && explanation.is_none() {
                work.spend(p.study.cases.len(), "historical field")?;
                current = p.infer_with(rule, &mut work)?;
            }
            steps.push(Step {
                event: event.id.clone(),
                finding: current.finding(),
                justified,
                scenarios: explanation,
            });
        }
        Ok(History {
            initial,
            steps,
            current,
        })
    }
}
