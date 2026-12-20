use super::Verdict;
use crate::{domain::Row, score, Budget, Counts, Cube, Error, Field, Problem, Scope};
use serde::Serialize;

#[derive(Debug, Serialize)]
pub struct Fill {
    pub case: String,
    /// Full binary configuration in field order, preserving every observed value.
    pub configuration: String,
    pub outcome: bool,
}

#[derive(Default, Debug, Serialize)]
pub struct Completion {
    pub consistency: Counts,
    pub fills: Vec<Fill>,
}

#[derive(Debug, Serialize)]
pub struct Stop {
    /// Any order is valid when the matching cases are fixed.
    pub outcome_cases: Vec<String>,
    pub yes_needed: u64,
    pub no_needed: u64,
}

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Decision {
    Inapplicable,
    InsufficientSupport,
    UncertainSupport,
    Supported {
        verdict: Verdict,
        lower: Completion,
        upper: Completion,
        stop: Option<Stop>,
    },
}

#[derive(Debug, Serialize)]
pub struct Support {
    pub min_matches: u64,
    pub max_matches: u64,
    pub optional_cases: Vec<String>,
    /// One packed (rule membership, outcome) pair per eligible ID in order.
    pub cells: Vec<u8>,
}

#[derive(Debug, Serialize)]
pub struct Inference {
    pub field: Field,
    pub support: Option<Support>,
    pub decision: Decision,
}

impl Inference {
    /// Lack of guaranteed support is a diagnostic, with no truth value.
    pub fn verdict(&self) -> Option<Verdict> {
        match &self.decision {
            Decision::Inapplicable => Some(Verdict::Inapplicable),
            Decision::Supported { verdict, .. } => Some(*verdict),
            Decision::InsufficientSupport | Decision::UncertainSupport => None,
        }
    }
}

/// Compile the terms once so every case uses the same masks and cost model.
enum RulePlan<'a> {
    Single(&'a Cube),
    Disjunction {
        terms: Vec<(u64, u64)>,
        mentioned: u64,
    },
}

impl<'a> RulePlan<'a> {
    fn new(rule: &'a [Cube]) -> Self {
        match rule {
            [term] => Self::Single(term),
            _ => Self::Disjunction {
                terms: rule.iter().map(|term| (term.mask, term.ones)).collect(),
                mentioned: rule.iter().fold(0, |all, term| all | term.mask),
            },
        }
    }

    /// Find a representative of each truth value using the same assignment
    /// throughout the disjunction, including repeated literals.
    fn alternatives(
        &self,
        row: Row<'_>,
        budget: &mut Budget,
    ) -> Result<(Option<u64>, Option<u64>), Error> {
        match self {
            Self::Single(term) => {
                budget.spend(1, "row completions")?;
                // Only unknown bits constrained by the cube affect its truth.
                let free = row.unknown & term.mask;
                if (row.bits ^ term.ones) & term.mask & !free != 0 {
                    return Ok((None, Some(row.bits)));
                }
                let hit = row.bits | (term.ones & free);
                let miss = (free != 0).then(|| hit ^ free.isolate_lowest_one());
                Ok((Some(hit), miss))
            }
            Self::Disjunction { terms, mentioned } => {
                let cost = terms.len().max(1) as u64;
                let fuel = budget.0 / cost;
                let free = row.unknown & mentioned;
                let answer = tyca_core::classify_assignments(terms, row.bits, free, fuel)
                    .ok_or(Error::Limit("row completions"))?;
                // Each assignment costs at most one scan of the rule.
                budget.0 -= (fuel - answer.left) * cost;
                Ok((answer.hit, answer.miss))
            }
        }
    }
}

impl Completion {
    fn extend(
        &mut self,
        row: Row<'_>,
        width: usize,
        hit: Option<u64>,
        miss: Option<u64>,
        upper: bool,
    ) -> Result<(), Error> {
        let y = row.outcome.unwrap_or(upper);
        // Add an optional match exactly when it helps this endpoint.
        let take = hit.is_some() && (miss.is_none() || y == upper);
        if take {
            self.consistency.add(y);
        }
        if row.unknown != 0 || row.outcome.is_none() {
            let assignment = if take { hit } else { miss };
            let bits = assignment.ok_or(Error::Invariant("no feasible assignment"))?;
            self.fills.push(Fill {
                case: row.id.to_owned(),
                configuration: format!("{bits:0width$b}"),
                outcome: y,
            });
        }
        Ok(())
    }
}

impl Problem {
    /// Sharp consistency extrema for independent binary unknowns. Each endpoint
    /// is attained by its returned assignments. No cross-case products are built.
    pub fn infer(&self, rule: &[Cube], budget: u64) -> Result<Inference, Error> {
        self.infer_with(rule, &mut Budget(budget))
    }

    pub(super) fn infer_with(
        &self,
        rule: &[Cube],
        budget: &mut Budget,
    ) -> Result<Inference, Error> {
        let data = self.prepare()?;
        score::check_rule(rule, data.width)?;
        let applicable = self.scope != Scope::All || data.field.outside.is_empty();
        if !applicable {
            return Ok(Inference {
                field: data.field,
                support: None,
                decision: Decision::Inapplicable,
            });
        }
        let plan = RulePlan::new(rule);
        let mut cells = Vec::with_capacity(data.rows.len());
        let mut optional_cases = Vec::new();
        let mut pending = Vec::new();
        let mut lower = Completion::default();
        let mut upper = Completion::default();
        for row in data.rows {
            let (hit, miss) = plan.alternatives(row, budget)?;
            let membership = match (hit.is_some(), miss.is_some()) {
                (false, true) => 0,
                (true, false) => 1,
                (true, true) => 2,
                (false, false) => return Err(Error::Invariant("no possible rule value")),
            };
            cells.push(3 * membership + row.outcome.map_or(2, u8::from));
            if hit.is_some() && miss.is_some() {
                optional_cases.push(row.id.to_owned());
            }
            if row.outcome.is_none() && miss.is_none() {
                pending.push(row.id.to_owned());
            }
            lower.extend(row, data.width, hit, miss, false)?;
            upper.extend(row, data.width, hit, miss, true)?;
        }
        let bounds = tyca_core::evidence(
            &cells,
            0,
            data.policy.numerator,
            data.policy.denominator,
            data.policy.min_support,
        );
        // Check the independently constructed witnesses against the extracted scan.
        if bounds.lower != (lower.consistency.hits, lower.consistency.support)
            || bounds.upper != (upper.consistency.hits, upper.consistency.support)
        {
            return Err(Error::Invariant("endpoint witness disagrees with evidence"));
        }
        let (min_matches, max_matches) = bounds.range;
        let code = bounds.code;
        let decision = match code {
            1 => Decision::InsufficientSupport,
            2 => Decision::UncertainSupport,
            3..=5 => {
                let verdict = match code {
                    3 => Verdict::Proved,
                    4 => Verdict::Refuted,
                    _ => Verdict::Underdetermined,
                };
                let stop = if verdict == Verdict::Underdetermined && min_matches == max_matches {
                    // In this branch hits_low < required <= hits_high <= u32::MAX.
                    let required = data.policy.required(min_matches);
                    Some(Stop {
                        outcome_cases: pending,
                        yes_needed: required - lower.consistency.hits,
                        no_needed: upper.consistency.hits - required + 1,
                    })
                } else {
                    None
                };
                Decision::Supported {
                    verdict,
                    lower,
                    upper,
                    stop,
                }
            }
            _ => return Err(Error::Invariant("unexpected decision")),
        };
        Ok(Inference {
            field: data.field,
            support: Some(Support {
                min_matches,
                max_matches,
                optional_cases,
                cells,
            }),
            decision,
        })
    }
}
