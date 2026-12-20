//! Evidence for a literal, a nested extension and a partition of the study.
//! All comparisons use the same schema, rule, outcome and policy.
use super::{Inference, Verdict};
use crate::{score, Budget, Cube, Error, Exclusion, Problem, Scope};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Serialize)]
pub struct Witnesses {
    /// A matching negative for this literal considered alone.
    pub alone_fails: Option<String>,
    /// A negative admitted by deleting this literal from the term.
    pub deletion_fails: Option<String>,
    pub inus: bool,
}

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Certification {
    Inapplicable {
        outside: Vec<Exclusion>,
    },
    Incomplete {
        missing: Vec<Exclusion>,
    },
    InsufficientSupport {
        matched: Vec<String>,
    },
    Counterexample {
        cases: Vec<String>,
    },
    Certified {
        support: Vec<String>,
        outside_success: Option<String>,
        literals: BTreeMap<String, Witnesses>,
        irredundant: bool,
    },
}

impl Problem {
    /// Exact sufficiency and the INUS witnesses for each constrained literal.
    /// No complete-case dropping is allowed on the declared evaluation field.
    pub fn certify(&self, term: Cube) -> Result<Certification, Error> {
        let data = self.prepare()?;
        score::check_rule(&[term], data.width)?;
        if self.policy.numerator != self.policy.denominator {
            return Err(Error::Schema("certification requires an exact cutoff"));
        }
        if self.scope == Scope::All && !data.field.outside.is_empty() {
            return Ok(Certification::Inapplicable {
                outside: data.field.outside,
            });
        }
        if !data.field.missing.is_empty() {
            return Ok(Certification::Incomplete {
                missing: data.field.missing,
            });
        }
        let mut support = Vec::new();
        let mut cases = Vec::new();
        let mut outside_success = None;
        for r in &data.rows {
            if term.accepts(r.bits) {
                support.push(r.id.to_owned());
                if r.outcome == Some(false) {
                    cases.push(r.id.to_owned());
                }
            } else if r.outcome == Some(true) && outside_success.is_none() {
                outside_success = Some(r.id.to_owned());
            }
        }
        if (support.len() as u64) < self.policy.min_support {
            return Ok(Certification::InsufficientSupport { matched: support });
        }
        if !cases.is_empty() {
            return Ok(Certification::Counterexample { cases });
        }
        let mut literals = BTreeMap::new();
        for (i, column) in self.field.iter().rev().enumerate() {
            let bit = 1 << i;
            if term.mask & bit == 0 {
                continue;
            }
            let failure = |mask| {
                data.rows
                    .iter()
                    .find(|r| r.outcome == Some(false) && (r.bits ^ term.ones) & mask == 0)
                    .map(|r| r.id.to_owned())
            };
            let alone_fails = failure(bit);
            let deletion_fails = failure(term.mask ^ bit);
            let inus =
                alone_fails.is_some() && deletion_fails.is_some() && outside_success.is_some();
            literals.insert(
                column.clone(),
                Witnesses {
                    alone_fails,
                    deletion_fails,
                    inus,
                },
            );
        }
        let irredundant = literals.values().all(|w| w.deletion_fails.is_some());
        Ok(Certification::Certified {
            support,
            outside_success,
            literals,
            irredundant,
        })
    }

    fn restrict_to(&self, ids: &[String]) -> Result<Self, Error> {
        let selected: BTreeSet<_> = ids.iter().collect();
        if selected.is_empty() || selected.len() != ids.len() {
            return Err(Error::Schema("empty population or repeated case ID"));
        }
        let mut subset = self.clone();
        subset.study.cases.retain(|c| selected.contains(&c.id));
        if subset.study.cases.len() != ids.len() {
            return Err(Error::Schema("unknown case in population"));
        }
        Ok(subset)
    }

    pub fn extend(
        &self,
        source: &[String],
        rule: &[Cube],
        budget: u64,
    ) -> Result<Extension, Error> {
        let mut work = Budget(budget);
        let target = self.infer_with(rule, &mut work)?;
        let local = self.restrict_to(source)?.infer_with(rule, &mut work)?;
        let preserved = (local.verdict() == Some(Verdict::Proved))
            .then(|| target.verdict())
            .flatten();
        Ok(Extension {
            local,
            target,
            preserved,
        })
    }

    /// The groups must be a named partition. Compute each assessment once and
    /// let the directional obligations reference these results by index.
    pub fn register(
        &self,
        groups: &[Group],
        rules: &[Vec<Cube>],
        budget: u64,
    ) -> Result<Register, Error> {
        self.inspect()?;
        if groups.len() < 2 || rules.is_empty() || self.scope != Scope::All {
            return Err(Error::Schema(
                "replication needs scope all, two or more groups and a rule",
            ));
        }
        let mut work = Budget(budget);
        let n = groups.len();
        let total = n
            .checked_mul(n - 1)
            .and_then(|x| x.checked_mul(rules.len()))
            .ok_or(Error::Limit("replication pairs"))?;
        work.spend(total, "replication pairs")?;
        let mut seen = BTreeSet::new();
        let mut names = BTreeSet::new();
        for g in groups {
            if g.name.trim().is_empty()
                || !names.insert(&g.name)
                || g.cases.is_empty()
                || g.cases.iter().any(|c| !seen.insert(c))
            {
                return Err(Error::Schema("empty, repeated or overlapping group"));
            }
        }
        if seen.len() != self.study.cases.len() {
            return Err(Error::Schema("groups do not partition the study"));
        }
        let mut assessments = Vec::new();
        for group in groups {
            work.spend(self.study.cases.len(), "partition selection")?;
            let sub = self.restrict_to(&group.cases)?;
            for rule in rules {
                assessments.push(sub.infer_with(rule, &mut work)?);
            }
        }
        let mut entries = Vec::new();
        let mut all_resolved = true;
        let mut all_replicated = true;
        for i in 0..n {
            for j in 0..n {
                if i == j {
                    continue;
                }
                for rule in 0..rules.len() {
                    let source = i * rules.len() + rule;
                    let target = j * rules.len() + rule;
                    let a = assessments[source].verdict();
                    let b = assessments[target].verdict();
                    let replicated = a == Some(Verdict::Proved) && b == Some(Verdict::Proved);
                    all_resolved &= matches!(b, Some(Verdict::Proved | Verdict::Refuted));
                    all_replicated &= replicated;
                    entries.push(Entry {
                        source,
                        target,
                        replicated,
                    });
                }
            }
        }
        Ok(Register {
            assessments,
            entries,
            all_resolved,
            all_replicated,
        })
    }
}

#[derive(Debug, Serialize)]
pub struct Extension {
    pub local: Inference,
    pub target: Inference,
    /// Absent unless the source claim is proved and target support is classified.
    pub preserved: Option<Verdict>,
}
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Group {
    pub name: String,
    pub cases: Vec<String>,
}
#[derive(Debug, Serialize)]
pub struct Entry {
    pub source: usize,
    pub target: usize,
    pub replicated: bool,
}
#[derive(Debug, Serialize)]
pub struct Register {
    pub assessments: Vec<Inference>,
    pub entries: Vec<Entry>,
    pub all_resolved: bool,
    pub all_replicated: bool,
}
