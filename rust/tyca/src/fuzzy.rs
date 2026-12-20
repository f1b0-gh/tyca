//! Exact six-place fuzzy membership, one declared applicability weight per case.
use crate::{score, search, Budget, Column, Cube, Error, Policy, Ratio};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

const SCALE: u32 = 1_000_000;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct Degree(u32);

impl TryFrom<String> for Degree {
    type Error = Error;
    fn try_from(s: String) -> Result<Self, Error> {
        let err =
            Error::Schema("expected a decimal string in [0,1] with at most six fractional digits");
        let (whole, frac) = s.split_once('.').unwrap_or((&s, ""));
        if !matches!(whole, "0" | "1")
            || s.ends_with('.')
            || frac.len() > 6
            || !frac.bytes().all(|d| d.is_ascii_digit())
        {
            return Err(err);
        }
        let mut v = if whole == "1" { 1 } else { 0 };
        for d in frac.bytes().chain(std::iter::repeat(b'0')).take(6) {
            v = v * 10 + u32::from(d - b'0');
        }
        if v > SCALE {
            return Err(err);
        }
        Ok(Self(v))
    }
}
impl From<Degree> for String {
    fn from(d: Degree) -> Self {
        if d.0 == SCALE {
            "1".into()
        } else if d.0 == 0 {
            "0".into()
        } else {
            format!("0.{:06}", d.0).trim_end_matches('0').into()
        }
    }
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Observation {
    pub id: String,
    pub values: Vec<Degree>,
    pub outcome: Degree,
    pub weight: Degree,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FuzzyProblem {
    pub version: String,
    pub conditions: Vec<Column>,
    pub outcome: Column,
    pub cases: Vec<Observation>,
    pub policy: Policy,
}

#[derive(Default)]
struct Mass {
    hits: i128,
    matched: i128,
    positive: i128,
    support: u64,
}

impl Mass {
    fn add(&mut self, x: u32, y: u32, weight: u32) {
        let (xy, wx, wy) = tyca_core::fuzzy_mass(x, y, weight);
        self.hits += i128::from(xy);
        self.matched += i128::from(wx);
        self.positive += i128::from(wy);
        self.support += u64::from(wx != 0);
    }
    fn score(self, p: Policy) -> WeightedScore {
        // At most (2^32 - 1) cases times 10^12 times a u32 cutoff component.
        let passes = (self.support >= p.min_support).then(|| {
            self.hits * i128::from(p.denominator) >= self.matched * i128::from(p.numerator)
        });
        WeightedScore {
            support: self.support,
            consistency: Ratio::new(self.hits, self.matched),
            coverage: Ratio::new(self.hits, self.positive),
            passes,
        }
    }
}

#[derive(Debug, Serialize)]
pub struct WeightedScore {
    pub support: u64,
    pub consistency: Option<Ratio>,
    pub coverage: Option<Ratio>,
    pub passes: Option<bool>,
}
#[derive(Debug, Serialize)]
pub struct Comparison {
    pub standard: WeightedScore,
    pub weighted: WeightedScore,
    pub delta: Option<Ratio>,
    pub crossing: Option<bool>,
}
#[derive(Debug, Serialize)]
pub struct OrderCheck {
    pub condition: String,
    pub comparable: bool,
    pub inversion: Option<[String; 2]>,
}
#[derive(Debug, Serialize)]
pub struct FuzzyReport {
    pub score: Comparison,
    pub order: Vec<OrderCheck>,
    pub excluded: Vec<String>,
}
#[derive(Debug, Serialize)]
pub struct FuzzyMinimum {
    pub term: Cube,
    pub score: Comparison,
}

fn membership(term: Cube, values: &[Degree]) -> u32 {
    let mut x = SCALE;
    for (j, &Degree(v)) in values.iter().rev().enumerate() {
        let bit = 1 << j;
        if term.mask & bit != 0 {
            x = x.min(if term.ones & bit == 0 { SCALE - v } else { v });
        }
    }
    x
}

impl FuzzyProblem {
    fn validate(&self) -> Result<(), Error> {
        self.policy.validate()?;
        if !(1..=63).contains(&self.conditions.len()) {
            return Err(Error::Width);
        }
        if self.version.trim().is_empty() || self.cases.len() > u32::MAX as usize {
            return Err(Error::Schema("missing version or excessive case count"));
        }
        let mut names = BTreeSet::new();
        for c in self.conditions.iter().chain([&self.outcome]) {
            if c.name.trim().is_empty() || c.source.trim().is_empty() || !names.insert(&c.name) {
                return Err(Error::Schema("invalid fuzzy declaration"));
            }
        }
        let mut ids = BTreeSet::new();
        for r in &self.cases {
            if r.id.trim().is_empty() || !ids.insert(&r.id) {
                return Err(Error::Identifier {
                    kind: "case",
                    name: r.id.clone(),
                });
            }
            if r.values.len() != self.conditions.len() {
                return Err(Error::RowWidth(r.id.clone()));
            }
        }
        Ok(())
    }

    fn evaluate(&self, rule: &[Cube]) -> Result<Comparison, Error> {
        let (mut standard, mut weighted) = (Mass::default(), Mass::default());
        for case in &self.cases {
            let x = rule
                .iter()
                .map(|&term| membership(term, &case.values))
                .max()
                .unwrap_or(0);
            standard.add(x, case.outcome.0, SCALE);
            weighted.add(x, case.outcome.0, case.weight.0);
        }
        let standard = standard.score(self.policy);
        let weighted = weighted.score(self.policy);
        let delta = Ratio::difference(standard.consistency, weighted.consistency)?;
        let crossing = standard.passes.zip(weighted.passes).map(|(x, y)| x != y);
        Ok(Comparison {
            standard,
            weighted,
            delta,
            crossing,
        })
    }

    /// Check all strict membership comparisons, respecting ties.
    fn order(&self, i: usize) -> OrderCheck {
        let mut sorted: Vec<_> = self.cases.iter().collect();
        sorted.sort_by_key(|r| (r.values[i].0, r.weight.0));
        let comparable = sorted
            .first()
            .zip(sorted.last())
            .is_some_and(|(x, y)| x.values[i] != y.values[i]);
        let inversion = sorted
            .windows(2)
            .find(|p| p[0].weight.0 > p[1].weight.0)
            .map(|p| [p[0].id.clone(), p[1].id.clone()]);
        OrderCheck {
            condition: self.conditions[i].name.clone(),
            comparable,
            inversion,
        }
    }

    pub fn score(&self, rule: &[Cube]) -> Result<FuzzyReport, Error> {
        self.validate()?;
        score::check_rule(rule, self.conditions.len())?;
        let score = self.evaluate(rule)?;
        let order = (0..self.conditions.len()).map(|i| self.order(i)).collect();
        let excluded = self
            .cases
            .iter()
            .filter(|r| r.weight.0 == 0)
            .map(|r| r.id.clone())
            .collect();
        Ok(FuzzyReport {
            score,
            order,
            excluded,
        })
    }

    pub fn search(&self, budget: u64) -> Result<Vec<FuzzyMinimum>, Error> {
        self.validate()?;
        search::equalities(
            &vec![2; self.conditions.len()],
            self.cases.len(),
            Budget(budget),
            |word| {
                let text: String = word
                    .iter()
                    .map(|v| match v {
                        None => '-',
                        Some(0) => '0',
                        Some(_) => '1',
                    })
                    .collect();
                let term = text.parse()?;
                let score = self.evaluate(&[term])?;
                Ok((score.weighted.passes == Some(true)).then_some(FuzzyMinimum { term, score }))
            },
        )
    }
}
