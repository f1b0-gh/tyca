use crate::{domain::Prepared, Error, Field, Problem};
use serde::{Deserialize, Serialize};
use std::str::FromStr;

/// Inclusive rational cutoff and minimum number of matched observations.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Policy {
    pub numerator: u32,
    pub denominator: u32,
    pub min_support: u64,
}

impl Policy {
    pub(crate) fn validate(self) -> Result<(), Error> {
        if self.denominator == 0 || self.numerator > self.denominator || self.min_support == 0 {
            return Err(Error::Policy);
        }
        Ok(())
    }

    pub(crate) fn required(self, n: u64) -> u64 {
        // A validated policy has p <= q and q > 0, so the ceiling is at most n.
        let p = u128::from(self.numerator);
        let q = u128::from(self.denominator);
        (u128::from(n) * p).div_ceil(q) as u64
    }

    pub(crate) fn passes(self, c: Counts) -> bool {
        c.support >= self.min_support
            && tyca_core::meets(c.hits, c.support, self.numerator, self.denominator)
    }
}

/// A conjunction in declared field order. '-' is unconstrained within that field.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct Cube {
    pub(crate) width: usize,
    pub(crate) mask: u64,
    pub(crate) ones: u64,
}

impl FromStr for Cube {
    type Err = Error;
    fn from_str(s: &str) -> Result<Self, Error> {
        if !(1..=63).contains(&s.len()) {
            return Err(Error::Rule);
        }
        let mut mask = 0;
        let mut ones = 0;
        for byte in s.bytes() {
            mask <<= 1;
            ones <<= 1;
            match byte {
                b'-' => (),
                b'0' => mask |= 1,
                b'1' => {
                    mask |= 1;
                    ones |= 1;
                }
                _ => return Err(Error::Rule),
            }
        }
        Ok(Self {
            width: s.len(),
            mask,
            ones,
        })
    }
}

impl TryFrom<String> for Cube {
    type Error = Error;
    fn try_from(value: String) -> Result<Self, Error> {
        value.parse()
    }
}

impl From<Cube> for String {
    fn from(c: Cube) -> Self {
        (0..c.width)
            .rev()
            .map(|j| {
                if c.mask & (1 << j) == 0 {
                    '-'
                } else if c.ones & (1 << j) == 0 {
                    '0'
                } else {
                    '1'
                }
            })
            .collect()
    }
}

impl Cube {
    pub(crate) fn accepts(self, bits: u64) -> bool {
        bits & self.mask == self.ones
    }
    pub(crate) fn generalises(self, other: Self) -> bool {
        self.mask & other.mask == self.mask && self.accepts(other.ones)
    }
}

pub(crate) fn check_rule(rule: &[Cube], width: usize) -> Result<(), Error> {
    if rule.iter().any(|term| term.width != width) {
        return Err(Error::Rule);
    }
    Ok(())
}

pub(crate) fn matches(rule: &[Cube], bits: u64) -> bool {
    rule.iter().any(|term| term.accepts(bits))
}

/// A truth-table row, or the numerator and denominator of a consistency score.
#[derive(Default, Debug, Clone, Copy, Serialize, Deserialize, Eq, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct Counts {
    pub hits: u64,
    pub support: u64,
}

impl Counts {
    pub(crate) fn add(&mut self, positive: bool) {
        self.support += 1;
        self.hits += u64::from(positive);
    }
}

#[derive(Debug, Serialize)]
pub struct Score {
    pub field: Field,
    pub matched: Vec<String>,
    pub successful: Vec<String>,
    pub consistency: Counts,
    /// Absent exactly when there are no observed positive outcomes.
    pub coverage: Option<Counts>,
    /// Absent for insufficient support, including zero.
    pub passes: Option<bool>,
}

impl Problem {
    /// Complete-case score of a disjunction, counting overlapping matches once.
    pub fn score(&self, rule: &[Cube]) -> Result<Score, Error> {
        let data = self.computation()?;
        check_rule(rule, data.width)?;
        score(data, rule)
    }
}

pub(crate) fn score(data: Prepared<'_>, rule: &[Cube]) -> Result<Score, Error> {
    let mut matched = Vec::new();
    let mut successful = Vec::new();
    let mut mask = Vec::new();
    let mut on = Vec::new();
    for row in data.observed() {
        let m = matches(rule, row.bits);
        let y = row.outcome == Some(true);
        mask.push(m);
        on.push(y);
        if m {
            matched.push(row.id.to_owned());
            if y {
                successful.push(row.id.to_owned());
            }
        }
    }
    let hits = tyca_core::intersection_count(&mask, &on)
        .ok_or(Error::Invariant("score mask length"))? as u64;
    let consistency = Counts {
        hits,
        support: matched.len() as u64,
    };
    let positives = data.field.positives.len() as u64;
    Ok(Score {
        field: data.field,
        matched,
        successful,
        consistency,
        coverage: (positives != 0).then_some(Counts {
            hits,
            support: positives,
        }),
        passes: (consistency.support >= data.policy.min_support)
            .then(|| data.policy.passes(consistency)),
    })
}
