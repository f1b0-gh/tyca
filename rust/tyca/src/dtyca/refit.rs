//! Joint refits with all one-coordinate projections held fixed.
//! The signed parameterisation and query theorem are formalised in lean/Refit.lean.
use super::Verdict;
use crate::{Counts, Error, Policy};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Release {
    pub version: String,
    pub conditions: Vec<String>,
    pub outcome: String,
    pub policy: Policy,
    /// Success counts stay hidden. Sizes and target labels are in binary order.
    pub sizes: Vec<u64>,
    pub target: String,
    /// For each ascending vertex, upward edges from low to high bit.
    pub edges: Vec<u64>,
    /// Optional retained cases for a nested extension.
    pub source: Option<Vec<Counts>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct Interval {
    pub lo: i128,
    pub hi: i128,
}

impl Interval {
    fn intersect(&mut self, lo: i128, hi: i128) {
        self.lo = self.lo.max(lo);
        self.hi = self.hi.min(hi);
    }
}

#[derive(Debug, Serialize)]
pub struct Witness {
    pub z: i128,
    pub hits: Vec<u64>,
    pub labels: String,
}

/// A compact description of a full function. Start with the first witness's
/// labels and toggle exactly these rows on entry into each subsequent block.
#[derive(Debug, Serialize)]
pub struct Block {
    pub range: Interval,
    pub flip: Vec<usize>,
}

#[derive(Debug, Serialize)]
pub struct Audit {
    pub verdict: Verdict,
    pub feasible: Interval,
    /// Empty iff lo > hi. Keep both signed bounds for the Lean checker.
    pub target: Interval,
    pub base: Vec<i128>,
    pub blocks: Vec<Block>,
    pub first: Witness,
    pub supporting: Option<Witness>,
    pub opposing: Option<Witness>,
    /// Ask whether the pivot reaches each listed threshold. Target membership
    /// means every lower bound is met and every upper bound is missed.
    pub ask_at_least: Vec<i128>,
    pub identify_queries: u32,
}

fn rising(i: usize, last: usize) -> bool {
    (last ^ i).count_ones().is_multiple_of(2)
}

impl Release {
    fn validate(&self) -> Result<(), Error> {
        self.policy.validate()?;
        let n = self.sizes.len();
        let k = self.conditions.len();
        if self.version.trim().is_empty()
            || k == 0
            || !n.is_power_of_two()
            || k != n.trailing_zeros() as usize
            || self.target.len() != n
            || self.target.bytes().any(|b| !matches!(b, b'0' | b'1'))
            || Some(self.edges.len()) != (n / 2).checked_mul(k)
            || self.source.as_ref().is_some_and(|s| s.len() != n)
        {
            return Err(Error::Shape);
        }
        let mut names = BTreeSet::new();
        for name in self.conditions.iter().chain([&self.outcome]) {
            if name.trim().is_empty() || !names.insert(name) {
                return Err(Error::Identifier {
                    kind: "column",
                    name: name.clone(),
                });
            }
        }
        if let Some(old) = &self.source {
            if old
                .iter()
                .zip(&self.sizes)
                .any(|(c, &size)| c.hits > c.support || c.support > size)
            {
                return Err(Error::Shape);
            }
        }
        Ok(())
    }

    fn offsets(&self) -> Result<Vec<i128>, Error> {
        let n = self.sizes.len();
        let mut base = vec![0; n];
        let mut edges = self.edges.iter().rev();
        let mut neighbours = Vec::with_capacity(self.conditions.len());
        // Descending indices ensure every upper neighbour is already known.
        // Each path adds or subtracts at most 63 u64 totals, safely within i128.
        for i in (0..n - 1).rev() {
            neighbours.clear();
            for j in (0..self.conditions.len()).rev() {
                let bit = 1usize << j;
                if i & bit == 0 {
                    neighbours.push((*edges.next().ok_or(Error::Shape)?, base[i | bit]));
                }
            }
            base[i] = tyca_core::reconstruct(&neighbours).ok_or(Error::Inconsistent)?;
        }
        if !tyca_core::edges_agree(&base, &self.edges) {
            return Err(Error::Inconsistent);
        }
        Ok(base)
    }

    fn witness(&self, base: &[i128], z: i128) -> Result<Witness, Error> {
        let mut hits = Vec::with_capacity(base.len());
        let mut labels = String::with_capacity(base.len());
        for (i, &v) in base.iter().enumerate() {
            let y = if rising(i, base.len() - 1) {
                v + z
            } else {
                v - z
            };
            let y = u64::try_from(y).map_err(|_| Error::Invariant("infeasible witness"))?;
            let support = self.sizes[i];
            hits.push(y);
            labels.push(if self.policy.passes(Counts { hits: y, support }) {
                '1'
            } else {
                '0'
            });
        }
        Ok(Witness { z, hits, labels })
    }

    /// Identify the target, give witnesses and return every possible full fit
    /// as successive blocks. All operations use exact signed integer arithmetic.
    pub fn audit(&self) -> Result<Audit, Error> {
        self.validate()?;
        let base = self.offsets()?;
        let last = base.len() - 1;
        let mut feasible = Interval {
            lo: 0,
            hi: i128::from(self.sizes[last]),
        };
        let mut target = feasible;
        let mut changes = BTreeMap::<i128, Vec<usize>>::new();
        for (i, &v) in base.iter().enumerate() {
            let old = self.source.as_ref().map(|s| s[i]).unwrap_or_default();
            // Validation gives hits <= support <= size, so high <= size.
            let high = old.hits + (self.sizes[i] - old.support);
            let row = tyca_core::row_interval(
                v,
                rising(i, last),
                old.hits,
                high,
                self.policy.required(self.sizes[i]),
                self.target.as_bytes()[i] == b'1',
            )
            .ok_or(Error::Invariant("offset outside the signed path bound"))?;
            feasible.intersect(row.lo, row.hi);
            target.intersect(row.target_lo, row.target_hi);
            changes.entry(row.split).or_default().push(i);
        }
        if feasible.lo > feasible.hi {
            return Err(Error::Inconsistent);
        }
        for (cell, &count) in self.sizes.iter().enumerate() {
            if count < self.policy.min_support {
                return Err(Error::Unsupported { cell, count });
            }
        }
        let mut blocks = Vec::new();
        let mut current = Block {
            range: feasible,
            flip: Vec::new(),
        };
        for (z, flip) in changes {
            if feasible.lo < z && z <= feasible.hi {
                current.range.hi = z - 1;
                blocks.push(current);
                current = Block {
                    range: Interval {
                        lo: z,
                        hi: feasible.hi,
                    },
                    flip,
                };
            }
        }
        blocks.push(current);
        let mut ask_at_least = Vec::new();
        let verdict = if target.lo > target.hi {
            Verdict::Refuted
        } else if target == feasible {
            Verdict::Proved
        } else {
            if target.lo > feasible.lo {
                ask_at_least.push(target.lo);
            }
            if target.hi < feasible.hi {
                ask_at_least.push(target.hi + 1);
            }
            Verdict::Underdetermined
        };
        let supporting = (verdict != Verdict::Refuted)
            .then(|| self.witness(&base, target.lo))
            .transpose()?;
        let outside = if feasible.lo < target.lo {
            feasible.lo
        } else {
            feasible.hi
        };
        let opposing = (verdict != Verdict::Proved)
            .then(|| self.witness(&base, outside))
            .transpose()?;
        let first = self.witness(&base, feasible.lo)?;
        Ok(Audit {
            verdict,
            feasible,
            target,
            base,
            first,
            supporting,
            opposing,
            ask_at_least,
            identify_queries: usize::BITS - (blocks.len() - 1).leading_zeros(),
            blocks,
        })
    }
}
