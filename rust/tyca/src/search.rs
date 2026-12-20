//! Two distinct minimisation problems on a fixed field.
//! Search compares empirical terms. Fit minimises a complete table of row labels.
use crate::{domain::Prepared, score, Budget, Counts, Cube, Error, Field, Problem, Score};
use serde::Serialize;

#[derive(Debug, Serialize)]
pub struct Minimum {
    pub term: Cube,
    pub consistency: Counts,
}

#[derive(Debug, Serialize)]
pub struct Search {
    pub field: Field,
    pub terms: Vec<Minimum>,
}

#[derive(Debug, Serialize)]
pub struct Fit {
    /// Lexicographic binary order, leftmost field column most significant.
    pub cells: Vec<Counts>,
    pub labels: Vec<bool>,
    pub primes: Vec<Cube>,
    /// An empty cover means false. An all-wildcard cube means true.
    pub cover: Vec<Cube>,
    pub score: Score,
}

/// Exact coverage of the observed positives, without labelling unobserved cells.
#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum ObservedCover {
    Covered {
        primes: Vec<Cube>,
        cover: Vec<Cube>,
        score: Score,
    },
    Impossible {
        field: Field,
        primes: Vec<Cube>,
        uncovered: Vec<String>,
    },
}

fn table(data: &Prepared<'_>, budget: &mut Budget) -> Result<Vec<Counts>, Error> {
    if data.width > 12 {
        return Err(Error::Limit("at most 12 conditions in exhaustive search"));
    }
    let size = 1usize << data.width;
    budget.spend(size, "truth table")?;
    budget.spend(data.rows.len(), "case aggregation")?;
    let mut cells = vec![Counts::default(); size];
    for row in data.observed() {
        cells[row.bits as usize].add(row.outcome == Some(true));
    }
    Ok(cells)
}

/// Visit each possible conjunction, from fewest literals to most.
/// Each mask has exactly 2^popcount(mask) assignments, including zero.
fn minimal(
    data: &Prepared<'_>,
    cells: &[Counts],
    labels: Option<&[bool]>,
    budget: &mut Budget,
) -> Result<Vec<Minimum>, Error> {
    let mut result = Vec::<Minimum>::new();
    for length in 0..=data.width as u32 {
        for mask in (0..cells.len() as u64).filter(|m| m.count_ones() == length) {
            let mut ones = mask;
            loop {
                let term = Cube {
                    width: data.width,
                    mask,
                    ones,
                };
                budget.spend(1 + result.len(), "subterm search")?;
                // A passing strict subterm always contains a passing minimum.
                if !result.iter().any(|r| r.term.generalises(term)) {
                    budget.spend(cells.len(), "candidate scores")?;
                    let mut counts = Counts::default();
                    let mut excludes_off = true;
                    for (bits, cell) in cells.iter().enumerate() {
                        if term.accepts(bits as u64) {
                            counts.hits += cell.hits;
                            counts.support += cell.support;
                            if labels.is_some_and(|ys| !ys[bits]) {
                                excludes_off = false;
                                break;
                            }
                        }
                    }
                    let pass = if labels.is_some() {
                        excludes_off
                    } else {
                        data.policy.passes(counts)
                    };
                    if pass {
                        result.push(Minimum {
                            term,
                            consistency: counts,
                        });
                    }
                }
                let Some(next) = tyca_core::previous_assignment(mask, ones) else {
                    break;
                };
                ones = next;
            }
        }
    }
    result.sort_by_cached_key(|m| String::from(m.term));
    Ok(result)
}

/// Enumerate fixed-size subsets in lexicographic order without recursion or a
/// powerset allocation. Within the first feasible size, minimise total literals.
fn cover(primes: &[Cube], labels: &[bool], budget: &mut Budget) -> Result<Vec<Cube>, Error> {
    let on: Vec<_> = labels
        .iter()
        .enumerate()
        .filter(|(_, b)| **b)
        .map(|(i, _)| i as u64)
        .collect();
    if on.is_empty() {
        return Ok(Vec::new());
    }
    for k in 1..=primes.len() {
        let mut selected: Vec<_> = (0..k).collect();
        let mut best = None;
        let mut fewest = usize::MAX;
        loop {
            budget.spend(k.saturating_mul(on.len()), "minimum cover")?;
            let literals: usize = selected
                .iter()
                .map(|&i| primes[i].mask.count_ones() as usize)
                .sum();
            if literals < fewest
                && on
                    .iter()
                    .all(|&row| selected.iter().any(|&i| primes[i].accepts(row)))
            {
                best = Some(selected.iter().map(|&i| primes[i]).collect());
                fewest = literals;
            }
            let Some(j) = tyca_core::combination_pivot(primes.len(), &selected) else {
                break;
            };
            let first = selected[j] + 1;
            for (offset, x) in selected[j..].iter_mut().enumerate() {
                *x = first + offset;
            }
        }
        if let Some(solution) = best {
            return Ok(solution);
        }
    }
    Err(Error::Invariant("a complete table must have a cover"))
}

impl Problem {
    pub fn cover(&self, budget: u64) -> Result<ObservedCover, Error> {
        let data = self.computation()?;
        if self.policy.numerator != self.policy.denominator {
            return Err(Error::Schema("observed exact cover requires a 1/1 cutoff"));
        }
        let mut budget = Budget(budget);
        let cells = table(&data, &mut budget)?;
        let primes: Vec<_> = minimal(&data, &cells, None, &mut budget)?
            .into_iter()
            .map(|m| m.term)
            .collect();
        budget.spend(
            data.rows.len().saturating_mul(primes.len()),
            "observed feasibility",
        )?;
        let uncovered: Vec<_> = data
            .observed()
            .filter(|r| r.outcome == Some(true) && !score::matches(&primes, r.bits))
            .map(|r| r.id.to_owned())
            .collect();
        if !uncovered.is_empty() {
            return Ok(ObservedCover::Impossible {
                field: data.field,
                primes,
                uncovered,
            });
        }
        let on: Vec<_> = cells.iter().map(|c| c.hits > 0).collect();
        let cover = cover(&primes, &on, &mut budget)?;
        budget.spend(cover.len().saturating_mul(data.rows.len()), "cover scoring")?;
        let score = score::score(data, &cover)?;
        Ok(ObservedCover::Covered {
            primes,
            cover,
            score,
        })
    }

    /// Return every empirically passing term with no passing strict subterm.
    pub fn search(&self, budget: u64) -> Result<Search, Error> {
        let data = self.computation()?;
        let mut budget = Budget(budget);
        let cells = table(&data, &mut budget)?;
        let terms = minimal(&data, &cells, None, &mut budget)?;
        Ok(Search {
            field: data.field,
            terms,
        })
    }

    /// Require support in every binary configuration. No inferred remainders.
    pub fn fit(&self, budget: u64) -> Result<Fit, Error> {
        let data = self.computation()?;
        let mut budget = Budget(budget);
        let cells = table(&data, &mut budget)?;
        let mut labels = Vec::with_capacity(cells.len());
        for (cell, &c) in cells.iter().enumerate() {
            if c.support < data.policy.min_support {
                return Err(Error::Unsupported {
                    cell,
                    count: c.support,
                });
            }
            labels.push(data.policy.passes(c));
        }
        let primes: Vec<_> = minimal(&data, &cells, Some(&labels), &mut budget)?
            .into_iter()
            .map(|r| r.term)
            .collect();
        let cover = cover(&primes, &labels, &mut budget)?;
        budget.spend(cover.len().saturating_mul(data.rows.len()), "cover scoring")?;
        let score = score::score(data, &cover)?;
        Ok(Fit {
            cells,
            labels,
            primes,
            cover,
            score,
        })
    }
}

/// Enumerate equality terms in increasing literal count. Each coordinate has a
/// wildcard plus the declared number of levels. The evaluator supplies its own
/// score and returns None for a failing candidate.
pub(crate) fn equalities<T>(
    levels: &[usize],
    row_count: usize,
    mut work: Budget,
    mut evaluate: impl FnMut(&[Option<usize>]) -> Result<Option<T>, Error>,
) -> Result<Vec<T>, Error> {
    let n = levels.len();
    if !(1..=12).contains(&n) {
        return Err(Error::Limit("at most 12 conditions in exhaustive search"));
    }
    if levels.contains(&0) {
        return Err(Error::Shape);
    }
    let mut terms: Vec<Vec<Option<usize>>> = Vec::new();
    let mut accepted = Vec::new();
    let mut flags = Vec::new();
    let mut word = vec![None; n];
    for size in 0..=n {
        for mask in (0..1_usize << n).filter(|m| m.count_ones() as usize == size) {
            let places: Vec<_> = (0..n).filter(|i| mask & (1 << i) != 0).collect();
            let count = places
                .iter()
                .try_fold(1_usize, |a, &i| a.checked_mul(levels[i]))
                .ok_or(Error::Limit("level combinations"))?;
            work.spend(count, "term enumeration")?;
            word.fill(None);
            for mut ordinal in 0..count {
                for &i in places.iter().rev() {
                    word[i] = Some(ordinal % levels[i]);
                    ordinal /= levels[i];
                }
                work.spend(n.saturating_mul(terms.len()), "literal deletions")?;
                flags.clear();
                flags.extend(
                    terms
                        .iter()
                        .map(|g| g.iter().zip(&word).all(|(x, y)| x.is_none() || x == y)),
                );
                if !tyca_core::minimal(true, &flags) {
                    continue;
                }
                work.spend(n.saturating_mul(row_count), "candidate evaluation")?;
                if let Some(result) = evaluate(&word)? {
                    terms.push(word.clone());
                    accepted.push(result);
                }
            }
        }
    }
    Ok(accepted)
}
