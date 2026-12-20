//! Independent checks of a proposed applicability mask on a fixed study.
//! Predicate inputs are declared columns. No user-supplied code is evaluated.
use crate::{Case, Counts, Cube, Error, Problem, Ratio, Score, Value};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Predicate {
    Is { column: String, value: bool },
    All { of: Vec<Predicate> },
    Any { of: Vec<Predicate> },
    Not { predicate: Box<Predicate> },
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Declaration {
    pub column: String,
    pub predicate: Option<Predicate>,
    #[serde(default)]
    pub derived: BTreeMap<String, Vec<String>>,
    /// Explicit counterfactual values for otherwise excluded observations.
    #[serde(default)]
    pub add_back: BTreeMap<String, bool>,
}

#[derive(Debug, Serialize)]
pub struct Influence {
    pub case: String,
    pub counts: Counts,
    pub change: Option<Ratio>,
    pub influential: Option<bool>,
}
#[derive(Debug, Serialize)]
pub struct Check {
    pub score: Score,
    pub declared_only: Vec<String>,
    pub predicted_only: Vec<String>,
    pub unevaluable: Vec<String>,
    pub agreement: Option<bool>,
    pub small_sample: bool,
    pub leave_one_out: Vec<Influence>,
    pub counterfactual: Vec<Influence>,
    /// Unknown observations only, in field order then outcome.
    pub co_missing: Vec<Vec<u64>>,
    pub c1: Vec<String>,
    pub c2: Vec<String>,
    pub c3: Vec<String>,
}

fn influence(id: &str, before: Counts, after: Counts) -> Result<Influence, Error> {
    let change = Ratio::difference(Ratio::from_counts(after), Ratio::from_counts(before))?;
    let influential = change.map(|x| x.numerator.abs() * 10 > x.denominator);
    Ok(Influence {
        case: id.to_owned(),
        counts: after,
        change,
        influential,
    })
}

impl Predicate {
    fn inputs<'a>(&'a self, cols: &mut BTreeSet<&'a str>) -> Result<(), Error> {
        match self {
            Self::Is { column, .. } => {
                cols.insert(column);
            }
            Self::Not { predicate } => predicate.inputs(cols)?,
            Self::All { of } | Self::Any { of } => {
                if of.is_empty() {
                    return Err(Error::Schema("empty declaration predicate"));
                }
                for e in of {
                    e.inputs(cols)?;
                }
            }
        }
        Ok(())
    }

    fn evaluate(&self, case: &Case, indices: &BTreeMap<&str, usize>) -> Option<bool> {
        match self {
            Self::Is { column, value } => match case.values[*indices.get(column.as_str())?] {
                Value::One => Some(*value),
                Value::Zero => Some(!*value),
                _ => None,
            },
            Self::Not { predicate } => predicate.evaluate(case, indices).map(|p| !p),
            Self::All { of } | Self::Any { of } => {
                let all = matches!(self, Self::All { .. });
                let mut complete = true;
                for child in of {
                    match child.evaluate(case, indices) {
                        Some(v) if v != all => return Some(!all),
                        None => complete = false,
                        _ => (),
                    }
                }
                complete.then_some(all)
            }
        }
    }
}

impl Declaration {
    fn validate(&self, indices: &BTreeMap<&str, usize>, outcome: &str) -> Result<(), Error> {
        let mut roots = BTreeSet::new();
        if let Some(predicate) = &self.predicate {
            predicate.inputs(&mut roots)?;
        }
        // Iterative DFS catches transitive references and cycles, even if a
        // Boolean expression would short-circuit before the circular leaf.
        let mut closed = BTreeSet::new();
        let mut visiting = BTreeSet::new();
        for root in roots
            .into_iter()
            .chain(self.derived.keys().map(String::as_str))
        {
            let mut work = vec![(root, false)];
            while let Some((name, exit)) = work.pop() {
                if exit {
                    visiting.remove(name);
                    closed.insert(name);
                    continue;
                }
                if closed.contains(name) {
                    continue;
                }
                if name == self.column || name == outcome || !visiting.insert(name) {
                    return Err(Error::Schema("circular declaration or outcome dependency"));
                }
                if !indices.contains_key(name) {
                    return Err(Error::UnknownColumn(name.into()));
                }
                work.push((name, true));
                if let Some(deps) = self.derived.get(name) {
                    if deps.is_empty() {
                        return Err(Error::Schema("missing derived inputs"));
                    }
                    work.extend(deps.iter().map(|n| (n.as_str(), false)));
                }
            }
        }
        Ok(())
    }
}

impl Problem {
    pub fn audit(&self, rule: &[Cube], decl: &Declaration) -> Result<Check, Error> {
        let score = self.score(rule)?;
        let indices: BTreeMap<_, _> = self
            .study
            .conditions
            .iter()
            .enumerate()
            .map(|(i, c)| (c.name.as_str(), i))
            .collect();
        if !self.field.contains(&decl.column) {
            return Err(Error::UnknownColumn(decl.column.clone()));
        }
        let column = indices[decl.column.as_str()];
        decl.validate(&indices, &self.study.outcome.name)?;
        let cols: Vec<_> = self.field.iter().map(|n| indices[n.as_str()]).collect();
        let mut declared_only = Vec::new();
        let mut predicted_only = Vec::new();
        let mut unevaluable = Vec::new();
        let mut counterfactual = Vec::new();
        let mut c1 = Vec::new();
        let mut c2 = Vec::new();
        let mut c3 = Vec::new();
        let mut co_missing = vec![vec![0; cols.len() + 1]; cols.len() + 1];
        for case in &self.study.cases {
            if let Some(pred) = &decl.predicate {
                let active = case.values[column] != Value::Outside;
                match pred.evaluate(case, &indices) {
                    Some(false) if active => declared_only.push(case.id.clone()),
                    Some(true) if !active => predicted_only.push(case.id.clone()),
                    None => unevaluable.push(case.id.clone()),
                    _ => (),
                }
            }
            let mut values: Vec<_> = cols.iter().map(|&i| case.values[i]).collect();
            values.push(case.outcome);
            let missing: Vec<_> = values
                .iter()
                .enumerate()
                .filter(|(_, v)| **v == Value::Unknown)
                .map(|(i, _)| i)
                .collect();
            for &i in &missing {
                for &j in &missing {
                    co_missing[i][j] += 1;
                }
            }
            if !values.contains(&Value::Outside) {
                if values[..cols.len()].contains(&Value::Unknown) {
                    c2.push(case.id.clone());
                } else if case.outcome == Value::Unknown {
                    c3.push(case.id.clone());
                } else {
                    c1.push(case.id.clone());
                }
            }
            if let Some(&v) = decl.add_back.get(&case.id) {
                if case.values[column] != Value::Outside
                    || !matches!(case.outcome, Value::One | Value::Zero)
                {
                    return Err(Error::Schema(
                        "add-back requires an excluded case and known outcome",
                    ));
                }
                let mut bits = 0_u64;
                for &j in &cols {
                    bits <<= 1;
                    if column == j {
                        bits |= u64::from(v);
                    } else {
                        match case.values[j] {
                            Value::One => bits |= 1,
                            Value::Zero => (),
                            _ => return Err(Error::Schema("incomplete add-back case")),
                        }
                    }
                }
                let mut after = score.consistency;
                if crate::score::matches(rule, bits) {
                    after.add(case.outcome == Value::One);
                }
                counterfactual.push(influence(&case.id, score.consistency, after)?);
            }
        }
        if counterfactual.len() != decl.add_back.len() {
            return Err(Error::Schema("unknown add-back case"));
        }
        let hits: BTreeSet<_> = score.successful.iter().collect();
        let matched: BTreeSet<_> = score.matched.iter().collect();
        let mut leave_one_out = Vec::new();
        for id in &score.field.scored {
            let after = Counts {
                hits: score.consistency.hits - u64::from(hits.contains(id)),
                support: score.consistency.support - u64::from(matched.contains(id)),
            };
            leave_one_out.push(influence(id, score.consistency, after)?);
        }
        let agreement = if decl.predicate.is_none() {
            None
        } else if !declared_only.is_empty() || !predicted_only.is_empty() {
            Some(false)
        } else if unevaluable.is_empty() {
            Some(true)
        } else {
            None
        };
        let small_sample = score.field.scored.len() < 5;
        Ok(Check {
            score,
            declared_only,
            predicted_only,
            unevaluable,
            agreement,
            small_sample,
            leave_one_out,
            counterfactual,
            co_missing,
            c1,
            c2,
            c3,
        })
    }
}
