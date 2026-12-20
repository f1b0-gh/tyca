//! Finite nominal equalities. Each condition and each of its levels have
//! distinct domains. A null domain means that the entire condition is outside.
use crate::{
    dtyca::{Inference, Verdict},
    search, Budget, Case, Column, Counts, Cube, Error, Policy, Problem, Ratio, Scope, Score, Study,
    Value,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MultiColumn {
    pub column: Column,
    /// Order is relevant only for the separate nesting test.
    pub levels: Vec<String>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Cell {
    /// A retained raw code can occur outside its interpretation domain.
    pub raw: Option<String>,
    /// None means outside the condition. Some([]) is a valid condition domain.
    pub defined: Option<Vec<String>>,
    /// Restrict an unknown raw category without changing applicability.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub compatible: Option<Vec<String>>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MultiCase {
    pub id: String,
    pub values: Vec<Cell>,
    pub outcome: Value,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MultiProblem {
    pub version: String,
    pub conditions: Vec<MultiColumn>,
    pub outcome: Column,
    pub cases: Vec<MultiCase>,
    pub scope: Scope,
    pub policy: Policy,
}

#[derive(Debug, Serialize)]
pub struct Violation {
    pub case: String,
    pub lower: String,
    pub higher: String,
}

#[derive(Debug, Serialize)]
pub struct LevelAudit {
    pub column: String,
    pub outside: Vec<String>,
    pub structural_zeros: Vec<String>,
    pub nesting_violations: Vec<Violation>,
}

#[derive(Debug, Serialize)]
pub struct Gap {
    pub genuine: Counts,
    pub structural: Counts,
    pub pooled: Counts,
    pub delta: Option<Ratio>,
    pub crossing: Option<bool>,
}

pub fn gap(genuine: Counts, structural: Counts, policy: Policy) -> Result<Gap, Error> {
    policy.validate()?;
    if [genuine, structural]
        .iter()
        .any(|c| c.hits > c.support || c.support > u64::from(u32::MAX))
    {
        return Err(Error::Shape);
    }
    let pooled = Counts {
        hits: genuine.hits + structural.hits,
        support: genuine.support + structural.support,
    };
    let delta = Ratio::difference(Ratio::from_counts(pooled), Ratio::from_counts(genuine))?;
    let crossing = (genuine.support >= policy.min_support)
        .then(|| policy.passes(genuine) != policy.passes(pooled));
    Ok(Gap {
        genuine,
        structural,
        pooled,
        delta,
        crossing,
    })
}

#[derive(Debug, Serialize)]
pub struct MultiReport {
    pub columns: Vec<LevelAudit>,
    pub score: Option<Score>,
    pub inference: Inference,
    pub stable_matches: Option<bool>,
    pub question: Option<Question>,
    /// Conditional contrasts, one for each literal that requests the zero level.
    pub zero_gaps: std::collections::BTreeMap<String, Gap>,
}
#[derive(Debug, Serialize)]
pub struct Question {
    pub case: String,
    pub column: String,
    pub included: Vec<String>,
    pub if_yes: Verdict,
    pub if_no: Verdict,
}
#[derive(Debug, Serialize)]
pub struct MultiMinimum {
    pub term: Vec<Option<String>>,
    pub consistency: Counts,
    pub eligible: Vec<String>,
}

impl MultiProblem {
    fn validate(&self) -> Result<(), Error> {
        if !(1..=63).contains(&self.conditions.len()) {
            return Err(Error::Width);
        }
        self.policy.validate()?;
        let mut domains = Vec::new();
        for c in &self.conditions {
            let levels: BTreeSet<_> = c.levels.iter().map(String::as_str).collect();
            if levels.is_empty()
                || levels.len() != c.levels.len()
                || levels.iter().any(|l| l.trim().is_empty())
            {
                return Err(Error::Schema("missing or duplicate level"));
            }
            domains.push(levels);
        }
        for r in &self.cases {
            if r.values.len() != domains.len() {
                return Err(Error::RowWidth(r.id.clone()));
            }
            for (cell, allowed) in r.values.iter().zip(&domains) {
                if cell
                    .raw
                    .as_ref()
                    .is_some_and(|x| !allowed.contains(x.as_str()))
                {
                    return Err(Error::Schema("unrecognised raw level"));
                }
                if let Some(set) = &cell.compatible {
                    if cell.raw.is_some()
                        || cell.defined.is_none()
                        || set.is_empty()
                        || set.iter().collect::<BTreeSet<_>>().len() != set.len()
                        || set.iter().any(|x| !allowed.contains(x.as_str()))
                    {
                        return Err(Error::Schema("invalid compatible categories"));
                    }
                }
                if let Some(levels) = &cell.defined {
                    let mut seen = BTreeSet::new();
                    if levels
                        .iter()
                        .any(|l| !allowed.contains(l.as_str()) || !seen.insert(l))
                    {
                        return Err(Error::Schema("unknown or duplicate level domain"));
                    }
                }
            }
        }
        Ok(())
    }

    fn audit(&self, i: usize) -> LevelAudit {
        let col = &self.conditions[i];
        let mut report = LevelAudit {
            column: col.column.name.clone(),
            outside: Vec::new(),
            structural_zeros: Vec::new(),
            nesting_violations: Vec::new(),
        };
        for r in &self.cases {
            let v = &r.values[i];
            let Some(domain) = &v.defined else {
                report.outside.push(r.id.clone());
                continue;
            };
            let levels: BTreeSet<_> = domain.iter().map(String::as_str).collect();
            if v.raw.as_deref() == Some("0") && !levels.contains("0") {
                report.structural_zeros.push(r.id.clone());
            }
            for pair in col.levels.windows(2) {
                if levels.contains(pair[1].as_str()) && !levels.contains(pair[0].as_str()) {
                    report.nesting_violations.push(Violation {
                        case: r.id.clone(),
                        lower: pair[0].clone(),
                        higher: pair[1].clone(),
                    });
                }
            }
        }
        report
    }

    /// Within a column the same raw value must decide every comparison.
    fn project(&self, term: &[Option<&[String]>]) -> Result<(Problem, Cube), Error> {
        if term.len() != self.conditions.len()
            || self.conditions.iter().zip(term).any(|(c, l)| {
                l.is_some_and(|s| {
                    s.is_empty()
                        || s.iter().collect::<BTreeSet<_>>().len() != s.len()
                        || s.iter().any(|x| !c.levels.contains(x))
                })
            })
        {
            return Err(Error::Schema("invalid equality term"));
        }
        let text: String = term
            .iter()
            .map(|x| if x.is_some() { '1' } else { '-' })
            .collect();
        let cases = self
            .cases
            .iter()
            .map(|r| {
                let values = r
                    .values
                    .iter()
                    .zip(term)
                    .zip(&self.conditions)
                    .map(|((v, level), col)| {
                        let Some(domain) = &v.defined else {
                            return Value::Outside;
                        };
                        if level.is_some_and(|xs| xs.iter().any(|x| !domain.contains(x))) {
                            return Value::Outside;
                        }
                        let alternatives = v.raw.as_slice();
                        let possible = if v.raw.is_some() {
                            alternatives
                        } else {
                            v.compatible.as_deref().unwrap_or(&col.levels)
                        };
                        let Some(included) = level else {
                            return if possible.len() > 1 {
                                Value::Unknown
                            } else {
                                Value::One
                            };
                        };
                        let yes = possible.iter().filter(|x| included.contains(x)).count();
                        match yes {
                            0 => Value::Zero,
                            n if n == possible.len() => Value::One,
                            _ => Value::Unknown,
                        }
                    })
                    .collect();
                Case {
                    id: r.id.clone(),
                    values,
                    outcome: r.outcome,
                }
            })
            .collect();
        let field = self
            .conditions
            .iter()
            .map(|c| c.column.name.clone())
            .collect();
        let study = Study {
            version: self.version.clone(),
            conditions: self.conditions.iter().map(|c| c.column.clone()).collect(),
            outcome: self.outcome.clone(),
            cases,
        };
        Ok((
            Problem {
                study,
                field,
                scope: self.scope,
                policy: self.policy,
            },
            text.parse()?,
        ))
    }

    pub fn analyse(&self, term: &[Option<String>], budget: u64) -> Result<MultiReport, Error> {
        let predicates: Vec<_> = term
            .iter()
            .map(|x| x.as_ref().map(std::slice::from_ref))
            .collect();
        self.recode(&predicates, budget)
    }

    pub fn recode(&self, term: &[Option<&[String]>], budget: u64) -> Result<MultiReport, Error> {
        self.validate()?;
        let (p, cube) = self.project(term)?;
        let inference = p.infer(&[cube], budget)?;
        let score = if inference.verdict() == Some(Verdict::Inapplicable) {
            None
        } else {
            Some(p.score(&[cube])?)
        };
        let mut zero_gaps = std::collections::BTreeMap::new();
        for (i, _) in term
            .iter()
            .enumerate()
            .filter(|(_, l)| l.is_some_and(|s| s.len() == 1 && s[0] == "0"))
        {
            let (mut genuine, mut structural) = (Counts::default(), Counts::default());
            for (r, projected) in self.cases.iter().zip(&p.study.cases) {
                if r.values[i].raw.as_deref() != Some("0")
                    || r.values[i].defined.is_none()
                    || !matches!(r.outcome, Value::One | Value::Zero)
                    || projected
                        .values
                        .iter()
                        .enumerate()
                        .any(|(j, x)| j != i && *x != Value::One)
                {
                    continue;
                }
                let counts = if projected.values[i] == Value::Outside {
                    &mut structural
                } else {
                    &mut genuine
                };
                counts.add(r.outcome == Value::One);
            }
            zero_gaps.insert(p.field[i].clone(), gap(genuine, structural, self.policy)?);
        }
        let columns = (0..term.len()).map(|i| self.audit(i)).collect();
        let stable_matches = inference
            .support
            .as_ref()
            .map(|s| s.optional_cases.is_empty());
        let question = Self::question(&p, term, &inference);
        Ok(MultiReport {
            columns,
            score,
            inference,
            stable_matches,
            question,
            zero_gaps,
        })
    }

    /// A single unresolved comparison with all outcomes known determines
    /// both attainable decisions. The opposite witnesses rule out zero replies.
    fn question(
        p: &Problem,
        term: &[Option<&[String]>],
        inference: &Inference,
    ) -> Option<Question> {
        if inference.verdict() != Some(Verdict::Underdetermined)
            || p.study.cases.iter().any(|r| r.outcome == Value::Unknown)
        {
            return None;
        }
        let [id] = inference.support.as_ref()?.optional_cases.as_slice() else {
            return None;
        };
        let row = p.study.cases.iter().find(|r| r.id == *id)?;
        let mut uncertain = row
            .values
            .iter()
            .zip(term)
            .enumerate()
            .filter(|(_, (x, l))| **x == Value::Unknown && l.is_some());
        let (i, (_, levels)) = uncertain.next()?;
        if uncertain.next().is_some() {
            return None;
        }
        let (if_yes, if_no) = if row.outcome == Value::One {
            (Verdict::Proved, Verdict::Refuted)
        } else {
            (Verdict::Refuted, Verdict::Proved)
        };
        Some(Question {
            case: id.clone(),
            column: p.field[i].clone(),
            included: levels.as_ref()?.to_vec(),
            if_yes,
            if_no,
        })
    }

    /// Each equality declares its own level domain. Generalisations are new
    /// candidate analyses and carry their own eligible IDs.
    pub fn search(&self, budget: u64) -> Result<Vec<MultiMinimum>, Error> {
        self.validate()?;
        let levels: Vec<_> = self.conditions.iter().map(|c| c.levels.len()).collect();
        search::equalities(&levels, self.cases.len(), Budget(budget), |word| {
            let term: Vec<_> = word
                .iter()
                .zip(&self.conditions)
                .map(|(i, c)| i.map(|j| c.levels[j].clone()))
                .collect();
            let predicates: Vec<_> = term
                .iter()
                .map(|x| x.as_ref().map(std::slice::from_ref))
                .collect();
            let (p, cube) = self.project(&predicates)?;
            let s = match p.score(&[cube]) {
                Err(Error::Inapplicable(_)) => return Ok(None),
                other => other?,
            };
            Ok((s.passes == Some(true)).then_some(MultiMinimum {
                term,
                consistency: s.consistency,
                eligible: s.field.eligible,
            }))
        })
    }
}
