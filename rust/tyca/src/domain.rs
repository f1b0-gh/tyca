use crate::{Error, Policy};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// A zero is an observation. Neither kind of absence is a zero.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[repr(u8)]
pub enum Value {
    #[serde(rename = "0")]
    Zero,
    #[serde(rename = "1")]
    One,
    #[serde(rename = "?")]
    Unknown,
    #[serde(rename = "!")]
    Outside,
}

#[derive(Debug, Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
#[repr(u8)]
pub enum Regime {
    Definitional = 0,
    Protocol = 1,
    Theoretical = 2,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Column {
    pub name: String,
    pub regime: Regime,
    pub source: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Case {
    pub id: String,
    pub values: Vec<Value>,
    pub outcome: Value,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Study {
    pub version: String,
    pub conditions: Vec<Column>,
    pub outcome: Column,
    pub cases: Vec<Case>,
}

#[derive(Debug, Clone, Copy, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Scope {
    /// Explicitly restrict the target to applicable cases.
    Eligible,
    /// Assert the claim throughout the supplied study.
    All,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Problem {
    pub study: Study,
    /// Ordered field requirements. They survive literal deletion and disjunction.
    pub field: Vec<String>,
    pub scope: Scope,
    pub policy: Policy,
}

#[derive(Debug, Clone, Eq, PartialEq, Serialize)]
pub struct Exclusion {
    pub case: String,
    pub columns: Vec<String>,
}

#[derive(Debug, Serialize, Eq, PartialEq)]
#[serde(rename_all = "snake_case")]
pub enum Typing {
    Usable,
    Empty,
    Theoretical,
}

/// Case IDs, in input order. Missing cases belong to the eligible field.
#[derive(Debug, Serialize)]
pub struct Field {
    pub required: Vec<String>,
    pub regime: Regime,
    pub typing: Typing,
    pub outside: Vec<Exclusion>,
    pub eligible: Vec<String>,
    pub missing: Vec<Exclusion>,
    pub scored: Vec<String>,
    pub positives: Vec<String>,
    /// Disjoint blocks indexed by applicability signatures, outcome last.
    pub blocks: BTreeMap<String, Vec<String>>,
}

#[derive(Clone, Copy)]
pub(crate) struct Row<'a> {
    pub id: &'a str,
    pub bits: u64,
    pub unknown: u64,
    pub outcome: Option<bool>,
}

pub(crate) struct Prepared<'a> {
    pub field: Field,
    pub rows: Vec<Row<'a>>,
    pub width: usize,
    pub policy: Policy,
}

impl<'a> Prepared<'a> {
    pub fn observed(&self) -> impl Iterator<Item = &Row<'a>> {
        self.rows
            .iter()
            .filter(|r| r.unknown == 0 && r.outcome.is_some())
    }
}

fn identifier(kind: &'static str, name: &str) -> Error {
    Error::Identifier {
        kind,
        name: name.to_owned(),
    }
}

/// Keep one reusable buffer across field projections or measurement events.
/// The comparison and first-match routines share the Lean lookup specification.
#[derive(Default)]
pub(crate) struct Lookup(Vec<bool>);

impl Lookup {
    pub(crate) fn find<'a>(
        &mut self,
        names: impl Iterator<Item = &'a str>,
        key: &str,
    ) -> Option<usize> {
        self.0.clear();
        self.0
            .extend(names.map(|name| tyca_core::same_name(name.as_bytes(), key.as_bytes())));
        tyca_core::name_index(&self.0)
    }

    pub(crate) fn column(&mut self, study: &Study, key: &str) -> Result<usize, Error> {
        self.find(study.conditions.iter().map(|c| c.name.as_str()), key)
            .ok_or_else(|| Error::UnknownColumn(key.into()))
    }
}

impl Problem {
    /// Compute the intersection of all declared domains, including the outcome.
    pub fn inspect(&self) -> Result<Field, Error> {
        Ok(self.prepare()?.field)
    }

    pub(crate) fn prepare(&self) -> Result<Prepared<'_>, Error> {
        self.policy.validate()?;
        let study = &self.study;
        let width = self.field.len();
        if !(1..=63).contains(&width) {
            return Err(Error::Width);
        }
        if study.cases.len() > u32::MAX as usize {
            return Err(Error::Limit("at most 2^32 - 1 cases per study"));
        }
        if study.version.trim().is_empty() {
            return Err(identifier("study version", &study.version));
        }
        let mut names = BTreeSet::new();
        for col in study.conditions.iter().chain([&study.outcome]) {
            if col.name.trim().is_empty() || !names.insert(&col.name) {
                return Err(identifier("column", &col.name));
            }
            if col.source.trim().is_empty() {
                return Err(identifier("declaration source", &col.name));
            }
        }
        let mut lookup = Lookup::default();
        let mut indices = Vec::with_capacity(width + 1);
        let mut regime = study.outcome.regime;
        for name in &self.field {
            let index = lookup.column(study, name)?;
            let col = study
                .conditions
                .get(index)
                .ok_or(Error::Invariant("column lookup"))?;
            if indices.contains(&index) {
                return Err(identifier("field column", name));
            }
            indices.push(index);
            regime = regime.max(col.regime);
        }
        let mut field = Field {
            required: self.field.clone(),
            regime,
            typing: Typing::Empty,
            eligible: Vec::new(),
            scored: Vec::new(),
            positives: Vec::new(),
            outside: Vec::new(),
            missing: Vec::new(),
            blocks: BTreeMap::new(),
        };
        let mut ids = BTreeSet::new();
        let mut rows = Vec::new();
        // Append the outcome as the least significant bit of every mask.
        indices.push(study.conditions.len());
        let mut encoded = Vec::new();
        for case in &study.cases {
            if case.id.trim().is_empty() || !ids.insert(&case.id) {
                return Err(identifier("case", &case.id));
            }
            if case.values.len() != study.conditions.len() {
                return Err(Error::RowWidth(case.id.clone()));
            }
            encoded.clear();
            encoded.extend(case.values.iter().map(|&v| v as u8));
            encoded.push(case.outcome as u8);
            let pack = |code: Value| {
                tyca_core::column_mask(&encoded, &indices, code as u8)
                    .ok_or(Error::Invariant("field projection"))
            };
            let ones = pack(Value::One)?;
            let absent = pack(Value::Outside)?;
            let unmeasured = pack(Value::Unknown)?;
            let mut outside = Vec::new();
            let mut missing = Vec::new();
            let mut signature = String::with_capacity(width + 1);
            for (position, name) in self.field.iter().chain([&study.outcome.name]).enumerate() {
                let bit = 1u64 << (width - position);
                if absent & bit != 0 {
                    signature.push('0');
                    outside.push(name.clone());
                } else {
                    signature.push('1');
                    if unmeasured & bit != 0 {
                        missing.push(name.clone());
                    }
                }
            }
            field
                .blocks
                .entry(signature)
                .or_default()
                .push(case.id.clone());
            let status = tyca_core::field_code(&[
                u8::from(unmeasured != 0),
                if absent != 0 { 2 } else { 0 },
            ]);
            if status == 2 {
                field.outside.push(Exclusion {
                    case: case.id.clone(),
                    columns: outside,
                });
                continue;
            }
            let bits = ones >> 1;
            let unknown = unmeasured >> 1;
            let outcome = (unmeasured & 1 == 0).then_some(ones & 1 != 0);
            field.eligible.push(case.id.clone());
            if status == 0 {
                field.scored.push(case.id.clone());
                if outcome == Some(true) {
                    field.positives.push(case.id.clone());
                }
            } else {
                field.missing.push(Exclusion {
                    case: case.id.clone(),
                    columns: missing,
                });
            }
            rows.push(Row {
                id: &case.id,
                bits,
                unknown,
                outcome,
            });
        }
        field.typing = match tyca_core::status_code(rows.len() as u32, regime as u8) {
            0 => Typing::Usable,
            1 => Typing::Empty,
            2 => Typing::Theoretical,
            _ => return Err(Error::Invariant("unexpected domain regime")),
        };
        Ok(Prepared {
            field,
            rows,
            width,
            policy: self.policy,
        })
    }

    pub(crate) fn computation(&self) -> Result<Prepared<'_>, Error> {
        let data = self.prepare()?;
        if self.scope == Scope::All && !data.field.outside.is_empty() {
            return Err(Error::Inapplicable(data.field.outside));
        }
        Ok(data)
    }
}
