//! Strict UTF-8 CSV for binary observations. No inference of labels,
//! sentinel values, row identity, or applicability from blank cells.
use crate::{Case, Column, Error, Field, Policy, Problem, Scope, Study, Value};
use serde::{Deserialize, Serialize};

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CsvSchema {
    pub version: String,
    pub id: String,
    pub conditions: Vec<Column>,
    pub outcome: Column,
    pub field: Vec<String>,
    pub scope: Scope,
    pub policy: Policy,
}
#[derive(Debug, Serialize)]
pub struct Imported {
    pub problem: Problem,
    pub field: Field,
}

fn records(
    input: &str,
    width: usize,
    mut emit: impl FnMut(Vec<String>) -> Result<(), Error>,
) -> Result<(), Error> {
    let mut chars = input
        .strip_prefix('\u{feff}')
        .unwrap_or(input)
        .chars()
        .peekable();
    while chars.peek().is_some() {
        let mut row = Vec::new();
        loop {
            if row.len() == width {
                return Err(Error::Schema("extra CSV field"));
            }
            let mut cell = String::new();
            if chars.next_if_eq(&'"').is_some() {
                loop {
                    match chars.next() {
                        Some('"') if chars.next_if_eq(&'"').is_some() => cell.push('"'),
                        Some('"') => break,
                        Some(c) => cell.push(c),
                        None => return Err(Error::Schema("unclosed CSV quote")),
                    }
                }
            } else {
                while let Some(c) = chars.next_if(|c| !matches!(c, ',' | '\n' | '\r' | '"')) {
                    cell.push(c);
                }
            }
            row.push(cell);
            match chars.next() {
                Some(',') => (),
                Some('\n') | None => break,
                Some('\r') if chars.next_if_eq(&'\n').is_some() => break,
                _ => return Err(Error::Schema("invalid CSV delimiter or quote")),
            }
        }
        if row.len() != width {
            return Err(Error::Schema("missing CSV field"));
        }
        emit(row)?;
    }
    Ok(())
}

fn binary(code: &str) -> Result<Value, Error> {
    match code {
        "0" => Ok(Value::Zero),
        "1" => Ok(Value::One),
        "?" => Ok(Value::Unknown),
        "!" => Ok(Value::Outside),
        _ => Err(Error::Schema("expected 0, 1, ? or ! in CSV")),
    }
}

impl CsvSchema {
    pub fn parse(&self, input: &str) -> Result<Imported, Error> {
        if self.id.trim().is_empty()
            || self
                .conditions
                .iter()
                .chain([&self.outcome])
                .any(|c| c.name == self.id)
        {
            return Err(Error::Schema("missing or ambiguous CSV identifier column"));
        }
        let mut header = false;
        let mut cases = Vec::new();
        let width = self.conditions.len() + 2;
        records(input, width, |row| {
            if !header {
                let expected = std::iter::once(&self.id)
                    .chain(self.conditions.iter().map(|c| &c.name))
                    .chain([&self.outcome.name]);
                if !row.iter().eq(expected) {
                    return Err(Error::Schema("CSV header disagrees with schema"));
                }
                header = true;
            } else {
                let values = row[1..width - 1]
                    .iter()
                    .map(|x| binary(x))
                    .collect::<Result<_, _>>()?;
                cases.push(Case {
                    id: row[0].clone(),
                    values,
                    outcome: binary(&row[width - 1])?,
                });
            }
            Ok(())
        })?;
        if !header || cases.is_empty() {
            return Err(Error::Schema("CSV requires header and cases"));
        }
        let problem = Problem {
            study: Study {
                version: self.version.clone(),
                conditions: self.conditions.clone(),
                outcome: self.outcome.clone(),
                cases,
            },
            field: self.field.clone(),
            scope: self.scope,
            policy: self.policy,
        };
        let field = problem.inspect()?;
        Ok(Imported { problem, field })
    }
}
