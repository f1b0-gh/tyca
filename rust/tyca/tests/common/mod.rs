use tyca::{Case, Column, Policy, Problem, Regime, Scope, Study, Value};

pub fn binary(width: usize, rows: &[(usize, bool)]) -> Problem {
    let col = |name| Column {
        name,
        regime: Regime::Protocol,
        source: "fixture".into(),
    };
    let field: Vec<_> = (0..width).map(|i| format!("X{i}")).collect();
    let value = |b| if b { Value::One } else { Value::Zero };
    let cases = rows
        .iter()
        .enumerate()
        .map(|(i, &(x, y))| Case {
            id: i.to_string(),
            values: (0..width).rev().map(|j| value(x & (1 << j) != 0)).collect(),
            outcome: value(y),
        })
        .collect();
    Problem {
        study: Study {
            version: "fixture-v1".into(),
            conditions: field.iter().cloned().map(col).collect(),
            outcome: col("Y".into()),
            cases,
        },
        field,
        scope: Scope::All,
        policy: Policy {
            numerator: 3,
            denominator: 4,
            min_support: 1,
        },
    }
}
