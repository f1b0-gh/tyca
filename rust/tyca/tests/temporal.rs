mod common;

use common::binary;
use tyca::dtyca::{Event, Finding, Measurement, Operation, Scenario};
use tyca::{Error, Record, Request, Value};

type Result = std::result::Result<(), Box<dyn std::error::Error>>;
const EXAMPLE: &[u8] = include_bytes!("../../../examples/withdrawals.json");

fn explain(id: &str) -> Event {
    Event {
        id: id.into(),
        operation: Operation::Explain {},
    }
}

fn observe(id: &str, case: usize, column: &str, value: bool) -> Event {
    Event {
        id: id.into(),
        operation: Operation::Observe {
            measurement: Measurement {
                case: case.to_string(),
                column: column.into(),
            },
            value,
        },
    }
}

#[test]
fn joint_withdrawal_and_supersession() -> Result {
    let Request::History {
        problem,
        rule,
        events,
        budget,
    } = serde_json::from_slice(EXAMPLE)?
    else {
        return Err("wrong operation".into());
    };
    let report = problem.history(&rule, &events, budget)?;
    assert_eq!(report.steps[0].justified, Some(false));
    assert_eq!(report.steps[3].justified, Some(true));
    let before = report.steps[4].scenarios.as_ref().ok_or("no explanation")?;
    assert_eq!(before.len(), 4);
    assert_eq!(before[0].retained, ["a", "b"]);
    assert!(!before[0].minimal_support);
    for one in &before[1..3] {
        assert!(one.minimal_support);
        assert_eq!(one.finding, Finding::Proved);
    }
    assert!(before[3].minimal_withdrawal);
    assert_eq!(before[3].withdrawn, ["a", "b"]);
    assert_eq!(before[3].finding, Finding::Underdetermined);
    let revised = report.steps[6].scenarios.as_ref().ok_or("no correction")?;
    assert_eq!(revised[0].retained, ["a", "c"]);
    assert_eq!(revised.iter().filter(|s| s.minimal_support).count(), 1);
    assert!(revised[1].minimal_support);
    assert!(revised[2].minimal_withdrawal);
    assert!(!revised[3].minimal_withdrawal);
    assert_eq!(revised[2].withdrawn, ["a"]);
    assert_eq!(report.current.finding(), revised[2].finding);
    let last = report.steps[8].scenarios.as_ref().ok_or("missing last")?;
    assert_eq!(last[0].retained, ["c"]);
    assert!(last[1].minimal_support && last[1].retained.is_empty());
    assert_eq!(problem.study.cases[1].outcome, Value::Unknown);

    for n in 0..=events.len() {
        let early = problem.history(&rule, &events[..n], budget)?;
        assert_eq!(
            serde_json::to_value(early.steps)?,
            serde_json::to_value(&report.steps[..n])?
        );
    }
    let bytes = serde_json::to_vec(&Record::run(EXAMPLE)?)?;
    Record::replay(&bytes)?;
    let mut forged: serde_json::Value = serde_json::from_slice(&bytes)?;
    forged["report"]["result"]["steps"][4]["scenarios"][0]["minimal_support"] = true.into();
    assert!(Record::replay(&serde_json::to_vec(&forged)?).is_err());
    Ok(())
}

fn proper_subset(a: &[String], b: &[String]) -> bool {
    a.len() < b.len() && a.iter().all(|id| b.contains(id))
}

// Independent oracle: rebuild the evidence from the original observations,
// then search all strict subsets directly instead of propagating mask flags.
#[test]
fn every_partition_matches_fresh_inference() -> Result {
    let mut p = binary(1, &[(1, true), (1, false)]);
    for r in &mut p.study.cases {
        r.outcome = Value::Unknown;
        r.values[0] = Value::Unknown;
    }
    let rule = ["1".parse()?];
    for support in [1, 2, 3] {
        p.policy.min_support = support;
        for data in 0..16 {
            let ids = ["é", "β", "1", "a"];
            let mut events: Vec<_> = ids
                .iter()
                .enumerate()
                .map(|(i, id)| {
                    observe(
                        id,
                        i / 2,
                        if i % 2 == 0 { "X0" } else { "Y" },
                        data & (1 << i) != 0,
                    )
                })
                .collect();
            events.push(explain("check"));
            let report = p.history(&rule, &events, 1000)?;
            let table = report.steps[4].scenarios.as_ref().ok_or("missing table")?;
            let actual = report.current.finding();
            assert_eq!(table.len(), 16);
            let mut seen = std::collections::BTreeSet::new();
            for row in table {
                assert!(seen.insert(&row.retained));
                let mut rebuilt = p.clone();
                for (i, id) in ids.iter().enumerate() {
                    let keep = row.retained.iter().any(|entry| entry == id);
                    assert_ne!(keep, row.withdrawn.iter().any(|entry| entry == id));
                    if keep {
                        let r = &mut rebuilt.study.cases[i / 2];
                        let cell = if i % 2 == 0 {
                            &mut r.values[0]
                        } else {
                            &mut r.outcome
                        };
                        *cell = if data & (1 << i) == 0 {
                            Value::Zero
                        } else {
                            Value::One
                        };
                    }
                }
                assert_eq!(row.finding, rebuilt.infer(&rule, 100)?.finding());
                assert_eq!(
                    row.minimal_support,
                    row.finding == actual
                        && !table
                            .iter()
                            .any(|r| r.finding == actual
                                && proper_subset(&r.retained, &row.retained))
                );
                assert_eq!(
                    row.minimal_withdrawal,
                    row.finding != actual
                        && !table
                            .iter()
                            .any(|r| r.finding != actual
                                && proper_subset(&r.withdrawn, &row.withdrawn))
                );
            }
        }
    }
    Ok(())
}

#[test]
fn explanations_are_opt_in_bounded_and_read_only() -> Result {
    let mut p = binary(1, &[(1, true); 13]);
    for row in &mut p.study.cases {
        row.outcome = Value::Unknown;
    }
    let rule = ["1".parse()?];
    let initial = p.history(&rule, &[explain("empty")], 41)?;
    assert_eq!(
        initial.steps[0].scenarios.as_deref(),
        Some(
            [Scenario {
                retained: vec![],
                withdrawn: vec![],
                finding: Finding::Underdetermined,
                minimal_support: true,
                minimal_withdrawal: false,
            }]
            .as_slice()
        )
    );
    assert!(matches!(
        p.history(&rule, &[explain("empty")], 40),
        Err(Error::Limit(_))
    ));
    let mut events: Vec<_> = (0..13)
        .map(|i| observe(&i.to_string(), i, "Y", true))
        .collect();
    let old = p.history(&rule, &events, 1000)?;
    assert!(old.steps.iter().all(|e| e.scenarios.is_none()));
    assert!(!serde_json::to_string(&old)?.contains("scenarios"));
    events.push(explain("over-limit"));
    assert!(matches!(
        p.history(&rule, &events, u64::MAX),
        Err(Error::Limit(_))
    ));
    events.remove(12);
    // At 75% of 13, ten successes suffice. Among twelve observed successes
    // there are C(12,10) minimal supports and C(12,3) minimal withdrawals.
    let largest = p.history(&rule, &events, 200_000)?;
    let all = largest.steps[12].scenarios.as_ref().ok_or("missing rows")?;
    assert_eq!(all.len(), 4096);
    assert_eq!(all.iter().filter(|r| r.minimal_support).count(), 66);
    assert_eq!(all.iter().filter(|r| r.minimal_withdrawal).count(), 220);
    events[0].id = "x".repeat(4096);
    assert!(matches!(
        p.history(&rule, &events, u64::MAX),
        Err(Error::Limit(_))
    ));
    let mut stale = vec![explain("x")];
    stale.push(Event {
        id: "y".into(),
        operation: Operation::Withdraw {
            previous: "x".into(),
        },
    });
    assert!(p.history(&rule, &stale, 1000).is_err());
    assert!(serde_json::from_str::<Operation>(r#"{"kind":"explain","value":true}"#).is_err());
    Ok(())
}
