mod common;
use common::binary;
use tyca::{
    audit::{Declaration, Predicate},
    csv::CsvSchema,
    dtyca::{Finding, Operation, Strategy, Verdict},
    Counts, Error, ObservedCover, Ratio, Request, Scope, Value,
};

type Result = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn one_binary_reply_resolves_only_the_relevant_category() -> Result {
    let Request::Recode {
        mut problem,
        predicates,
        budget,
    } = serde_json::from_str(include_str!("../../../examples/recode.json"))?
    else {
        return Err("wrong operation".into());
    };
    let mut sets: Vec<_> = predicates.iter().map(Option::as_deref).collect();
    let report = problem.recode(&sets, budget)?;
    assert_eq!(report.inference.verdict(), Some(Verdict::Underdetermined));
    assert_eq!(report.stable_matches, Some(false));
    let q = report.question.ok_or("no offered measurement")?;
    assert_eq!((q.case.as_str(), q.column.as_str()), ("2", "X"));
    assert_eq!((q.if_yes, q.if_no), (Verdict::Refuted, Verdict::Proved));
    let positive = ["1".to_string(), "2".to_string()];
    sets[1] = Some(&positive);
    let known = problem.recode(&sets, budget)?;
    assert_eq!(known.stable_matches, Some(true));
    assert_eq!(known.inference.verdict(), Some(Verdict::Refuted));
    assert_eq!(
        known.score.ok_or("missing score")?.consistency,
        Counts {
            hits: 1,
            support: 2
        }
    );
    problem.cases[1].values[1].compatible = Some(Vec::new());
    assert!(problem.recode(&sets, budget).is_err());
    Ok(())
}

#[test]
fn adaptive_strategy_minimises_worst_case_and_preserves_input() -> Result {
    let Request::Design {
        mut problem,
        rule,
        budget,
    } = serde_json::from_str(include_str!("../../../examples/design.json"))?
    else {
        return Err("wrong operation".into());
    };
    let plan = problem.design(&rule, budget)?;
    assert_eq!(plan.initial, Finding::Underdetermined);
    assert_eq!(plan.worst_case, 2);
    let Strategy::Ask { zero, one, .. } = plan.strategy else {
        return Err("missing question".into());
    };
    assert!(matches!(
        *zero,
        Strategy::Decided {
            finding: Finding::Proved
        }
    ));
    assert!(matches!(*one, Strategy::Ask { .. }));
    assert_eq!(problem.study.cases[3].values, [Value::Unknown; 2]);
    assert!(matches!(problem.design(&rule, 1), Err(Error::Limit(_))));
    problem.study.cases[3].outcome = Value::One;
    assert_eq!(problem.design(&rule, budget)?.worst_case, 0);
    let Request::Infer {
        problem,
        rule,
        budget,
    } = serde_json::from_str(include_str!("../../../examples/infer.json"))?
    else {
        return Err("wrong operation".into());
    };
    assert_eq!(problem.design(&rule, budget)?.worst_case, 7);
    Ok(())
}

#[test]
fn withdrawal_cannot_rewrite_an_earlier_announcement() -> Result {
    let Request::History {
        problem,
        rule,
        mut events,
        budget,
    } = serde_json::from_str(include_str!("../../../examples/history.json"))?
    else {
        return Err("wrong operation".into());
    };
    let h = problem.history(&rule, &events, budget)?;
    assert_eq!(h.steps[0].justified, Some(false));
    assert_eq!(h.steps[2].justified, Some(true));
    assert_eq!(h.steps[3].finding, Finding::Refuted);
    assert_eq!(h.current.finding(), Finding::Underdetermined);
    events[4].operation = Operation::Withdraw {
        previous: "e2".into(),
    };
    assert!(problem.history(&rule, &events, budget).is_err());
    Ok(())
}

#[test]
fn observed_cover_handles_sparse_and_contradictory_evidence() -> Result {
    let mut p = binary(2, &[(3, true), (0, false)]);
    p.policy.numerator = 4;
    assert!(matches!(p.fit(1000), Err(Error::Unsupported { .. })));
    let ObservedCover::Covered {
        primes,
        cover,
        score,
    } = p.cover(1000)?
    else {
        return Err("missing cover".into());
    };
    assert_eq!(primes, ["-1".parse()?, "1-".parse()?]);
    assert_eq!(cover, ["-1".parse()?]);
    assert_eq!(
        score.coverage,
        Some(Counts {
            hits: 1,
            support: 1
        })
    );
    p.study.cases[1].values.fill(Value::One);
    let ObservedCover::Impossible { uncovered, .. } = p.cover(1000)? else {
        return Err("unexpected cover".into());
    };
    assert_eq!(uncovered, ["0"]);
    Ok(())
}

#[test]
fn archived_examples_preserve_ids_and_keep_counterfactuals_separate() -> Result {
    let Request::Audit {
        problem,
        rule,
        declaration,
    } = serde_json::from_str(include_str!("../../../examples/morbidity.json"))?
    else {
        return Err("wrong operation".into());
    };
    let a = problem.audit(&rule, &declaration)?;
    assert_eq!(a.score.matched, ["1", "5"]);
    assert_eq!(
        a.score.consistency,
        Counts {
            hits: 1,
            support: 2
        }
    );
    assert_eq!(
        a.counterfactual[0].counts,
        Counts {
            hits: 2,
            support: 3
        }
    );
    assert_eq!(
        a.counterfactual[0].change,
        Some(Ratio {
            numerator: 1,
            denominator: 6
        })
    );
    assert_eq!(a.c3, ["6"]);
    assert_eq!(a.agreement, None);
    let Request::Score { mut problem, rule } =
        serde_json::from_str(include_str!("../../../examples/minaret.json"))?
    else {
        return Err("wrong operation".into());
    };
    let s = problem.score(&rule)?;
    assert_eq!(s.field.eligible.len(), 21);
    let mut excluded = s
        .field
        .outside
        .iter()
        .map(|r| r.case.as_str())
        .collect::<Vec<_>>();
    excluded.sort();
    assert_eq!(excluded, ["AI", "GL", "NW", "OW", "UR"]);
    assert_eq!(s.matched.len(), 7);
    let short = problem.score(&["1-111".parse()?])?;
    assert_eq!(short.matched.len(), 8);
    assert!(short.matched.iter().any(|id| id == "BE"));
    for r in &mut problem.study.cases {
        if r.values[4] == Value::Outside {
            r.values[4] = Value::One;
        }
    }
    assert_eq!(problem.score(&rule)?.matched.len(), 12);
    assert_eq!(problem.score(&["1-111".parse()?])?.matched.len(), 13);
    Ok(())
}

#[test]
fn audit_detects_unresolved_circular_and_mismatched_declarations() -> Result {
    let mut p = binary(
        3,
        &[(7, true), (1, false), (5, false), (7, true), (7, true)],
    );
    p.scope = Scope::Eligible;
    p.study.cases[1].values[0] = Value::Outside;
    p.study.cases[2].values[0] = Value::Outside;
    let mut d = Declaration {
        column: "X0".into(),
        predicate: Some(Predicate::Is {
            column: "X1".into(),
            value: true,
        }),
        derived: Default::default(),
        add_back: Default::default(),
    };
    let t = ["1--".parse()?];
    assert_eq!(p.audit(&t, &d)?.agreement, Some(true));
    p.study.cases[2].values[1] = Value::Unknown;
    assert_eq!(p.audit(&t, &d)?.agreement, None);
    p.study.cases[1].values[1] = Value::One;
    assert_eq!(p.audit(&t, &d)?.predicted_only, ["1"]);
    d.derived.insert("X1".into(), vec!["X2".into()]);
    d.derived.insert("X2".into(), vec!["X1".into()]);
    assert!(p.audit(&t, &d).is_err());
    d.derived.insert("X2".into(), vec!["Y".into()]);
    assert!(p.audit(&t, &d).is_err());
    d.derived.clear();
    let p = binary(3, &[(7, true); 1]);
    let one = p.audit(&t, &d)?;
    assert!(one.small_sample);
    assert_eq!(one.leave_one_out[0].change, None);
    let p = binary(
        3,
        &[(7, true), (7, true), (7, false), (7, false), (7, false)],
    );
    let a = p.audit(&t, &d)?;
    assert!(!a.small_sample);
    assert_eq!(
        a.leave_one_out[2].change,
        Some(Ratio {
            numerator: 1,
            denominator: 10
        })
    );
    assert_eq!(a.leave_one_out[2].influential, Some(false));
    Ok(())
}

#[test]
fn csv_preserves_opaque_ids_and_rejects_malformed_input() -> Result {
    let p = binary(1, &[]);
    let schema = CsvSchema {
        version: "s".into(),
        id: "id".into(),
        conditions: p.study.conditions,
        outcome: p.study.outcome,
        field: p.field,
        scope: p.scope,
        policy: p.policy,
    };
    let a = schema.parse("\u{feff}id,X0,Y\r\n001,1,1\r\n\"x,\"\"z\",?,0\n\"a\nb\",!,0")?;
    assert_eq!(a.field.scored, ["001"]);
    assert_eq!(a.field.missing[0].case, "x,\"z");
    assert_eq!(a.field.outside[0].case, "a\nb");
    for input in [
        "1,,0",
        "1,0",
        "1,1,1,0",
        "\"a,0,1",
        "a\"x,0,1",
        "1,1,-1",
        "a,0,1\na,1,1",
        "a,1,1\r",
    ] {
        assert!(schema.parse(&format!("id,X0,Y\n{input}")).is_err());
    }
    Ok(())
}
