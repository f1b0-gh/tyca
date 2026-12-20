mod common;
use common::binary;
use tyca::dtyca::{Decision, Verdict};
use tyca::{Counts, Error, Problem, Regime, Request, Scope, Typing, Value};

type Result = std::result::Result<(), Box<dyn std::error::Error>>;

fn panel() -> std::result::Result<Problem, Box<dyn std::error::Error>> {
    let Request::Fit { problem, .. } =
        serde_json::from_str(include_str!("../../../examples/panel.json"))?
    else {
        return Err("wrong operation".into());
    };
    Ok(problem)
}

#[test]
fn the_simplified_rule_inherits_the_declared_field() -> Result {
    let mut p = panel()?;
    let fit = p.fit(10000)?;
    assert_eq!(fit.cover, ["-1".parse()?]);
    assert_eq!(
        fit.score.consistency,
        Counts {
            hits: 2,
            support: 2
        }
    );
    assert_eq!(fit.score.coverage, Some(fit.score.consistency));
    assert_eq!(fit.score.field.scored, ["1", "2", "3", "4"]);
    assert_eq!(fit.score.field.blocks["011"], ["5"]);
    assert_eq!(fit.score.field.outside[0].columns, ["A"]);
    assert_eq!(p.infer(&fit.cover, 100)?.verdict(), Some(Verdict::Proved));
    p.scope = Scope::All;
    assert!(matches!(p.score(&fit.cover), Err(Error::Inapplicable(_))));
    let blocked = p.infer(&fit.cover, 100)?;
    assert_eq!(blocked.verdict(), Some(Verdict::Inapplicable));
    assert!(blocked.support.is_none());
    p.field.remove(0);
    assert_eq!(p.score(&fit.cover).err(), Some(Error::Rule));
    let b = ["1".parse()?];
    let natural = p.score(&b)?;
    assert_eq!(
        natural.consistency,
        Counts {
            hits: 2,
            support: 3
        }
    );
    assert_eq!(natural.passes, Some(false));
    assert_eq!(p.infer(&b, 100)?.verdict(), Some(Verdict::Refuted));
    Ok(())
}

#[test]
fn explicit_field_order_and_union_count_each_case_once() -> Result {
    let mut p = panel()?;
    p.field.reverse();
    let score = p.score(&["1-".parse()?, "11".parse()?])?;
    assert_eq!(score.matched, ["1", "2"]);
    assert_eq!(score.successful, score.matched);
    assert_eq!(score.field.regime, Regime::Protocol);
    p.study.outcome.regime = Regime::Theoretical;
    p.study.cases[0].outcome = Value::Outside;
    p.study.cases[2].values[0] = Value::Unknown;
    let field = p.inspect()?;
    assert_eq!(field.typing, Typing::Theoretical);
    assert_eq!(field.outside[0].columns, ["Y"]);
    assert_eq!(field.missing[0].case, "3");
    assert_eq!(field.eligible, ["2", "3", "4"]);
    assert_eq!(field.scored, ["2", "4"]);
    for c in &mut p.study.cases {
        c.outcome = Value::Outside;
    }
    assert_eq!(p.inspect()?.typing, Typing::Empty);
    Ok(())
}

#[test]
fn missing_zeros_and_insufficient_support_are_distinct() -> Result {
    let mut p = binary(1, &[(0, false), (1, false)]);
    p.study.cases[1].values[0] = Value::Unknown;
    let b = ["1".parse()?];
    let s = p.score(&b)?;
    assert_eq!(s.passes, None);
    assert_eq!(s.coverage, None);
    assert_eq!(s.field.scored, ["0"]);
    let open = p.infer(&b, 10)?;
    assert_eq!(open.verdict(), None);
    assert!(matches!(open.decision, Decision::UncertainSupport));
    assert_eq!(open.support.ok_or("support")?.optional_cases, ["1"]);
    p.policy.min_support = 2;
    assert!(matches!(
        p.infer(&b, 10)?.decision,
        Decision::InsufficientSupport
    ));
    // Both occurrences of X share the same unknown measurement.
    let all = p.infer(&["0".parse()?, "1".parse()?], 20)?;
    assert_eq!(all.verdict(), Some(Verdict::Refuted));
    assert_eq!(all.support.ok_or("support")?.min_matches, 2);
    Ok(())
}

#[test]
fn malformed_evidence_and_exhaustion_cannot_produce_a_verdict() -> Result {
    let mut p = panel()?;
    assert!(matches!(p.fit(0), Err(Error::Limit(_))));
    assert!(matches!(p.search(0), Err(Error::Limit(_))));
    assert!(matches!(p.infer(&["-1".parse()?], 0), Err(Error::Limit(_))));
    p.study.cases[1].id = "1".into();
    assert!(matches!(p.inspect(), Err(Error::Identifier { .. })));
    p.study.cases.pop();
    p.study.cases[1].id = "2".into();
    p.study.cases[0].values.pop();
    assert!(matches!(p.inspect(), Err(Error::RowWidth(_))));
    p.field[1] = "A".into();
    assert!(matches!(p.inspect(), Err(Error::Identifier { .. })));
    p.field[1] = "nonexistent".into();
    assert!(matches!(p.inspect(), Err(Error::UnknownColumn(_))));
    p.policy.denominator = 0;
    assert_eq!(p.inspect().err(), Some(Error::Policy));
    assert!(matches!(binary(13, &[]).fit(10000), Err(Error::Limit(_))));
    assert!(matches!(
        binary(2, &[(1, true)]).fit(1000),
        Err(Error::Unsupported { cell: 0, count: 0 })
    ));
    Ok(())
}

#[test]
fn pairwise_intersection_does_not_establish_a_common_field() -> Result {
    let mut p = binary(3, &[(0, true); 3]);
    p.scope = Scope::Eligible;
    p.study.conditions[0].regime = Regime::Theoretical;
    for (i, c) in p.study.cases.iter_mut().enumerate() {
        c.values[i] = Value::Outside;
    }
    assert_eq!(p.inspect()?.typing, Typing::Empty);
    for i in 0..3 {
        let v = p.field.remove(i);
        assert_eq!(p.inspect()?.eligible.len(), 1);
        p.field.insert(i, v);
    }
    Ok(())
}
