mod common;
use common::binary;
use tyca::{
    dtyca::{Certification, Decision, Group, Verdict},
    fuzzy, mv, Counts, Error, Policy, Ratio, Record, Request, Scope, Value,
};
type Result = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn extension_changes_the_claim_and_keeps_source_evidence() -> Result {
    let Request::Extend {
        mut problem,
        source,
        rule,
        budget,
    } = serde_json::from_str(include_str!("../../../examples/extend.json"))?
    else {
        return Err("wrong operation".into());
    };
    for (outcome, expected) in [
        (Value::One, Verdict::Proved),
        (Value::Zero, Verdict::Refuted),
        (Value::Unknown, Verdict::Underdetermined),
        (Value::Outside, Verdict::Inapplicable),
    ] {
        problem.study.cases[3].outcome = outcome;
        let result = problem.extend(&source, &rule, budget)?;
        assert_eq!(result.local.verdict(), Some(Verdict::Proved));
        assert_eq!(result.preserved, Some(expected));
        assert_eq!(result.target.verdict(), Some(expected));
    }
    problem.policy.numerator = 3;
    problem.policy.denominator = 4;
    problem.study.cases[3].outcome = Value::Unknown;
    assert_eq!(
        problem.extend(&source, &rule, budget)?.preserved,
        Some(Verdict::Proved)
    );
    let mut extra = problem.study.cases[3].clone();
    extra.id = "new".into();
    problem.study.cases.push(extra);
    let ext = problem.extend(&source, &rule, budget)?;
    let Decision::Supported {
        stop: Some(s),
        lower,
        upper,
        ..
    } = ext.target.decision
    else {
        return Err("missing bounds".into());
    };
    assert_eq!(
        lower.consistency,
        Counts {
            hits: 3,
            support: 5
        }
    );
    assert_eq!(
        upper.consistency,
        Counts {
            hits: 5,
            support: 5
        }
    );
    assert_eq!((s.yes_needed, s.no_needed), (1, 2));
    assert!(problem.extend(&["absent".into()], &rule, budget).is_err());
    Ok(())
}

#[test]
fn exact_inus_requires_every_witness_in_the_same_field() -> Result {
    let Request::Certify { mut problem, term } =
        serde_json::from_str(include_str!("../../../examples/inus.json"))?
    else {
        return Err("wrong request".into());
    };
    let Certification::Certified {
        support,
        literals,
        outside_success,
        irredundant,
    } = problem.certify(term)?
    else {
        return Err("expected exact evidence".into());
    };
    assert_eq!(support, ["c1"]);
    assert_eq!(outside_success.as_deref(), Some("c4"));
    assert!(irredundant && literals.values().all(|l| l.inus));
    assert_eq!(literals["A"].deletion_fails.as_deref(), Some("c3"));
    assert_eq!(literals["A"].alone_fails.as_deref(), Some("c2"));
    problem.study.cases.truncate(1);
    assert!(matches!(
        problem.certify(term)?,
        Certification::Certified {
            irredundant: false,
            ..
        }
    ));
    problem.study.cases[0].outcome = Value::Unknown;
    assert!(matches!(
        problem.certify(term)?,
        Certification::Incomplete { .. }
    ));
    problem.study.cases[0].outcome = Value::Zero;
    assert!(matches!(
        problem.certify(term)?,
        Certification::Counterexample { .. }
    ));
    problem.study.cases[0].outcome = Value::Outside;
    assert!(matches!(
        problem.certify(term)?,
        Certification::Inapplicable { .. }
    ));
    Ok(())
}

#[test]
fn register_covers_ordered_pairs_and_blocks_bad_partitions() -> Result {
    let Request::Register {
        problem,
        mut groups,
        rules,
        budget,
    } = serde_json::from_str(include_str!("../../../examples/register.json"))?
    else {
        return Err("wrong request".into());
    };
    let r = problem.register(&groups, &rules, budget)?;
    assert_eq!(r.assessments.len(), 6);
    assert_eq!(r.entries.len(), 12);
    let mut seen = std::collections::BTreeSet::new();
    for e in r.entries {
        assert_ne!(e.source / 2, e.target / 2);
        assert_eq!(e.source % 2, e.target % 2);
        assert!(seen.insert((e.source, e.target)));
    }
    assert!(!r.all_resolved && !r.all_replicated);
    assert!(problem.register(&groups[..1], &rules, budget).is_err());
    assert!(problem.register(&groups, &rules, 0).is_err());
    groups.push(Group {
        name: "overlap".into(),
        cases: vec!["c2".into()],
    });
    assert!(problem.register(&groups, &rules, budget).is_err());
    Ok(())
}

#[test]
fn all_20439_partial_conjunction_tables() -> Result {
    // Independent bit expansion on X,Z,Y. Each world contributes two
    // integer counts. Build their Cartesian sum without calling the solver.
    for n in 1..=3 {
        for mut number in 0..27_usize.pow(n) {
            let mut p = binary(2, &vec![(0, false); n as usize]);
            let mut pairs = vec![(0_u64, 0_u64)];
            for case in &mut p.study.cases {
                let mut next = || {
                    let v = [Value::Zero, Value::One, Value::Unknown][number % 3];
                    number /= 3;
                    v
                };
                case.values = vec![next(), next()];
                case.outcome = next();
                let mut more = Vec::new();
                for bits in 0..8 {
                    if [case.values[0], case.values[1], case.outcome]
                        .iter()
                        .enumerate()
                        .any(|(i, &v)| {
                            v != Value::Unknown && (v == Value::One) != (bits & (1 << i) != 0)
                        })
                    {
                        continue;
                    }
                    for &(h, s) in &pairs {
                        more.push((h + u64::from(bits == 7), s + u64::from(bits & 3 == 3)));
                    }
                }
                pairs = more;
            }
            let a = p.infer(&["11".parse()?], n.into())?;
            let support = a.support.ok_or("missing support")?;
            assert_eq!(Some(support.min_matches), pairs.iter().map(|t| t.1).min());
            assert_eq!(Some(support.max_matches), pairs.iter().map(|t| t.1).max());
            if support.min_matches == 0 {
                assert!(!matches!(a.decision, Decision::Supported { .. }));
                continue;
            }
            let Decision::Supported { lower, upper, .. } = a.decision else {
                return Err("missing endpoints".into());
            };
            for c in [lower.consistency, upper.consistency] {
                assert!(pairs.contains(&(c.hits, c.support)));
            }
            for (h, s) in pairs {
                assert!(h * lower.consistency.support >= s * lower.consistency.hits);
                assert!(h * upper.consistency.support <= s * upper.consistency.hits);
            }
        }
    }
    let mut wide = binary(63, &[(0, false)]);
    wide.study.cases[0].values.fill(Value::Unknown);
    assert!(matches!(
        wide.infer(&["1".repeat(63).parse()?], 1)?.decision,
        Decision::UncertainSupport
    ));
    Ok(())
}

fn ratio(numerator: i128, denominator: i128) -> Option<Ratio> {
    Some(Ratio {
        numerator,
        denominator,
    })
}

#[test]
fn fuzzy_gateway_and_crisp_reduction() -> Result {
    let Request::Fuzzy { problem, rule } =
        serde_json::from_str(include_str!("../../../examples/fuzzy.json"))?
    else {
        return Err("wrong request".into());
    };
    let result = problem.score(&rule)?;
    assert_eq!(result.score.standard.consistency, ratio(27, 35));
    assert_eq!(result.score.weighted.consistency, ratio(5, 9));
    assert_eq!(result.score.delta, ratio(68, 315));
    assert_eq!(result.score.crossing, Some(true));
    assert!(result.order[0].inversion.is_some());
    assert_eq!(
        problem.score(&["-1".parse()?])?.score.weighted.consistency,
        ratio(9, 10)
    );
    assert_eq!(
        problem
            .score(&["1-".parse()?, "1-".parse()?])?
            .score
            .weighted
            .consistency,
        ratio(5, 9)
    );
    assert!(problem.search(0).is_err());
    assert!(problem
        .search(10000)?
        .iter()
        .any(|x| String::from(x.term) == "-1"));
    for x in [
        "0.0000001",
        "NaN",
        "-0.1",
        "1.01",
        "0.",
        "1e0",
        "",
        "00",
        "١",
    ] {
        assert!(fuzzy::Degree::try_from(x.to_owned()).is_err());
    }
    let mut p = problem;
    for r in &mut p.cases {
        r.weight = "0".to_owned().try_into()?;
    }
    let s = p.score(&rule)?.score.weighted;
    assert!(s.consistency.is_none() && s.coverage.is_none() && s.passes.is_none());
    for r in &mut p.cases {
        r.weight = "1".to_owned().try_into()?;
        r.values[0] = "1".to_owned().try_into()?;
        r.outcome = if r.id == "u1" { "1" } else { "0" }.to_owned().try_into()?;
    }
    let report = p.score(&rule)?;
    assert_eq!(report.score.weighted.consistency, ratio(1, 6));
    assert_eq!(report.score.delta, ratio(0, 1));
    assert!(!report.order[0].comparable);
    Ok(())
}

#[test]
fn nominal_equality_level_domains_and_both_crossing_directions() -> Result {
    let Request::Mv {
        mut problem,
        term,
        budget,
    } = serde_json::from_str(include_str!("../../../examples/mv.json"))?
    else {
        return Err("wrong request".into());
    };
    let answer = problem.analyse(&term, budget)?;
    let g = &answer.zero_gaps["X"];
    assert_eq!(g.delta, ratio(1, 9));
    assert_eq!(g.crossing, Some(true));
    assert_eq!(answer.columns[0].nesting_violations.len(), 3);
    assert_eq!(answer.columns[0].structural_zeros, ["c7", "c8", "c9"]);
    assert_eq!(
        answer.score.ok_or("score")?.consistency,
        Counts {
            hits: 4,
            support: 6
        }
    );
    let policy = Policy {
        numerator: 3,
        denominator: 4,
        min_support: 1,
    };
    let g = mv::gap(
        Counts {
            hits: 3,
            support: 4,
        },
        Counts {
            hits: 0,
            support: 1,
        },
        policy,
    )?;
    assert_eq!(g.delta, ratio(-3, 20));
    assert_eq!(g.crossing, Some(true));
    assert!(mv::gap(Counts::default(), Counts::default(), policy)?
        .delta
        .is_none());
    problem.scope = Scope::All;
    assert_eq!(
        problem.analyse(&term, budget)?.inference.verdict(),
        Some(Verdict::Inapplicable)
    );
    problem.scope = Scope::Eligible;
    problem.cases[0].values[0].defined = None;
    assert_eq!(problem.analyse(&term, budget)?.columns[0].outside, ["c1"]);
    for n in [3, 63, 64, 65] {
        problem.conditions[0].levels = (0..n).map(|i| i.to_string()).collect();
        assert_eq!(
            problem.analyse(&term, budget)?.inference.field.scored.len(),
            5
        );
    }
    problem.conditions[0].levels.push("1".into());
    assert!(problem.analyse(&term, budget).is_err());
    Ok(())
}

#[test]
fn replay_detects_stale_policy() -> Result {
    let input = include_bytes!("../../../examples/extend.json");
    let mut record = serde_json::to_value(Record::run(input)?)?;
    Record::replay(&serde_json::to_vec(&record)?)?;
    record["request"]["problem"]["policy"]["numerator"] = 0.into();
    assert!(Record::replay(&serde_json::to_vec(&record)?).is_err());
    assert_eq!(
        binary(1, &[]).score(&["--".parse()?]).err(),
        Some(Error::Rule)
    );
    Ok(())
}

#[test]
fn replay_rejects_duplicate_members_before_comparing_values() -> Result {
    let study = include_bytes!("../../../examples/panel.json");
    let record = serde_json::to_string(&Record::run(study)?)?;
    let ambiguous = record.replacen(
        r#""report":{"op":"#,
        r#""report":{"o\u0070":"score","op":"#,
        1,
    );
    assert_ne!(record, ambiguous);
    assert!(Record::replay(ambiguous.as_bytes()).is_err());
    let nested = record.replacen(r#""hits":"#, r#""hits":0,"hits":"#, 1);
    assert_ne!(record, nested);
    assert!(Record::replay(nested.as_bytes()).is_err());
    Ok(())
}

#[test]
fn original_request_is_retained_and_replayable() -> Result {
    let source = include_str!("../../../examples/panel.json").replace("\"A\"", r#""\u0041""#);
    let bytes = Record::retaining_input(source.as_bytes())?;
    assert!(bytes.starts_with(format!("{{\"request\":{source},\"report\":").as_bytes()));
    Record::replay(&bytes)?;
    assert!(Record::retaining_input(format!("{source} null").as_bytes()).is_err());
    Ok(())
}
