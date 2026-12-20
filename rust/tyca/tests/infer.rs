mod common;
use common::binary;
use tyca::dtyca::{Completion, Decision, Verdict};
use tyca::{Counts, Request, Value};

type Result = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn fixed_matches_supply_stopping_counts_for_both_answers() -> Result {
    let Request::Infer {
        problem,
        rule,
        budget,
    } = serde_json::from_str(include_str!("../../../examples/infer.json"))?
    else {
        return Err("wrong operation".into());
    };
    let answer = problem.infer(&rule, budget)?;
    let Decision::Supported {
        verdict,
        stop: Some(stop),
        lower,
        upper,
    } = answer.decision
    else {
        return Err("missing stopping rule".into());
    };
    assert_eq!(verdict, Verdict::Underdetermined);
    assert_eq!((stop.yes_needed, stop.no_needed), (6, 2));
    assert_eq!(stop.outcome_cases.len(), 7);
    assert_eq!(
        lower.consistency,
        Counts {
            hits: 0,
            support: 7
        }
    );
    assert_eq!(
        upper.consistency,
        Counts {
            hits: 7,
            support: 7
        }
    );
    // Pooling adds 161 observed successes among 206 more matches.
    let mut pooled = binary(1, &(0..213).map(|i| (1, i < 161)).collect::<Vec<_>>());
    for r in &mut pooled.study.cases[206..] {
        r.outcome = Value::Unknown;
    }
    assert_eq!(pooled.infer(&rule, 1000)?.verdict(), Some(Verdict::Proved));
    Ok(())
}

fn compatible(observation: &[Value], world: usize) -> bool {
    observation.iter().enumerate().all(|(i, x)| match x {
        Value::Zero => world & (1 << i) == 0,
        Value::One => world & (1 << i) != 0,
        Value::Unknown => true,
        Value::Outside => false,
    })
}

fn evaluate(world: usize) -> Counts {
    let mut c = Counts::default();
    for row in 0..2 {
        let v = world >> (3 * row);
        if v & 3 != 0 {
            c.support += 1;
            c.hits += u64::from(v & 4 != 0);
        }
    }
    c
}

fn verify_fills(w: &Completion, evidence: &[Value]) -> Result {
    let mut world = 0;
    for i in 0..2 {
        let row = &evidence[3 * i..3 * i + 3];
        let val = if row.contains(&Value::Unknown) {
            let fill = w
                .fills
                .iter()
                .find(|f| f.case == i.to_string())
                .ok_or("missing fill")?;
            let bits = fill.configuration.as_bytes();
            usize::from(bits[0] == b'1')
                + 2 * usize::from(bits[1] == b'1')
                + 4 * usize::from(fill.outcome)
        } else {
            row.iter()
                .enumerate()
                .map(|(i, x)| usize::from(*x == Value::One) << i)
                .sum()
        };
        world |= val << (3 * i);
    }
    assert!(compatible(evidence, world));
    assert_eq!(evaluate(world), w.consistency);
    Ok(())
}

#[test]
fn every_two_case_partial_table_against_all_binary_completions() -> Result {
    let rule = ["1-".parse()?, "-1".parse()?];
    for mut n in 0..3_usize.pow(6) {
        let mut p = binary(2, &[(0, false); 2]);
        let evidence: Vec<_> = (0..6)
            .map(|_| {
                let x = [Value::Zero, Value::One, Value::Unknown][n % 3];
                n /= 3;
                x
            })
            .collect();
        for (r, values) in p.study.cases.iter_mut().zip(evidence.as_chunks::<3>().0) {
            r.values.copy_from_slice(&values[..2]);
            r.outcome = values[2];
        }
        let possible: Vec<_> = (0..64)
            .filter(|&x| compatible(&evidence, x))
            .map(evaluate)
            .collect();
        let answer = p.infer(&rule, 100)?;
        let range = answer.support.as_ref().ok_or("missing range")?;
        assert_eq!(
            Some(range.min_matches),
            possible.iter().map(|x| x.support).min()
        );
        assert_eq!(
            Some(range.max_matches),
            possible.iter().map(|x| x.support).max()
        );
        if range.max_matches == 0 {
            assert!(matches!(answer.decision, Decision::InsufficientSupport));
        } else if range.min_matches == 0 {
            assert!(matches!(answer.decision, Decision::UncertainSupport));
        } else {
            let Decision::Supported {
                lower,
                upper,
                verdict,
                ..
            } = answer.decision
            else {
                return Err("expected supported claim".into());
            };
            verify_fills(&lower, &evidence)?;
            verify_fills(&upper, &evidence)?;
            let (l, h) = (lower.consistency, upper.consistency);
            for c in &possible {
                assert!(l.hits * c.support <= c.hits * l.support);
                assert!(h.hits * c.support >= c.hits * h.support);
            }
            let passes = possible
                .iter()
                .filter(|c| 4 * c.hits >= 3 * c.support)
                .count();
            assert_eq!(
                verdict,
                if passes == possible.len() {
                    Verdict::Proved
                } else if passes == 0 {
                    Verdict::Refuted
                } else {
                    Verdict::Underdetermined
                }
            );
        }
    }
    Ok(())
}

#[test]
fn the_recorded_projection_replays_the_same_answer() -> Result {
    let tyca::Request::Infer {
        problem,
        rule,
        budget,
    } = serde_json::from_str(include_str!("../../../examples/infer.json"))?
    else {
        return Err("wrong operation".into());
    };
    let answer = problem.infer(&rule, budget)?;
    let policy = problem.policy;
    let mut packet = vec![
        u8::try_from(policy.numerator)?,
        u8::try_from(policy.denominator)?,
        u8::try_from(policy.min_support)?,
    ];
    let support = answer.support.as_ref().ok_or("missing support")?;
    assert_eq!(support.cells.len(), answer.field.eligible.len());
    packet.extend_from_slice(&support.cells);
    assert_eq!(tyca::decide_bytes(&packet), 5);
    assert_eq!(
        answer.verdict(),
        Some(tyca::dtyca::Verdict::Underdetermined)
    );
    Ok(())
}
