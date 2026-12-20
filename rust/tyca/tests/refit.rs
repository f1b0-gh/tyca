mod common;
use common::binary;
use std::collections::{BTreeMap, BTreeSet};
use tyca::dtyca::{Interval, Release, Verdict};
use tyca::{Counts, Error, Policy, Request};

type Result = std::result::Result<(), Box<dyn std::error::Error>>;

#[test]
fn same_lower_dimensional_evidence_different_full_fit() -> Result {
    let Request::Refit { release } =
        serde_json::from_str(include_str!("../../../examples/refit.json"))?
    else {
        return Err("wrong operation".into());
    };
    let answer = release.audit()?;
    assert_eq!(answer.verdict, Verdict::Underdetermined);
    assert_eq!(answer.feasible, Interval { lo: 108, hi: 109 });
    assert_eq!(answer.ask_at_least, [109]);
    assert_eq!(answer.identify_queries, 1);
    assert_eq!(answer.blocks[1].flip, [2]);
    for (w, cover) in [
        (
            answer.opposing.ok_or("no counterexample")?,
            vec!["-11", "11-"],
        ),
        (answer.supporting.ok_or("no example")?, vec!["-1-"]),
    ] {
        let cases: Vec<_> = release
            .sizes
            .iter()
            .zip(w.hits)
            .enumerate()
            .flat_map(|(x, (&n, y))| (0..n).map(move |i| (x, i < y)))
            .collect();
        assert_eq!(cases.len(), 625);
        let mut p = binary(3, &cases);
        let f = p.fit(10000)?;
        let text: String = f
            .labels
            .iter()
            .map(|b| if *b { '1' } else { '0' })
            .collect();
        assert_eq!(text, w.labels);
        assert_eq!(
            f.cover.into_iter().map(String::from).collect::<Vec<_>>(),
            cover
        );
        let score = p.score(&["-1-".parse()?])?;
        assert_eq!(
            score.consistency,
            Counts {
                hits: 167,
                support: 213
            }
        );
        assert_eq!(
            score.coverage,
            Some(Counts {
                hits: 167,
                support: 359
            })
        );
        for (remove, expected) in [(0, "1-"), (2, "-1")] {
            p.field = vec!["X0".into(), "X1".into(), "X2".into()];
            p.field.remove(remove);
            assert_eq!(p.fit(10000)?.cover, [expected.parse()?]);
        }
    }
    Ok(())
}

fn one_axis() -> Release {
    Release {
        version: "version 1".into(),
        conditions: vec!["A".into()],
        outcome: "Y".into(),
        policy: Policy {
            numerator: 3,
            denominator: 4,
            min_support: 1,
        },
        sizes: vec![4, 4],
        target: "01".into(),
        edges: vec![5],
        source: None,
    }
}

#[test]
fn tied_switches_retention_and_wide_counts() -> Result {
    let mut q = one_axis();
    let a = q.audit()?;
    assert_eq!(a.feasible, Interval { lo: 1, hi: 4 });
    assert_eq!(a.target, Interval { lo: 3, hi: 4 });
    assert_eq!(a.blocks[1].flip, [0, 1]);
    q.source = Some(vec![
        Counts {
            hits: 2,
            support: 4,
        },
        Counts::default(),
    ]);
    let fixed = q.audit()?;
    assert_eq!(fixed.verdict, Verdict::Proved);
    assert_eq!(fixed.feasible, Interval { lo: 3, hi: 3 });
    q.target = "11".into();
    assert_eq!(q.audit()?.verdict, Verdict::Refuted);
    q.source = Some(vec![
        Counts {
            hits: 0,
            support: 4,
        },
        Counts {
            hits: 1,
            support: 4,
        },
    ]);
    assert_eq!(q.audit().err(), Some(Error::Inconsistent));
    q.source = Some(vec![
        Counts {
            hits: 2,
            support: 1,
        },
        Counts::default(),
    ]);
    assert_eq!(q.audit().err(), Some(Error::Shape));
    q.source = None;
    q.sizes.fill(u64::MAX);
    q.edges[0] = u64::MAX;
    q.policy.numerator = u32::MAX;
    q.policy.denominator = u32::MAX;
    assert_eq!(
        q.audit()?.feasible,
        Interval {
            lo: 0,
            hi: u64::MAX.into()
        }
    );
    Ok(())
}

#[test]
fn reject_impossible_edge_cycles_before_a_scientific_answer() {
    let mut q = one_axis();
    q.sizes[0] = 0;
    assert_eq!(q.audit().err(), Some(Error::Inconsistent));
    q.edges[0] = 1;
    assert_eq!(
        q.audit().err(),
        Some(Error::Unsupported { cell: 0, count: 0 })
    );
    q.conditions.push("B".into());
    q.sizes = vec![1; 4];
    q.edges = vec![1, 1, 1, 0];
    q.target = "1111".into();
    assert_eq!(q.audit().err(), Some(Error::Inconsistent));
    q.edges.pop();
    assert_eq!(q.audit().err(), Some(Error::Shape));
    q.edges.push(1);
    q.target = "001?".into();
    assert_eq!(q.audit().err(), Some(Error::Shape));
}

#[test]
fn every_small_marginal_release_and_target_against_independent_worlds() -> Result {
    // Enumerate all success tables first. Group them solely by their public totals.
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for a in 0..=2 {
        for b in 0..=2 {
            for c in 0..=2 {
                for d in 0..=2 {
                    let labels: String = [a, b, c, d]
                        .map(|h| if h >= 1 { '1' } else { '0' })
                        .into_iter()
                        .collect();
                    groups
                        .entry(vec![a + b, a + c, b + d, c + d])
                        .or_default()
                        .push((d, labels));
                }
            }
        }
    }
    for (edges, mut worlds) in groups {
        worlds.sort();
        let mut q = one_axis();
        q.conditions.push("B".into());
        q.sizes = vec![2; 4];
        q.edges = edges;
        q.policy.numerator = 1;
        q.policy.denominator = 2;
        for t in 0..16 {
            q.target = format!("{t:04b}");
            let a = q.audit()?;
            let mut labels: Vec<_> = a.first.labels.chars().collect();
            let mut reconstruction = Vec::new();
            for block in &a.blocks {
                for &i in &block.flip {
                    labels[i] = if labels[i] == '1' { '0' } else { '1' };
                }
                for z in block.range.lo..=block.range.hi {
                    reconstruction.push((u64::try_from(z)?, labels.iter().collect::<String>()));
                }
            }
            assert_eq!(reconstruction, worlds);
            let accepted: Vec<_> = worlds
                .iter()
                .filter(|(_, l)| l == &q.target)
                .map(|w| i128::from(w.0))
                .collect();
            assert_eq!((a.target.lo..=a.target.hi).collect::<Vec<_>>(), accepted);
            let labels: BTreeSet<_> = worlds.iter().map(|w| &w.1).collect();
            assert_eq!(a.blocks.len(), labels.len());
            let switches = worlds
                .windows(2)
                .filter(|pair| (pair[0].1 == q.target) != (pair[1].1 == q.target))
                .map(|pair| i128::from(pair[1].0))
                .collect::<Vec<_>>();
            assert_eq!(a.ask_at_least, switches);
        }
    }
    Ok(())
}
