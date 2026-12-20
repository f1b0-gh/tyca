mod common;
use common::binary;
use std::collections::BTreeMap;
use tyca::{Cube, Error};

fn names(ts: &[Cube]) -> Vec<String> {
    ts.iter().copied().map(String::from).collect()
}

// The oracle works with sets of configurations, without using the Rust
// library's mask, generalisation, prime or cover operations.
fn patterns(k: usize) -> BTreeMap<String, usize> {
    let mut candidates = BTreeMap::new();
    for mut n in 0..3_usize.pow(k as u32) {
        let term: String = (0..k)
            .map(|_| {
                let c = ['-', '0', '1'][n % 3];
                n /= 3;
                c
            })
            .collect();
        let mut matched = 0;
        for x in 0..1 << k {
            let bits = format!("{x:0k$b}");
            if term
                .chars()
                .zip(bits.chars())
                .all(|(c, b)| c == '-' || c == b)
            {
                matched |= 1 << x;
            }
        }
        candidates.insert(term, matched);
    }
    candidates
}

// Solve all functions together by dynamic programming over unions of ANY
// patterns. The tuple ordering implements the three independent tie breakers.
fn optima(candidates: &BTreeMap<String, usize>) -> BTreeMap<usize, (usize, usize, Vec<String>)> {
    let mut best = BTreeMap::from([(0, (0, 0, Vec::new()))]);
    for (text, set) in candidates {
        for (old, (n, cost, mut terms)) in best.clone() {
            terms.push(text.clone());
            let proposal = (
                n + 1,
                cost + text.chars().filter(|&c| c != '-').count(),
                terms,
            );
            let key = old | set;
            if best.get(&key).is_none_or(|x| proposal < *x) {
                best.insert(key, proposal);
            }
        }
    }
    best
}

#[test]
fn all_276_truth_functions_through_three_inputs() -> Result<(), Error> {
    for k in 1..=3 {
        let candidates = patterns(k);
        let answers = optima(&candidates);
        assert_eq!(answers.len(), 1 << (1 << k));
        for (on, (_, _, optimum)) in answers {
            let rows: Vec<_> = (0..1 << k).map(|x| (x, on & (1 << x) != 0)).collect();
            let p = binary(k, &rows);
            let fit = p.fit(100000)?;
            let minimal = |pass: &dyn Fn(usize) -> bool| -> Vec<String> {
                candidates
                    .iter()
                    .filter(|&(_, &set)| {
                        pass(set)
                            && !candidates
                                .values()
                                .any(|&larger| larger != set && set & larger == set && pass(larger))
                    })
                    .map(|(s, _)| s.clone())
                    .collect()
            };
            assert_eq!(names(&fit.primes), minimal(&|s| s & on == s));
            assert_eq!(names(&fit.cover), optimum);
            assert_eq!(fit.score.consistency.hits, on.count_ones() as u64);
            assert_eq!(p.score(&fit.cover)?.matched, fit.score.matched);
            let found: Vec<_> = p
                .search(100000)?
                .terms
                .into_iter()
                .map(|t| String::from(t.term))
                .collect();
            assert_eq!(
                found,
                minimal(&|s| (s & on).count_ones() * 4 >= s.count_ones() * 3)
            );
        }
    }
    Ok(())
}

#[test]
fn empirical_minimality_must_check_non_immediate_subterms() -> Result<(), Error> {
    let mut rows = vec![(7, true), (3, false), (5, false), (6, false)];
    rows.extend([(1, true); 5]);
    let p = binary(3, &rows);
    for one_drop in ["-11", "1-1", "11-"] {
        assert_eq!(p.score(&[one_drop.parse()?])?.passes, Some(false));
    }
    let terms = p.search(10000)?.terms;
    assert!(terms.iter().any(|t| String::from(t.term) == "--1"));
    assert!(!terms.iter().any(|t| String::from(t.term) == "111"));
    Ok(())
}

#[test]
fn archived_implementation_regressions() -> Result<(), Error> {
    use tyca::{Counts, Scope, Value};
    let mut p = binary(1, &[(0, true), (1, true)]);
    p.policy.numerator = 1;
    p.policy.denominator = 1;
    let terms = p.search(1000)?.terms;
    assert_eq!(terms.len(), 1);
    assert_eq!(terms[0].term, "-".parse()?);
    assert_eq!(p.fit(1000)?.cover, ["-".parse()?]);

    p.study.cases[0].values[0] = Value::One;
    p.study.cases[0].outcome = Value::Unknown;
    let term = &p.search(1000)?.terms[0];
    assert_eq!(
        term.consistency,
        Counts {
            hits: 1,
            support: 1
        }
    );
    assert_eq!(term.consistency, p.score(&[term.term])?.consistency);

    p.study.cases[0].outcome = Value::Zero;
    p.policy.denominator = 2;
    let term = &p.search(1000)?.terms[0];
    assert_eq!(
        term.consistency,
        Counts {
            hits: 1,
            support: 2
        }
    );
    assert_eq!(p.score(&[term.term])?.passes, Some(true));

    p.study.cases[1].values[0] = Value::Outside;
    p.scope = Scope::Eligible;
    assert!(p.search(1000)?.terms.is_empty());
    assert_eq!(p.inspect()?.outside[0].case, "1");
    assert_eq!("!".parse::<Cube>(), Err(Error::Rule));
    Ok(())
}
