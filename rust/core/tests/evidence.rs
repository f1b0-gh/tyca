use tyca_core::{decide_bytes, evidence, reconstruct};

#[test]
fn all_single_case_codes_and_header_errors() {
    // Nonmatch, match and uncertain match, each with Y = 0, 1 or unknown.
    for (case, expected) in [1, 1, 1, 4, 3, 5, 2, 2, 2, 0].into_iter().enumerate() {
        assert_eq!(decide_bytes(&[1, 1, 1, case as u8]), expected);
    }
    for case in 10..=255 {
        assert_eq!(decide_bytes(&[1, 1, 1, 9, case]), 255);
    }
    for bad in [&[][..], &[1], &[1, 1], &[1, 0, 1], &[2, 1, 1], &[0, 1, 0]] {
        assert_eq!(decide_bytes(bad), 255);
    }
    assert_eq!(decide_bytes(&[0, 1, 1, 3]), 3);
    assert_eq!(decide_bytes(&[1, 1, 1]), 1);
    assert_eq!(decide_bytes(&[3, 4, 1, 4, 4, 4, 5]), 3);
    assert_eq!(decide_bytes(&[3, 4, 1, 4, 4, 4, 5, 5]), 5);
}

#[test]
fn endpoints_use_distinct_denominators() {
    let v = evidence(&[4, 3, 6, 6, 7, 8], 0, 1, 2, 1);
    assert_eq!(v.code, 5);
    assert_eq!(v.range, (2, 6));
    assert_eq!(v.lower, (1, 5));
    assert_eq!(v.upper, (3, 4));
    let large = evidence(&[5], 0, 1, 1, u64::MAX);
    assert_eq!(large.code, 1);
}

#[test]
fn all_neighbours_must_reconstruct_the_same_offset() {
    assert_eq!(reconstruct(&[]), None);
    assert_eq!(reconstruct(&[(2, 5), (3, 6)]), Some(-3));
    assert_eq!(reconstruct(&[(2, 5), (3, 7)]), None);
    assert_eq!(reconstruct(&[(2, i128::MIN)]), None);
    assert_eq!(
        reconstruct(&[(u64::MAX, -(1 << 80))]),
        Some(i128::from(u64::MAX) + (1 << 80))
    );
}

#[test]
fn assignments_visit_every_submask_before_stopping() {
    for mask in 0..=1023 {
        let mut current = Some(mask);
        for n in (0..=mask).rev().filter(|n| n & mask == *n) {
            assert_eq!(current, Some(n));
            current = tyca_core::previous_assignment(mask, n);
        }
        assert_eq!(current, None);
    }
    assert_eq!(tyca_core::previous_assignment(1 << 63, 1 << 63), Some(0));
}

#[test]
fn wire_matches_exhaustive_independent_worlds() {
    for a in 0..9 {
        for b in 0..9 {
            for c in 0..9 {
                let cells = [a, b, c];
                let mut worlds = Vec::new();
                for bits in 0..64 {
                    let mut hits = 0;
                    let mut matches = 0;
                    let mut feasible = true;
                    for (i, &byte) in cells.iter().enumerate() {
                        let x = (bits >> (2 * i)) & 1;
                        let y = (bits >> (2 * i + 1)) & 1;
                        feasible &=
                            (byte / 3 == 2 || byte / 3 == x) && (byte % 3 == 2 || byte % 3 == y);
                        hits += x * y;
                        matches += x;
                    }
                    if feasible {
                        worlds.push((hits, matches));
                    }
                }
                for k in 1..=4 {
                    for (p, q) in [(0, 1), (1, 3), (1, 2), (2, 3), (1, 1)] {
                        let n = worlds.iter().filter(|(_, s)| *s >= k).count();
                        let passing = worlds.iter().filter(|(h, s)| *h * q >= *s * p).count();
                        let expected = if n == 0 {
                            1
                        } else if n < worlds.len() {
                            2
                        } else if passing == n {
                            3
                        } else if passing == 0 {
                            4
                        } else {
                            5
                        };
                        assert_eq!(decide_bytes(&[p, q, k, a, b, c]), expected);
                    }
                }
            }
        }
    }
}

#[test]
fn disjunctions_return_real_witnesses_and_charge_each_assignment() {
    for width in 0..=4 {
        let n = 1u64 << width;
        for mask in 0..n {
            for fixed in 0..n {
                if fixed & mask != 0 {
                    continue;
                }
                for pattern in 0..n {
                    let rule = [(n - 1, pattern), (3, 1)];
                    let mut hit = None;
                    let mut miss = None;
                    let mut cost = 0;
                    for sub in (0..n).rev().filter(|s| s & mask == *s) {
                        let bits = fixed | sub;
                        if rule.iter().any(|&(m, p)| bits & m == p) {
                            hit = Some(bits);
                        } else {
                            miss = Some(bits);
                        }
                        cost += 1;
                        if hit.is_some() && miss.is_some() {
                            break;
                        }
                    }
                    assert!(
                        tyca_core::classify_assignments(&rule, fixed, mask, cost - 1).is_none()
                    );
                    let result = tyca_core::classify_assignments(&rule, fixed, mask, cost + 1);
                    assert_eq!(
                        result.map(|r| ((r.hit, r.miss), r.left)),
                        Some(((hit, miss), 1))
                    );
                }
            }
        }
    }
}
