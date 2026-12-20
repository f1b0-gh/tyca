use tyca_core::{charge, combination_pivot, name_index, same_name};

#[test]
fn lookup_is_exact_and_first() {
    let names = [b"a".as_slice(), b"ab", "é".as_bytes(), b"a", b"\0", b""];
    for key in [
        b"".as_slice(),
        b"a",
        b"ab",
        b"aa",
        b"\0",
        b"A",
        "é".as_bytes(),
        "e\u{301}".as_bytes(),
    ] {
        assert_eq!(
            name_index(&names.map(|name| same_name(name, key))),
            names.iter().position(|v| *v == key)
        );
    }
    assert_eq!(name_index(&[]), None);
}

#[test]
fn fuel_rejects_only_underflow() {
    for fuel in [0, 1, 2, 21, u64::MAX - 1, u64::MAX] {
        for cost in [0, 1, 21, u64::MAX] {
            assert_eq!(charge(fuel, cost), fuel.checked_sub(cost));
        }
    }
}

#[test]
fn every_combination_in_order() {
    assert_eq!(combination_pivot(0, &[0]), None);
    assert_eq!(combination_pivot(usize::MAX, &[usize::MAX - 2]), Some(0));
    for n in 0..=10 {
        for k in 0..=n {
            let mut reference: Vec<Vec<usize>> = (0..1_usize << n)
                .filter(|m| m.count_ones() as usize == k)
                .map(|m| (0..n).filter(|i| (1 << i) & m != 0).collect())
                .collect();
            reference.sort();
            let mut current: Vec<_> = (0..k).collect();
            for expected in reference {
                assert_eq!(current, expected);
                if let Some(p) = combination_pivot(n, &current) {
                    let first = current[p] + 1;
                    for (i, x) in current[p..].iter_mut().enumerate() {
                        *x = first + i;
                    }
                }
            }
            assert_eq!(combination_pivot(n, &current), None);
        }
    }
}
