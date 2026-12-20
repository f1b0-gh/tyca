use tyca_core::{column_mask, edges_agree};

#[test]
fn permutations_and_extreme_positions_preserve_bits() {
    let source = [3, 0, 2, 1, 0];
    let order = [3, 2, 1, 4, 0];
    assert_eq!(column_mask(&source, &order, 1), Some(16));
    assert_eq!(column_mask(&source, &order, 2), Some(8));
    assert_eq!(column_mask(&source, &order, 3), Some(1));
    assert_eq!(column_mask(&source, &order, 0), Some(6));
    assert_eq!(column_mask(&source, &[], 0), Some(0));
    assert_eq!(column_mask(&source, &[0, 5], 0), None);
    assert_eq!(column_mask(&source, &[3; 64], 1), Some(u64::MAX));
    assert_eq!(column_mask(&source, &[3; 65], 1), None);
}

#[test]
fn every_serialized_edge_is_checked_once_in_order() {
    for k in 0..=6 {
        let n = 1usize << k;
        let base: Vec<_> = (0..n).map(|i| (i * i + 3) as i128).collect();
        let mut edges = Vec::new();
        // Locate neighbours independently, by distance and coordinate.
        for i in 0..n {
            for j in i + 1..n {
                if (i ^ j).is_power_of_two() {
                    edges.push((base[i] + base[j]) as u64);
                }
            }
        }
        assert!(edges_agree(&base, &edges));
        for p in 0..edges.len() {
            edges[p] += 1;
            assert!(!edges_agree(&base, &edges));
            edges[p] -= 1;
        }
        if !edges.is_empty() {
            assert!(!edges_agree(&base, &edges[1..]));
        }
        edges.push(0);
        assert!(!edges_agree(&base, &edges));
    }
    assert!(!edges_agree(&[3, -1, 1, 0], &[2, 4, 0, 1]));
    assert!(edges_agree(&[-2, 4, 3, 0], &[2, 1, 4, 3]));
    assert!(!edges_agree(&[i128::MAX, i128::MAX], &[0]));
    assert!(!edges_agree(&[i128::MIN, i128::MIN], &[0]));
    assert!(!edges_agree(&[0, 0, 0], &[0, 0, 0]));
}
