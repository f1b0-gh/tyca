use tyca_core::{intersection_count, meets, status_code};

#[test]
fn regime_encoding() {
    for regime in 0..=u8::MAX {
        let expected = match regime {
            0 | 1 => 0,
            2 => 2,
            _ => 255,
        };
        assert_eq!(status_code(u32::MAX, regime), expected);
        assert_eq!(status_code(1, regime), expected);
        assert_eq!(status_code(0, regime), if regime <= 2 { 1 } else { 255 });
    }
}
#[test]
fn count_full_masks_only() {
    assert_eq!(intersection_count(&[], &[]), Some(0));
    assert_eq!(intersection_count(&[true], &[]), None);
    assert_eq!(
        intersection_count(&[true, false, true], &[true, true, false]),
        Some(1)
    );
}
#[test]
fn inclusive_widened_arithmetic() {
    assert!(meets(3, 4, 3, 4));
    assert!(!meets(2, 4, 3, 4));
    assert!(meets(u64::MAX, u64::MAX, u32::MAX, u32::MAX));
    assert!(!meets(u64::MAX - 1, u64::MAX, u32::MAX, u32::MAX));
    assert!(!meets(0, 0, 0, 1));
    assert!(!meets(0, 1, 0, 0));
    assert!(!meets(2, 1, 1, 1));
}

#[test]
fn signed_inversion_and_guard() {
    use tyca_core::row_interval;
    for base in [i128::MIN, -(1 << 80) - 1, (1 << 80) + 1, i128::MAX] {
        assert!(row_interval(base, false, 0, u64::MAX, 1, true).is_none());
    }
    for base in [-(1 << 80), 0, 1 << 80] {
        for up in [false, true] {
            for target in [false, true] {
                assert!(row_interval(base, up, 0, u64::MAX, u64::MAX, target).is_some());
            }
        }
    }
}

#[test]
fn verdict_from_attained_counts() {
    use tyca_core::assess_bounds;
    assert_eq!(assess_bounds(false, (1, 2), 1, (0, 1), (2, 2), (3, 4)), 0);
    assert_eq!(assess_bounds(true, (0, 0), 1, (0, 0), (0, 0), (0, 1)), 1);
    assert_eq!(assess_bounds(true, (0, 1), 1, (0, 0), (1, 1), (0, 1)), 2);
    assert_eq!(assess_bounds(true, (4, 4), 1, (3, 4), (4, 4), (3, 4)), 3);
    assert_eq!(assess_bounds(true, (4, 5), 1, (1, 5), (2, 4), (3, 4)), 4);
    assert_eq!(assess_bounds(true, (5, 5), 1, (3, 5), (5, 5), (3, 4)), 5);
}
