//! Pure arithmetic and mask operations shared by TYCA and DTYCA.
#![no_std]

/// 0 = usable, 1 = empty intersection, 2 = theoretical, 255 = invalid regime.
pub fn status_code(count: u32, regime: u8) -> u8 {
    if regime > 2 {
        255
    } else if count == 0 {
        1
    } else if regime == 2 {
        2
    } else {
        0
    }
}

/// Inclusive comparison of two proportions. A zero denominator never passes.
pub fn meets(hits: u64, support: u64, p: u32, q: u32) -> bool {
    support != 0
        && hits <= support
        && q != 0
        && p <= q
        && (hits as u128) * (q as u128) >= (support as u128) * (p as u128)
}

/// Count simultaneous membership without silently truncating unequal masks.
pub fn intersection_count(matches: &[bool], positives: &[bool]) -> Option<usize> {
    let n = matches.len();
    if positives.len() != n {
        return None;
    }
    let mut i = 0;
    let mut count = 0;
    while i < n {
        if matches[i] && positives[i] {
            count += 1;
        }
        i += 1;
    }
    Some(count)
}

/// Allowed pivot counts, switch position and interval after requiring a label.
/// An interval with its lower bound above its upper bound is empty.
pub struct RowInterval {
    pub lo: i128,
    pub hi: i128,
    pub split: i128,
    pub target_lo: i128,
    pub target_hi: i128,
}

/// Invert y = base ± z. Even a 63-edge path of u64 totals has |base| < 2^70.
/// Guard a wider interval so the primitive is total for arbitrary callers.
pub fn row_interval(
    base: i128,
    rising: bool,
    low: u64,
    high: u64,
    threshold: u64,
    target: bool,
) -> Option<RowInterval> {
    const LIMIT: i128 = 1 << 80;
    if base < -LIMIT {
        return None;
    }
    if base > LIMIT {
        return None;
    }
    let low = low as i128;
    let high = high as i128;
    let need = threshold as i128;
    let (lo, hi, split) = if rising {
        (low - base, high - base, need - base)
    } else {
        (base - high, base - low, base - need + 1)
    };
    let (target_lo, target_hi) = if rising == target {
        (if lo < split { split } else { lo }, hi)
    } else {
        (lo, if hi < split { hi } else { split - 1 })
    };
    Some(RowInterval {
        lo,
        hi,
        split,
        target_lo,
        target_hi,
    })
}

/// 0 observed, 1 unknown, 2 outside. Includes the outcome.
/// Taking the maximum gives exclusions priority over incomplete observations.
pub fn field_code(codes: &[u8]) -> u8 {
    let mut i = 0;
    let mut status = 0;
    while i < codes.len() {
        let v = codes[i];
        if v > status {
            status = v;
        }
        i += 1;
    }
    status
}

/// Classify attained bounds. Inputs summarise a nonempty completion family.
/// 0 inapplicable, 1 unsupported, 2 mixed support, 3 proved, 4 refuted, 5 open.
pub fn decision_code(
    applicable: bool,
    fewest: u64,
    most: u64,
    required: u64,
    lower_passes: bool,
    upper_passes: bool,
) -> u8 {
    if !applicable {
        0
    } else if most < required {
        1
    } else if fewest < required {
        2
    } else if lower_passes {
        3
    } else if !upper_passes {
        4
    } else {
        5
    }
}

/// Decide from the range of attainable support and two (hits, matches) pairs.
/// On a supported claim both pairs meet the minimum. The order of their
/// denominators can differ from the order of the consistency ratios.
pub fn assess_bounds(
    applicable: bool,
    support: (u64, u64),
    required: u64,
    lower: (u64, u64),
    upper: (u64, u64),
    cutoff: (u32, u32),
) -> u8 {
    let low = meets(lower.0, lower.1, cutoff.0, cutoff.1);
    let high = meets(upper.0, upper.1, cutoff.0, cutoff.1);
    decision_code(applicable, support.0, support.1, required, low, high)
}

/// A fuzzy observation contributes simultaneous, antecedent and outcome mass.
/// Widen before multiplying, so all u32 inputs are safe.
pub fn fuzzy_mass(x: u32, y: u32, w: u32) -> (u64, u64, u64) {
    let z = if x < y { x } else { y };
    let weight = w as u64;
    (weight * z as u64, weight * x as u64, weight * y as u64)
}

/// Keep a candidate only if it passes and no strict generalisation passes.
pub fn minimal(passes: bool, generalisations: &[bool]) -> bool {
    if !passes {
        return false;
    }
    let mut i = 0;
    while i < generalisations.len() {
        if generalisations[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Identified counts and verdict for independent, rule-relative observations.
/// Codes 0..=5 are as in decision_code. 255 denotes malformed evidence.
pub struct Evidence {
    pub range: (u64, u64),
    pub lower: (u64, u64),
    pub upper: (u64, u64),
    pub code: u8,
}

// Each cell stores 3 * match + outcome, with 0 false, 1 true, 2 unknown.
// Code 9 is outside. A missing measurement never changes applicability.
fn contributes(cell: u8, stat: u8) -> bool {
    match stat {
        0 => cell > 9,
        1 => cell == 9,
        2 => matches!(cell, 3..=5),
        3 => matches!(cell, 3..=8),
        4 => cell == 4,
        5 => matches!(cell, 3..=6) || cell == 8,
        6 => cell == 4 || cell == 5 || cell == 7 || cell == 8,
        _ => matches!(cell, 3..=5) || cell == 7 || cell == 8,
    }
}

// Separate scans avoid intermediate per-case allocations. No counter can
// exceed the length of the input slice.
fn tally(cells: &[u8], start: usize, stat: u8) -> u64 {
    let mut i = cells.len();
    let mut n = 0u64;
    while i > start {
        i -= 1;
        if contributes(cells[i], stat) {
            n += 1;
        }
    }
    n
}

/// Check the suffix beginning at start and compute both extrema. Only a
/// supported, applicable verdict licenses interpreting the consistency pairs.
pub fn evidence(cells: &[u8], start: usize, p: u32, q: u32, k: u64) -> Evidence {
    let range = (tally(cells, start, 2), tally(cells, start, 3));
    let lower = (tally(cells, start, 4), tally(cells, start, 5));
    let upper = (tally(cells, start, 6), tally(cells, start, 7));
    let code = if start > cells.len() || p > q || q == 0 || k == 0 || tally(cells, start, 0) != 0 {
        255
    } else {
        assess_bounds(tally(cells, start, 1) == 0, range, k, lower, upper, (p, q))
    };
    Evidence {
        range,
        lower,
        upper,
        code,
    }
}

/// Compact wire format. Three one-byte fields (p, q, minimum support)
/// followed by one complete or partial rule/outcome observation per byte.
pub fn decide_bytes(input: &[u8]) -> u8 {
    if input.len() < 3 {
        return 255;
    }
    evidence(input, 3, input[0] as u32, input[1] as u32, input[2] as u64).code
}

/// Each edge gives total = base + neighbour. Return the unique common
/// solution, rejecting empty rows, unsafe neighbours and inconsistent edges.
pub fn reconstruct(edges: &[(u64, i128)]) -> Option<i128> {
    let mut i = 0usize;
    let mut base = 0i128;
    while i < edges.len() {
        let (total, neighbour) = edges[i];
        if neighbour < -(1_i128 << 80) {
            return None;
        }
        if neighbour > 1_i128 << 80 {
            return None;
        }
        let v = total as i128 - neighbour;
        if i != 0 && v != base {
            return None;
        }
        base = v;
        i += 1;
    }
    if i == 0 {
        None
    } else {
        Some(base)
    }
}

/// Greatest submask below the current assignment, including zero as the
/// final assignment. The initial assignment of a term is the full mask.
pub fn previous_assignment(mask: u64, current: u64) -> Option<u64> {
    if current == 0 {
        None
    } else {
        Some((current - 1) & mask)
    }
}

/// Representatives for all possible truth values of a disjunction on one case.
pub struct Alternatives {
    /// An assignment making the rule true, if one exists.
    pub hit: Option<u64>,
    /// An assignment making the rule false, if one exists.
    pub miss: Option<u64>,
    /// Unspent assignment evaluations.
    pub left: u64,
}

fn satisfies(rule: &[(u64, u64)], bits: u64) -> bool {
    let mut i = 0;
    while i < rule.len() {
        let (mask, ones) = rule[i];
        if bits & mask == ones {
            return true;
        }
        i += 1;
    }
    false
}

fn representatives(truth: bool, last: u64, other: Option<u64>, left: u64) -> Alternatives {
    if truth {
        Alternatives {
            hit: Some(last),
            miss: other,
            left,
        }
    } else {
        Alternatives {
            hit: other,
            miss: Some(last),
            left,
        }
    }
}

/// Evaluate every distinct truth value of a disjunction on `fixed | subset`,
/// for subsets of `free`. Each term is a (mask, required ones) pair. Stop as
/// soon as both answers have witnesses. Exhaustion produces no partial answer.
pub fn classify_assignments(
    rule: &[(u64, u64)],
    fixed: u64,
    free: u64,
    fuel: u64,
) -> Option<Alternatives> {
    if fuel == 0 {
        return None;
    }
    let truth = satisfies(rule, fixed | free);
    let mut last = free;
    let mut left = fuel - 1;
    while let Some(next) = previous_assignment(free, last) {
        if left == 0 {
            return None;
        }
        left -= 1;
        let bits = fixed | next;
        if satisfies(rule, bits) != truth {
            return Some(representatives(truth, fixed | last, Some(bits), left));
        }
        last = next;
    }
    Some(representatives(truth, fixed | last, None, left))
}

/// Pack equality to a measurement code in declared field order, first bit
/// most significant. Reject an absent column or an unrepresentable width.
pub fn column_mask(values: &[u8], columns: &[usize], wanted: u8) -> Option<u64> {
    if columns.len() > 64 {
        return None;
    }
    let mut i = 0;
    let mut mask = 0;
    while i < columns.len() {
        let column = columns[i];
        if column >= values.len() {
            return None;
        }
        let bit = if values[column] == wanted { 1 } else { 0 };
        mask = mask * 2 + bit;
        i += 1;
    }
    Some(mask)
}

fn edge_sum(left: i128, right: i128, total: u64) -> bool {
    let bound = 1i128 << 80;
    if left < -bound || left > bound || right < -bound || right > bound {
        return false;
    }
    left + right == total as i128
}

/// Consume the edges at i backwards. The public order is ascending vertex,
/// then ascending bit among its zero coordinates.
fn check_neighbours(base: &[i128], edges: &[u64], i: usize, mut end: usize) -> Option<usize> {
    let mut stride = base.len() / 2;
    while stride != 0 {
        if i & stride == 0 {
            let j = i | stride;
            if j >= base.len() || end == 0 {
                return None;
            }
            end -= 1;
            if !edge_sum(base[i], base[j], edges[end]) {
                return None;
            }
        }
        stride /= 2;
    }
    Some(end)
}

/// Check every ordered marginal sum independently of the reconstruction
/// algorithm. The caller validates the cube dimension and the pivot.
pub fn edges_agree(base: &[i128], edges: &[u64]) -> bool {
    let mut end = edges.len();
    let mut i = base.len();
    while i != 0 {
        i -= 1;
        let Some(next) = check_neighbours(base, edges, i, end) else {
            return false;
        };
        end = next;
    }
    end == 0
}

/// A work unit is indivisible. No truncation or wrapping on exhaustion.
pub fn charge(fuel: u64, cost: u64) -> Option<u64> {
    if cost > fuel {
        None
    } else {
        Some(fuel - cost)
    }
}

/// Compare the complete UTF-8 bytes. No folding, normalization or sentinels.
pub fn same_name(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Resolve the first equal name in column order. Keeping comparisons
/// separate avoids nested borrowed slices in the extraction boundary.
pub fn name_index(matches: &[bool]) -> Option<usize> {
    let mut i = 0;
    while i < matches.len() {
        if matches[i] {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Rightmost entry which leaves room for a strictly increasing suffix.
/// The caller fills the new suffix consecutively starting at `selected[j] + 1`.
pub fn combination_pivot(n: usize, selected: &[usize]) -> Option<usize> {
    let k = selected.len();
    if k > n {
        return None;
    }
    let mut j = k;
    while j != 0 {
        j -= 1;
        if selected[j] < n - k + j {
            return Some(j);
        }
    }
    None
}
