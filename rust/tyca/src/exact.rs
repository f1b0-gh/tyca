//! Exact differences for comparisons of two ratios. A zero denominator has
//! no score. Cancel common factors before forming signed cross products.
use crate::{Counts, Error};
use serde::Serialize;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct Ratio {
    pub numerator: i128,
    pub denominator: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

impl Ratio {
    pub(crate) fn new(n: i128, d: i128) -> Option<Self> {
        if d == 0 {
            return None;
        }
        let g = gcd(n.abs(), d);
        Some(Self {
            numerator: n / g,
            denominator: d / g,
        })
    }
    pub(crate) fn difference(a: Option<Self>, b: Option<Self>) -> Result<Option<Self>, Error> {
        let (Some(x), Some(y)) = (a, b) else {
            return Ok(None);
        };
        let g = gcd(x.denominator, y.denominator);
        let mul = |x: i128, y| x.checked_mul(y).ok_or(Error::Limit("exact difference"));
        let left = mul(x.numerator, y.denominator / g)?;
        let right = mul(y.numerator, x.denominator / g)?;
        Ok(Self::new(
            left - right,
            mul(x.denominator, y.denominator / g)?,
        ))
    }
    pub(crate) fn from_counts(c: Counts) -> Option<Self> {
        Self::new(c.hits.into(), c.support.into())
    }
}
