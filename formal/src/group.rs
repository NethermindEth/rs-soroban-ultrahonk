//! The host's group G1 in the claims: a sum of scalar multiples, written out over an addition
//! that the claim leaves open.
//!
//! The 64 zero bytes are the point at infinity, and adding it changes nothing. Every other sum
//! comes from the claim input `sums`, so a claim that holds for every `sums` holds for every
//! such addition. One verification adds finitely many pairs of points, so one `sums` agrees with
//! the real curve on all of them.

use crate::host_log::{same_point, Words};
use crate::reference_transcript::Point;

/// The point at infinity.
pub const INFINITY: Point = [0u8; 64];

/// `a + b = sum`.
#[derive(Clone, Copy)]
pub struct Sum {
    pub a: Point,
    pub b: Point,
    pub sum: Point,
}

/// The first entry of `sums` for `a + b`, or infinity when there is none.
fn listed(sums: &[Sum], a: &Point, b: &Point) -> Point {
    let mut i = 0;
    while i < sums.len() {
        if same_point(&sums[i].a, a) && same_point(&sums[i].b, b) {
            return sums[i].sum;
        }
        i += 1;
    }
    INFINITY
}

/// `a + b`.
pub fn add(sums: &[Sum], a: &Point, b: &Point) -> Point {
    if same_point(a, &INFINITY) {
        return *b;
    }
    if same_point(b, &INFINITY) {
        return *a;
    }
    listed(sums, a, b)
}

/// `scalar * point`: double and add, from bit 255 down.
pub fn mul(sums: &[Sum], point: &Point, scalar: &Words) -> Point {
    let mut acc = INFINITY;
    let mut i = 256;
    while i > 0 {
        i -= 1;
        acc = add(sums, &acc, &acc);
        if (scalar[i / 64] >> (i % 64)) & 1 == 1 {
            acc = add(sums, &acc, point);
        }
    }
    acc
}

/// `Σ scalars[i] * points[i]`, added from the last term to the first. The slices must have the
/// same length.
pub fn msm(sums: &[Sum], points: &[Point], scalars: &[Words]) -> Point {
    let mut acc = INFINITY;
    let mut i = points.len();
    while i > 0 {
        i -= 1;
        acc = add(sums, &acc, &mul(sums, &points[i], &scalars[i]));
    }
    acc
}
