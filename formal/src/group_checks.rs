//! Feasibility test for stage 2: the two MSM shortcuts of 3d05f4f give develop's point.

use crate::group::{add, msm, Sum, INFINITY};
use crate::host_log::{same_point, same_words, Words};
use crate::reference_transcript::Point;

/// The terms from `start` with a non-zero scalar and, if `drop_infinity`, a finite point.
pub fn kept(
    points: &[Point],
    scalars: &[Words],
    start: usize,
    drop_infinity: bool,
) -> (Vec<Point>, Vec<Words>) {
    let mut ps = Vec::new();
    let mut ss = Vec::new();
    let mut i = start;
    while i < points.len() {
        let skip =
            same_words(&scalars[i], &[0; 4]) || drop_infinity && same_point(&points[i], &INFINITY);
        if !skip {
            ps.push(points[i]);
            ss.push(scalars[i]);
        }
        i += 1;
    }
    (ps, ss)
}

/// Term 0 has scalar one, as `shplonk_q` has. develop sums every term with a non-zero scalar.
/// The optimised verifier leaves out term 0 and the points at infinity, then adds term 0.
pub fn check_msm_shortcuts(points: &[Point], scalars: &[Words], sums: &[Sum]) -> bool {
    if points.is_empty() || points.len() != scalars.len() || !same_words(&scalars[0], &[1, 0, 0, 0])
    {
        return true;
    }
    let (ps, ss) = kept(points, scalars, 0, false);
    let develop = msm(sums, &ps, &ss);
    let (qs, ts) = kept(points, scalars, 1, true);
    let ours = add(sums, &msm(sums, &qs, &ts), &points[0]);
    same_point(&ours, &develop)
}
