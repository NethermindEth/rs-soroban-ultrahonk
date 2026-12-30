//! Every host operation the verifier performs, as one trait.
//!
//! A [`Host`] is the caller's curve and hash. The verifier implements it on the Soroban
//! environment; the claims of the `formal` crate implement it with a recorder that logs each
//! call with its inputs and answers from claim inputs. Field arithmetic is not a host
//! operation: it runs in this crate.
//!
//! The point check and the infinity test of [`Curve`], [`Host::scalar`],
//! [`Host::point_bytes`] and [`Host::point_from_bytes`] take `&self`: each is a pure function of
//! its inputs, so a claim models it as a fixed function and does not log it. Every
//! other operation takes `&mut self` and is logged in the order it is called, except
//! [`Host::fr_inverse`]: its answer is a hint that the core checks, so a claim keeps those
//! requests in a separate list and does not compare them.
//!
//! [`crate::transcript::Keccak`] is the transcript's view of [`Host::keccak`]: its
//! `hash_first` is `keccak` of the key hash, the public inputs and the tail, in that order.

use crate::field::{Fr, Plain};
use crate::proof::Curve;

/// The caller's G1 group, Keccak-256, scalar inverse and pairing.
pub trait Host: Curve {
    /// A scalar in the form [`Self::g1_mul`] takes.
    type Scalar;

    /// `s` in the form [`Self::g1_mul`] takes. A pure function of `s`: a claim does not log it.
    fn scalar(&self, s: &Plain) -> Self::Scalar;

    /// The 64 bytes `x || y` of `point`. A pure function of the point: a claim does not log it.
    fn point_bytes(&self, point: &Self::Point) -> [u8; 64];

    /// The point with the 64 bytes `x || y`, which must encode a point on the curve or be zero,
    /// the point at infinity. Unchecked: bytes from a caller go through
    /// [`checked_point`](crate::proof::checked_point). A pure
    /// function of the bytes: a claim does not log it.
    fn point_from_bytes(&self, bytes: &[u8; 64]) -> Self::Point;

    /// Keccak-256 of `data`.
    fn keccak(&mut self, data: &[u8]) -> [u8; 32];

    /// The host's inverse of `x`: a hint that the caller must check, for example with
    /// [`Fr::checked_inverse`]. A host may trap when `x` is zero.
    fn fr_inverse(&mut self, x: &Fr) -> Fr;

    /// `Σ scalars[i] * points[i]` over every term given, as one host call.
    ///
    /// `points` and `scalars` must have the same length, from 1 to
    /// [`MAX_MSM_SIZE`](crate::shplemini::MAX_MSM_SIZE). The caller drops terms with a zero
    /// scalar before the call.
    fn g1_msm(&mut self, points: &[Self::Point], scalars: &[Plain]) -> Self::Point;

    /// `a + b`.
    fn g1_add(&mut self, a: &Self::Point, b: &Self::Point) -> Self::Point;

    /// `scalar * point`.
    fn g1_mul(&mut self, point: &Self::Point, scalar: &Self::Scalar) -> Self::Point;

    /// Whether `e(p0, [1]_2) * e(p1, [x]_2) == 1`. The implementer fixes the two G2 points:
    /// bb v6.1.0 honk_contract.hpp, pairing.
    fn pairing_check(&mut self, p0: &Self::Point, p1: &Self::Point) -> bool;
}
