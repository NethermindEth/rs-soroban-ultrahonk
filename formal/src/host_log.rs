//! The recording host of the claims: one [`HostLog`] serves both the core (through
//! [`Host`], [`Curve`] and [`Keccak`]) and the references (through [`Keccak`], the `*_u256`
//! methods and [`CurveCheck`]), so both sides write the same [`Call`] log.
//!
//! No host operation is modelled. A logged call appends a [`Call`] with its inputs and returns
//! the next answer of its kind from the claim's [`Answers`]. The curve check rejects exactly the
//! points in `bad` and is not logged: it is a pure function of the point. Each verifier checks
//! that the coordinates are below p before it asks. A claim that holds
//! for every `Answers` and `bad` covers the real host only if that host meets the conditions
//! that `README.md` lists under "What the host must do".
//!
//! [`Host::fr_inverse`] is a core-only hint. The references compute each inverse in the field
//! with crypto-bigint, as develop's host field arithmetic does, so the hint is not a [`Call`]:
//! it goes to the separate list `hints`, and the core checks every answer it uses.
//!
//! One `HostLog` passes through every stage of a verification, so the stage logs concatenate.

use crate::reference_proof::{fp_in_range, CurveCheck};
use crate::reference_transcript::Point;
use crate::reference_verify::word_at;
use crypto_bigint::U256;
use ultrahonk_core::field::{Fr, Plain};
use ultrahonk_core::host::Host;
use ultrahonk_core::proof::{Curve, Word};
use ultrahonk_core::public_inputs::PublicInputs;
use ultrahonk_core::shplemini::MAX_MSM_SIZE;
use ultrahonk_core::transcript::Keccak;

/// A scalar as the host takes it: its canonical value, least significant 64-bit word first.
pub type Words = [u64; 4];

/// One logged host call with its inputs. Points are the 64 bytes `x || y`.
pub enum Call {
    /// Keccak-256 of the bytes.
    Keccak(Vec<u8>),
    /// `Σ scalars[i] * points[i]`; both vectors have the same length.
    G1Msm(Vec<Point>, Vec<Words>),
    /// `a + b`.
    G1Add(Point, Point),
    /// `scalar * point`.
    G1Mul(Point, Words),
    /// `e(p0, [1]_2) * e(p1, [x]_2) == 1`.
    PairingCheck(Point, Point),
}

/// The host's answers. Call `i` of a kind returns entry `i` of its slice, or zeros (`false`)
/// past the end. `points` serves `G1Msm`, `G1Add` and `G1Mul` together, in call order.
#[derive(Clone, Copy)]
pub struct Answers<'a> {
    pub digests: &'a [[u8; 32]],
    pub inverses: &'a [[u8; 32]],
    pub points: &'a [Point],
    pub pairings: &'a [bool],
}

/// A host that logs every call and answers from [`Answers`].
pub struct HostLog<'a> {
    /// The points the curve check rejects, each `x || y`.
    pub bad: &'a [Point],
    /// The bytes [`Keccak::hash_first`] puts between the key hash and the tail.
    pub public_inputs: &'a [u8],
    pub answers: Answers<'a>,
    /// Every logged call, in order.
    pub calls: Vec<Call>,
    /// The scalar of every [`Host::fr_inverse`] call, in order. Its length is the count of
    /// `answers.inverses` used.
    pub hints: Vec<Words>,
    /// Answers used so far, one count for each other slice of `answers`.
    pub digests_used: usize,
    pub points_used: usize,
    pub pairings_used: usize,
}

/// A point as the core holds it here: the 64 bytes `x || y`.
#[derive(Clone, Copy)]
pub struct Bytes64(pub Point);

/// Whether both coordinates of `x || y` are below p.
pub fn coordinates_in_range(point: &Point) -> bool {
    fp_in_range(&word_at(point, 0)) && fp_in_range(&word_at(point, 32))
}

/// Whether `p` is not in `bad`. The real host traps on a coordinate of p or more, so this
/// panics there: a claim can hold only if no verifier asks about such a point.
pub fn good(bad: &[Point], p: &Point) -> bool {
    assert!(coordinates_in_range(p), "coordinate not below p");
    let mut i = 0;
    while i < bad.len() {
        if same_point(&bad[i], p) {
            return false;
        }
        i += 1;
    }
    true
}

/// The 64 bytes `x || y`.
pub fn join(x: &Word, y: &Word) -> Point {
    let mut p = [0u8; 64];
    let mut i = 0;
    while i < 32 {
        p[i] = x[i];
        p[32 + i] = y[i];
        i += 1;
    }
    p
}

/// Entry `i` of `a`, or zeros past the end.
fn digest_at(a: &[[u8; 32]], i: usize) -> [u8; 32] {
    if i < a.len() {
        a[i]
    } else {
        [0u8; 32]
    }
}

/// The value of `x`, least significant word first.
pub fn words(x: &U256) -> Words {
    x.to_words()
}

impl<'a> HostLog<'a> {
    /// An empty log.
    pub fn new(bad: &'a [Point], public_inputs: &'a [u8], answers: Answers<'a>) -> Self {
        HostLog {
            bad,
            public_inputs,
            answers,
            calls: Vec::new(),
            hints: Vec::new(),
            digests_used: 0,
            points_used: 0,
            pairings_used: 0,
        }
    }

    /// Logs `Keccak(data)`; the next digest.
    pub fn keccak_vec(&mut self, data: Vec<u8>) -> [u8; 32] {
        self.calls.push(Call::Keccak(data));
        let d = digest_at(self.answers.digests, self.digests_used);
        self.digests_used += 1;
        d
    }

    /// Appends `x` to `hints`; the next inverse answer, as 32 big-endian bytes. The real host
    /// traps on zero, so this panics there: a claim can hold only if no verifier asks for it.
    pub fn inverse_words(&mut self, x: Words) -> [u8; 32] {
        assert!(!same_words(&x, &[0; 4]), "inverse of zero");
        let d = digest_at(self.answers.inverses, self.hints.len());
        self.hints.push(x);
        d
    }

    /// The next point answer.
    fn next_point(&mut self) -> Point {
        let i = self.points_used;
        self.points_used += 1;
        if i < self.answers.points.len() {
            self.answers.points[i]
        } else {
            [0u8; 64]
        }
    }

    /// Logs `G1Msm(points, scalars)`; the next point.
    pub fn msm_vec(&mut self, points: Vec<Point>, scalars: Vec<Words>) -> Point {
        self.calls.push(Call::G1Msm(points, scalars));
        self.next_point()
    }

    /// Logs `G1Add(a, b)`; the next point.
    pub fn add_points(&mut self, a: &Point, b: &Point) -> Point {
        self.calls.push(Call::G1Add(*a, *b));
        self.next_point()
    }

    /// Logs `G1Mul(point, scalar)`; the next point.
    pub fn mul_words(&mut self, point: &Point, scalar: Words) -> Point {
        self.calls.push(Call::G1Mul(*point, scalar));
        self.next_point()
    }

    /// Logs `PairingCheck(p0, p1)`; the next pairing answer.
    pub fn pairing_points(&mut self, p0: &Point, p1: &Point) -> bool {
        self.calls.push(Call::PairingCheck(*p0, *p1));
        let i = self.pairings_used;
        self.pairings_used += 1;
        i < self.answers.pairings.len() && self.answers.pairings[i]
    }

    /// For the references: [`Self::msm_vec`] of the terms, each scalar canonical.
    /// `points` and `scalars` must have the same length.
    pub fn msm_u256(&mut self, points: &[Point], scalars: &[U256]) -> Point {
        let mut ps = Vec::new();
        let mut ss = Vec::new();
        let mut i = 0;
        while i < points.len() {
            ps.push(points[i]);
            ss.push(words(&scalars[i]));
            i += 1;
        }
        self.msm_vec(ps, ss)
    }

    /// For the references: [`Self::mul_words`] of a canonical `scalar`.
    pub fn mul_u256(&mut self, point: &Point, scalar: &U256) -> Point {
        self.mul_words(point, words(scalar))
    }
}

impl CurveCheck for HostLog<'_> {
    fn is_on_curve(&self, point: &Point) -> bool {
        good(self.bad, point)
    }
}

impl Curve for HostLog<'_> {
    type Point = Bytes64;

    fn point(&self, x: &Word, y: &Word) -> Option<Bytes64> {
        let p = join(x, y);
        if good(self.bad, &p) {
            Some(Bytes64(p))
        } else {
            None
        }
    }

    fn is_infinity(&self, point: &Bytes64) -> bool {
        same_point(&point.0, &[0u8; 64])
    }
}

/// The core reads the public inputs from the same bytes that [`Keccak::hash_first`] hashes. A
/// read is not logged: it only copies.
impl PublicInputs for HostLog<'_> {
    fn byte_len(&self) -> usize {
        self.public_inputs.len()
    }

    fn read(&self, start: usize, out: &mut [u8]) {
        let stop = start + out.len();
        out.copy_from_slice(&self.public_inputs[start..stop]);
    }
}

impl Keccak for HostLog<'_> {
    /// [`Host::keccak`] of `vk_hash`, then `public_inputs`, then `tail`.
    fn hash_first(&mut self, vk_hash: &[u8; 32], tail: &[u8]) -> [u8; 32] {
        let mut data = Vec::new();
        data.extend_from_slice(vk_hash);
        data.extend_from_slice(self.public_inputs);
        data.extend_from_slice(tail);
        self.keccak_vec(data)
    }

    fn hash(&mut self, data: &[u8]) -> [u8; 32] {
        self.keccak(data)
    }
}

impl Host for HostLog<'_> {
    type Scalar = Words;

    fn scalar(&self, s: &Plain) -> Words {
        s.to_words()
    }

    fn point_bytes(&self, point: &Bytes64) -> [u8; 64] {
        point.0
    }

    fn point_from_bytes(&self, bytes: &[u8; 64]) -> Bytes64 {
        Bytes64(*bytes)
    }

    fn keccak(&mut self, data: &[u8]) -> [u8; 32] {
        let mut v = Vec::new();
        v.extend_from_slice(data);
        self.keccak_vec(v)
    }

    /// The answer is reduced modulo r, as the verifier reads the host's bytes.
    fn fr_inverse(&mut self, x: &Fr) -> Fr {
        Fr::from_array(&self.inverse_words(x.to_plain().to_words()))
    }

    /// Panics unless the lengths are equal and from 1 to [`MAX_MSM_SIZE`]: the real host needs
    /// that, so a claim can hold only if the core never asks for another MSM.
    fn g1_msm(&mut self, points: &[Bytes64], scalars: &[Plain]) -> Bytes64 {
        let n = points.len();
        assert!(
            n == scalars.len() && n != 0 && n <= MAX_MSM_SIZE,
            "msm length"
        );
        let mut ps = Vec::new();
        let mut ss = Vec::new();
        let mut i = 0;
        while i < n {
            ps.push(points[i].0);
            ss.push(scalars[i].to_words());
            i += 1;
        }
        Bytes64(self.msm_vec(ps, ss))
    }

    fn g1_add(&mut self, a: &Bytes64, b: &Bytes64) -> Bytes64 {
        Bytes64(self.add_points(&a.0, &b.0))
    }

    fn g1_mul(&mut self, point: &Bytes64, scalar: &Words) -> Bytes64 {
        Bytes64(self.mul_words(&point.0, *scalar))
    }

    fn pairing_check(&mut self, p0: &Bytes64, p1: &Bytes64) -> bool {
        self.pairing_points(&p0.0, &p1.0)
    }
}

/// `a` and `b` hold the same bytes.
pub fn same_point(a: &Point, b: &Point) -> bool {
    let mut i = 0;
    while i < 64 {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// `a` and `b` hold the same entries.
pub fn same_bytes(a: &[u8], b: &[u8]) -> bool {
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

/// `a` and `b` are the same scalar.
pub fn same_words(a: &Words, b: &Words) -> bool {
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]
}

/// `a` and `b` hold the same points.
pub fn same_point_list(a: &[Point], b: &[Point]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if !same_point(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `a` and `b` hold the same scalars.
pub fn same_words_list(a: &[Words], b: &[Words]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if !same_words(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// `a` and `b` are the same call with the same inputs.
pub fn same_call(a: &Call, b: &Call) -> bool {
    match (a, b) {
        (Call::Keccak(x), Call::Keccak(y)) => same_bytes(x, y),
        (Call::G1Msm(p, s), Call::G1Msm(q, t)) => same_point_list(p, q) && same_words_list(s, t),
        (Call::G1Add(a0, a1), Call::G1Add(b0, b1)) => same_point(a0, b0) && same_point(a1, b1),
        (Call::G1Mul(p, s), Call::G1Mul(q, t)) => same_point(p, q) && same_words(s, t),
        (Call::PairingCheck(a0, a1), Call::PairingCheck(b0, b1)) => {
            same_point(a0, b0) && same_point(a1, b1)
        }
        _ => false,
    }
}

/// `a` and `b` are the same calls in the same order.
pub fn same_calls(a: &[Call], b: &[Call]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if !same_call(&a[i], &b[i]) {
            return false;
        }
        i += 1;
    }
    true
}
