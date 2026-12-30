//! Checks every kernel of [`mont`](super::mont) against `ruint`, on edge values and on
//! random ones, over the whole operand range its doc allows.

use super::mont::*;
use ruint::aliases::{U256, U512};
use ruint::uint;

/// The BN254 scalar-field modulus `r`.
const MOD: U256 = uint!(0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001_U256);

const LIMB: u32 = (1 << 29) - 1;
const RANDOM_CASES: usize = 4000;

/// SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn word(&mut self) -> U256 {
        U256::from_limbs([self.next(), self.next(), self.next(), self.next()])
    }
}

/// The integer the limbs stand for, for limbs of any size.
fn int(l: &Limbs) -> U512 {
    l.iter()
        .rev()
        .fold(U512::ZERO, |acc, &x| (acc << 29) + U512::from(x))
}

fn residue(l: &Limbs) -> U256 {
    (int(l) % U512::from(MOD)).to::<U256>()
}

fn limbs(x: U256) -> Limbs {
    from_words(x.as_limbs())
}

fn two_r() -> U256 {
    MOD + MOD
}

/// `x * 2^-261 mod r`.
fn redc(x: U256) -> U256 {
    let r_inv = U256::from(2).pow_mod(U256::from(261), MOD).inv_mod(MOD);
    x.mul_mod(r_inv.unwrap(), MOD)
}

fn assert_reduced(l: &Limbs, want: U256, what: &str) {
    assert!(l.iter().all(|&x| x <= LIMB), "{what}: limbs {l:x?}");
    assert!(int(l) < U512::from(two_r()), "{what}: value {l:x?}");
    assert_eq!(residue(l), want, "{what}");
}

/// Reduced values: the edges, the largest limbs, then random ones.
fn reduced_values() -> Vec<Limbs> {
    let one = U256::from(1);
    let mut top_limbs = [LIMB; 9];
    top_limbs[8] = TWO_R[8] - 1;
    let mut v: Vec<Limbs> = [
        U256::ZERO,
        one,
        U256::from(2),
        MOD - one,
        MOD,
        MOD + one,
        two_r() - one,
        (one << 232) - one,
        one << 232,
    ]
    .map(limbs)
    .to_vec();
    v.push(top_limbs);
    let mut rng = Rng(0x5eed);
    v.extend((0..RANDOM_CASES).map(|_| limbs(rng.word() % two_r())));
    v
}

/// Every pair of edge values, then neighbouring random values.
fn pairs() -> Vec<(Limbs, Limbs)> {
    let v = reduced_values();
    let edges = &v[..10];
    let mut p: Vec<_> = edges
        .iter()
        .flat_map(|a| edges.iter().map(move |b| (*a, *b)))
        .collect();
    p.extend(v[9..].windows(2).map(|w| (w[0], w[1])));
    p
}

#[test]
fn constants_match_their_definitions() {
    let two = U256::from(2);
    assert_eq!(int(&MODULUS), U512::from(MOD));
    assert_eq!(int(&TWO_R), U512::from(two_r()));
    assert_eq!(int(&R), U512::from(two.pow_mod(U256::from(261), MOD)));
    assert_eq!(int(&R2), U512::from(two.pow_mod(U256::from(522), MOD)));
    let four_r = sub_lazy(&ZERO, &ZERO);
    assert_eq!(int(&four_r), U512::from(MOD) * U512::from(4));
    assert!(four_r[..8].iter().all(|&x| (LIMB..=2 * LIMB).contains(&x)));
    assert!(four_r[8] >= TWO_R[8]);
}

#[test]
fn words_round_trip() {
    let mut rng = Rng(0xb17e);
    let mut words = vec![U256::ZERO, U256::from(1), MOD, U256::MAX];
    words.extend((0..256).map(|i| U256::from(1) << i));
    words.extend((0..RANDOM_CASES).map(|_| rng.word()));
    for x in words {
        let l = limbs(x);
        assert!(l.iter().all(|&x| x <= LIMB));
        assert_eq!(int(&l), U512::from(x));
        assert_eq!(to_words(&l), *x.as_limbs());
        assert_eq!(is_canonical(&l), x < MOD);
        assert_eq!(int(&reduce(&l)), U512::from(x % MOD));
        let m = to_mont(&l);
        let shift = U256::from(2).pow_mod(U256::from(261), MOD);
        assert_reduced(&m, (x % MOD).mul_mod(shift, MOD), "to_mont");
        assert_eq!(int(&from_mont(&m)), U512::from(x % MOD));
    }
    for k in 1..=5u32 {
        let multiple = MOD * U256::from(k);
        for x in [multiple - U256::from(1), multiple, multiple + U256::from(1)] {
            assert_eq!(int(&reduce(&limbs(x))), U512::from(x % MOD));
        }
    }
}

#[test]
fn one_operand_kernels_match() {
    for a in reduced_values() {
        let x = residue(&a);
        assert_eq!(int(&canonical(&a)), U512::from(x));
        assert_eq!(is_zero(&a), x.is_zero());
        assert_eq!(int(&from_mont(&a)), U512::from(redc(x)));
        assert_reduced(&mont_sqr(&a), redc(x.mul_mod(x, MOD)), "sqr");
        let twice = add_lazy(&a, &a);
        let y = x.add_mod(x, MOD);
        assert_reduced(&mont_sqr(&twice), redc(y.mul_mod(y, MOD)), "sqr of a sum");
        for k in [0, 1, 7, SCALE_MAX] {
            let kx = x.mul_mod(U256::from(k), MOD);
            for (neg, want) in [(false, kx), (true, (MOD - kx) % MOD)] {
                let s = scale(&a, k, neg);
                assert!(s.iter().all(|&x| x <= LIMB));
                assert!(int(&s) <= U512::from(MOD) * U512::from(70));
                assert_eq!(residue(&s), want);
            }
        }
    }
}

#[test]
fn two_operand_kernels_match() {
    for (a, b) in pairs() {
        let (x, y) = (residue(&a), residue(&b));
        let (sum, diff) = (x.add_mod(y, MOD), x.add_mod(MOD - y, MOD));
        assert_eq!(eq(&a, &b), x == y);
        assert_reduced(&add(&a, &b), sum, "add");
        assert_reduced(&sub(&a, &b), diff, "sub");
        assert_reduced(&mont_mul(&a, &b), redc(x.mul_mod(y, MOD)), "mul");

        let (s, d) = (add_lazy(&a, &b), sub_lazy(&a, &b));
        assert_eq!(residue(&s), sum);
        assert_eq!(residue(&d), diff);
        assert!(int(&d) < U512::from(MOD) * U512::from(6));
        assert_reduced(&mont_mul(&s, &s), redc(sum.mul_mod(sum, MOD)), "sum * sum");
        let want = redc(sum.mul_mod(diff, MOD));
        assert_reduced(&mont_mul(&s, &d), want, "sum * difference");
        assert_reduced(&mont_mul(&d, &s), want, "difference * sum");

        let scaled = scale(&b, SCALE_MAX, true);
        let operands = [(a, x), (scaled, residue(&scaled))];
        let factors = [(b, y), (s, sum), (d, diff)];
        // The scaled operand is at most 70r, so its factor must be reduced: then
        // a * b + c * d <= 2r * 6r + 70r * 2r = 152 r^2.
        for (i, (c, z)) in operands.iter().enumerate() {
            for (f, fy) in &factors {
                for (g, gy) in &factors[..if i == 0 { 3 } else { 1 }] {
                    let want = redc(x.mul_mod(*fy, MOD).add_mod(z.mul_mod(*gy, MOD), MOD));
                    assert_reduced(&mont_mul_add(&a, f, c, g), want, "mul_add");
                }
            }
        }
    }
}

/// A product of the largest limbs each operand class allows, column by column in 128
/// bits: no `u64` column of the kernels can wrap.
#[test]
fn columns_have_room() {
    let sq = |a: u128, b: u128| 9 * a * b;
    let l = LIMB as u128;
    let (sum, diff) = (2 * l, 3 * l + 1);
    let reduction = sq(l, l) + (1 << 36);
    assert!(sq(sum, diff) + reduction < 1 << 64);
    assert!(2 * sq(diff, l) + reduction < 1 << 64);
    assert!(TERMS_PER_CARRY as u128 * sq(l, l) + l + reduction < 1 << 64);
    // The value bounds of the final quotients, all below 2r.
    let q = U512::from(1) << 261;
    for factor in [24, 168, 4 * MAX_TERMS as u64] {
        assert!(U512::from(MOD) * U512::from(factor) < q);
    }
}

#[test]
fn sums_of_products_match() {
    let v = reduced_values();
    let top = limbs(two_r() - U256::from(1));
    let sum = |terms: &[(Limbs, Limbs)]| {
        let (a, b): (Vec<_>, Vec<_>) = terms.iter().copied().unzip();
        sum_of_products(&a, &b)
    };
    for n in [0, 1, TERMS_PER_CARRY, TERMS_PER_CARRY + 1, 41, MAX_TERMS] {
        let mut cases = vec![vec![(top, top); n], vec![(v[9], v[9]); n]];
        for start in 0..200 {
            cases.push((0..n).map(|i| (v[start + i], v[start + 2 * i])).collect());
        }
        for terms in cases {
            let want = terms.iter().fold(U256::ZERO, |acc, (a, b)| {
                acc.add_mod(residue(a).mul_mod(residue(b), MOD), MOD)
            });
            assert_reduced(&sum(&terms), redc(want), "sum of products");
        }
    }
}

#[test]
fn powers_match() {
    let shift = U256::from(2).pow_mod(U256::from(261), MOD);
    for a in reduced_values().iter().take(60) {
        let x = redc(residue(a));
        for e in [0, 1, 2, 3, 5, 6, 256, u64::MAX] {
            let want = x.pow_mod(U256::from(e), MOD).mul_mod(shift, MOD);
            assert_reduced(&mont_pow(a, e), want, "pow");
        }
    }
}
