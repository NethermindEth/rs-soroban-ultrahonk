//! Evaluate the weighted sum of ordinary openings without materializing
//! each proof's P0. A carried pair needs P0 for its recursion separator,
//! so the verifier sends the entire batch through PairingBatch in that case.

use super::{batch_opening_claim, MAX_MSM_SIZE};
use crate::{
    field::Fr,
    pairing::pairing_points_are_default,
    types::{G1Point, Proof, Transcript, VerificationKey, NUMBER_OF_PRECOMPUTED_ENTITIES},
    VerifyError,
};
use soroban_sdk::{
    crypto::bn254::{Bn254Fr, Bn254G1Affine},
    Env, EnvBase, IntoVal, Val, Vec,
};

const SHARED: usize = NUMBER_OF_PRECOMPUTED_ENTITIES + 1;

/// All claims use the same key and generator. For each of those bases,
/// sum the weighted coefficients first. Keep every other term separate.
pub(crate) struct OpeningBatch<'a> {
    env: &'a Env,
    vk: &'a VerificationKey,
    challenge: &'a Fr,
    weight: Fr,
    infinity: G1Point,
    shared: [Fr; SHARED],
    opening: MsmTerms,
    quotients: MsmTerms,
}

impl<'a> OpeningBatch<'a> {
    pub(crate) fn new(env: &'a Env, vk: &'a VerificationKey, challenge: &'a Fr) -> Self {
        Self {
            env,
            vk,
            challenge,
            weight: Fr::one(env),
            infinity: G1Point::infinity(env),
            shared: Fr::zero_array(env),
            opening: MsmTerms::new(env),
            quotients: MsmTerms::new(env),
        }
    }

    pub(crate) fn push(&mut self, proof: &Proof, tp: &Transcript) -> Result<(), VerifyError> {
        // Never discard a pairing obligation, even if the first pass changes.
        if !pairing_points_are_default(&proof.pairing_point_object) {
            return Err(VerifyError::InvalidBatch);
        }
        let claim = batch_opening_claim(self.env, proof, self.vk, tp)?;
        let first = self.quotients.is_empty();
        if !first {
            self.weight = &self.weight * self.challenge;
        }
        let key = claim.vk_start..claim.vk_start + NUMBER_OF_PRECOMPUTED_ENTITIES;
        for i in 0..claim.len {
            let point = &claim.commitments[i];
            let scalar = &claim.scalars[i];
            if *point == self.infinity || scalar.is_zero() {
                continue;
            }
            let weighted = if first {
                scalar.clone()
            } else {
                scalar * &self.weight
            };
            let slot = if key.contains(&i) {
                i - key.start
            } else if i == claim.len - 2 {
                NUMBER_OF_PRECOMPUTED_ENTITIES
            } else {
                self.opening.push(self.env, &point.0, &weighted.0);
                continue;
            };
            self.shared[slot] = if first {
                weighted
            } else {
                &self.shared[slot] + weighted
            };
        }
        let negated = -&proof.kzg_quotient.0;
        self.quotients.push(self.env, &negated, &self.weight.0);
        Ok(())
    }

    pub(crate) fn aggregate(mut self) -> Result<(G1Point, G1Point), VerifyError> {
        if self.quotients.is_empty() {
            return Err(VerifyError::InvalidBatch);
        }
        let generator = G1Point::generator(self.env);
        let bases = self.vk.commitments.iter().chain([&generator]);
        for (point, scalar) in bases.zip(self.shared) {
            if !scalar.is_zero() {
                self.opening.push(self.env, &point.0, &scalar.0);
            }
        }
        let bn = self.env.crypto().bn254();
        let p0 = if self.opening.is_empty() {
            self.infinity
        } else {
            let (points, scalars) = self.opening.finish(self.env);
            G1Point(bn.g1_msm(points, scalars))
        };
        let (points, weights) = self.quotients.finish(self.env);
        let p1 = if points.len() == 2 {
            // The first weight is one. Both quotients are already negated.
            let second = bn.g1_mul(&points.get_unchecked(1), &self.challenge.0);
            bn.g1_add(&points.get_unchecked(0), &second)
        } else {
            bn.g1_msm(points, weights)
        };
        Ok((p0, G1Point(p1)))
    }
}

/// Host vector pushes copy the previous contents. Buffer up to one maximum
/// claim in guest memory, then append the point and scalar slices together.
struct MsmTerms {
    points: Vec<Bn254G1Affine>,
    scalars: Vec<Bn254Fr>,
    point_chunk: [Val; MAX_MSM_SIZE],
    scalar_chunk: [Val; MAX_MSM_SIZE],
    used: usize,
}

impl MsmTerms {
    fn new(env: &Env) -> Self {
        Self {
            points: Vec::new(env),
            scalars: Vec::new(env),
            point_chunk: [Val::VOID.to_val(); MAX_MSM_SIZE],
            scalar_chunk: [Val::VOID.to_val(); MAX_MSM_SIZE],
            used: 0,
        }
    }

    fn is_empty(&self) -> bool {
        self.used == 0 && self.points.is_empty()
    }

    fn push(&mut self, env: &Env, point: &Bn254G1Affine, scalar: &Bn254Fr) {
        self.point_chunk[self.used] = point.into_val(env);
        self.scalar_chunk[self.used] = scalar.into_val(env);
        self.used += 1;
        if self.used == MAX_MSM_SIZE {
            self.flush(env);
        }
    }

    fn flush(&mut self, env: &Env) {
        // Like Vec::from_array, but send only the initialized prefix.
        let Ok(points) = env.vec_new_from_slice(&self.point_chunk[..self.used]);
        let Ok(scalars) = env.vec_new_from_slice(&self.scalar_chunk[..self.used]);
        self.points.append(&points.into_val(env));
        self.scalars.append(&scalars.into_val(env));
        self.used = 0;
    }

    fn finish(mut self, env: &Env) -> (Vec<Bn254G1Affine>, Vec<Bn254Fr>) {
        if self.used != 0 {
            self.flush(env);
        }
        (self.points, self.scalars)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{test_support::HarnessExt, Flavour};
    use ultrahonk_test_utils::{test_env, Harness};

    #[test]
    fn chunks_preserve_point_and_scalar_order_across_boundaries() {
        let env = test_env();
        let g = G1Point::generator(&env);
        for n in [MAX_MSM_SIZE - 1, MAX_MSM_SIZE, 2 * MAX_MSM_SIZE + 1] {
            let mut terms = MsmTerms::new(&env);
            for i in 1..=n {
                let scalar = Fr::from_u64(&env, i as u64);
                let point = env.crypto().bn254().g1_mul(&g.0, &scalar.0);
                terms.push(&env, &point, &scalar.0);
            }
            assert!(!terms.is_empty());
            let (points, scalars) = terms.finish(&env);
            assert_eq!(points.len(), n as u32);
            assert_eq!(scalars.len(), n as u32);
            for (i, (point, scalar)) in points.iter().zip(scalars.iter()).enumerate() {
                assert_eq!(scalar, Fr::from_u64(&env, i as u64 + 1).0);
                assert_eq!(point, env.crypto().bn254().g1_mul(&g.0, &scalar));
            }
        }
    }

    #[test]
    fn opposite_weights_cancel_the_shared_coefficients() {
        for flavour in Flavour::all() {
            let h = Harness::default(flavour.into());
            let vk = h.vk();
            let proof = h.proof();
            let transcript = h.transcript();
            let challenge = Fr::minus_one(&h.env);
            let mut batch = OpeningBatch::new(&h.env, &vk, &challenge);
            for _ in 0..2 {
                batch.push(&proof, &transcript).unwrap();
            }
            assert!(batch.shared.iter().all(Fr::is_zero));
            let infinity = G1Point::infinity(&h.env);
            assert_eq!(batch.aggregate(), Ok((infinity.clone(), infinity)));
        }
    }
}
