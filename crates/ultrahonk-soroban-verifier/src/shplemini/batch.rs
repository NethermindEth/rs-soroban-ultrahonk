//! Evaluate the weighted openings without materializing each proof's P0.
//! The experimental schedule gives a carried pair the power immediately
//! after its opening. Both sides advance together, once per equation.

use super::{batch_opening_claim, MAX_MSM_SIZE};
use crate::{
    field::Fr,
    pairing::{carried_pair, pairing_points_are_default, Schedule},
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
    schedule: Schedule,
    weight: Fr,
    infinity: G1Point,
    shared: [Fr; SHARED],
    p0_terms: MsmTerms,
    p1_terms: MsmTerms,
}

impl<'a> OpeningBatch<'a> {
    pub(crate) fn new(
        env: &'a Env,
        vk: &'a VerificationKey,
        challenge: &'a Fr,
        schedule: Schedule,
    ) -> Self {
        Self {
            env,
            vk,
            challenge,
            schedule,
            weight: Fr::one(env),
            infinity: G1Point::infinity(env),
            shared: Fr::zero_array(env),
            p0_terms: MsmTerms::new(env),
            p1_terms: MsmTerms::new(env),
        }
    }

    pub(crate) fn push(&mut self, proof: &Proof, tp: &Transcript) -> Result<(), VerifyError> {
        let has_pair = !pairing_points_are_default(&proof.pairing_point_object);
        if has_pair && self.schedule == Schedule::Folded {
            // The default verifier must send the entire batch through the fold.
            return Err(VerifyError::InvalidBatch);
        }
        let claim = batch_opening_claim(self.env, proof, self.vk, tp)?;
        let first = self.p1_terms.is_empty();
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
                self.p0_terms.push(self.env, &point.0, &weighted.0);
                continue;
            };
            self.shared[slot] = if first {
                weighted
            } else {
                &self.shared[slot] + weighted
            };
        }
        let negated = -&proof.kzg_quotient.0;
        self.p1_terms.push(self.env, &negated, &self.weight.0);

        if has_pair {
            let (p0, p1) = carried_pair(self.env, &proof.pairing_point_object)?;
            self.weight = &self.weight * self.challenge;
            self.p0_terms.push(self.env, &p0.0, &self.weight.0);
            self.p1_terms.push(self.env, &p1.0, &self.weight.0);
        }
        Ok(())
    }

    pub(crate) fn aggregate(mut self) -> Result<(G1Point, G1Point), VerifyError> {
        if self.p1_terms.is_empty() {
            return Err(VerifyError::InvalidBatch);
        }
        let generator = G1Point::generator(self.env);
        let bases = self.vk.commitments.iter().chain([&generator]);
        for (point, scalar) in bases.zip(self.shared) {
            if !scalar.is_zero() {
                self.p0_terms.push(self.env, &point.0, &scalar.0);
            }
        }
        let bn = self.env.crypto().bn254();
        let p0 = if self.p0_terms.is_empty() {
            self.infinity
        } else {
            let (points, scalars) = self.p0_terms.finish(self.env);
            G1Point(bn.g1_msm(points, scalars))
        };
        let (points, weights) = self.p1_terms.finish(self.env);
        let p1 = if points.len() == 2 {
            // Two equations have weights one and c, regardless of their source.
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
    use crate::{
        shplemini::verify_shplemini,
        test_support::{zero_inputs, HarnessExt},
        types::{Wire, CONST_PROOF_SIZE_LOG_N},
        Flavour,
    };
    use soroban_sdk::xdr::ContractCostType;
    use ultrahonk_test_utils::{test_env, Harness, RECURSIVE_CIRCUIT};

    // Give each commitment a distinct multiple of G so that assigning a
    // proof's scalar to a shared base changes the result.
    fn distinct_openings(
        env: &Env,
        flavour: Flavour,
        log_n: usize,
    ) -> (VerificationKey, std::vec::Vec<(Proof, Transcript)>) {
        let (mut proof, mut tp, mut vk) = zero_inputs(env, flavour, log_n);
        let g = G1Point::generator(env);
        let mut point = g.clone();
        let mut next_point = || {
            point.0 = env.crypto().bn254().g1_add(&point.0, &g.0);
            point.clone()
        };
        let mut k = 1;
        let mut next_scalar = || {
            k += 1;
            Fr::from_u64(env, k)
        };
        vk.commitments.fill_with(&mut next_point);
        vk.commitments[Wire::QLookup.index()] = G1Point::infinity(env);

        let mut inputs = std::vec::Vec::new();
        for _ in 0..4 {
            proof.w1 = next_point();
            proof.w2 = next_point();
            proof.w3 = next_point();
            proof.w4 = next_point();
            proof.z_perm = next_point();
            proof.lookup_inverses = next_point();
            proof.lookup_read_counts = next_point();
            proof.lookup_read_tags = next_point();
            proof.gemini_fold_comms[..log_n - 1].fill_with(&mut next_point);
            proof.shplonk_q = next_point();
            proof.kzg_quotient = next_point();
            proof.sumcheck_evaluations.fill_with(&mut next_scalar);
            proof.gemini_a_evaluations[..log_n].fill_with(&mut next_scalar);
            if let Some(zk) = &mut proof.zk {
                zk.gemini_masking_poly = next_point();
                zk.gemini_masking_eval = next_scalar();
                zk.libra_commitments.fill_with(&mut next_point);
                // With libra_evaluation also zero, the consistency check holds.
                zk.libra_poly_evals = Fr::zero_array(env);
            }
            tp.sumcheck_u_challenges[..log_n].fill_with(&mut next_scalar);
            tp.rho = next_scalar();
            tp.gemini_r = next_scalar();
            tp.shplonk_nu = next_scalar();
            tp.shplonk_z = next_scalar();
            inputs.push((proof.clone(), tp.clone()));
        }
        (vk, inputs)
    }

    #[test]
    fn shared_openings_match_individual_sums_at_every_log_n() {
        for flavour in Flavour::all() {
            for log_n in 1..=CONST_PROOF_SIZE_LOG_N {
                let env = test_env();
                let (vk, inputs) = distinct_openings(&env, flavour, log_n);
                let challenge = Fr::from_u64(&env, 7);
                let bn = env.crypto().bn254();
                let mut sums = [G1Point::infinity(&env), G1Point::infinity(&env)];
                for (i, (proof, tp)) in inputs.iter().enumerate() {
                    let (p0, p1) = verify_shplemini(&env, proof, &vk, tp).unwrap();
                    let weight = challenge.pow(i as u64);
                    for (sum, point) in sums.iter_mut().zip([p0, p1]) {
                        sum.0 = bn.g1_add(&sum.0, &bn.g1_mul(&point.0, &weight.0));
                    }
                    let n = i + 1;
                    if n < 2 {
                        continue;
                    }
                    let mut batch = OpeningBatch::new(&env, &vk, &challenge, Schedule::Folded);
                    for (proof, tp) in &inputs[..n] {
                        batch.push(proof, tp).unwrap();
                    }
                    let (p0, p1) = batch.aggregate().unwrap();
                    assert_eq!([p0, p1], sums, "{flavour:?} log_n={log_n} n={n}");
                }
            }
        }
    }

    #[test]
    fn shared_openings_check_carried_pairs_and_reject_empty_batches() {
        for flavour in Flavour::all() {
            let h = Harness::of(RECURSIVE_CIRCUIT, flavour.into());
            let vk = h.vk();
            let challenge = Fr::one(&h.env);
            for &schedule in Schedule::ALL {
                let mut batch = OpeningBatch::new(&h.env, &vk, &challenge, schedule);
                let result = batch.push(&h.proof(), &h.transcript());
                if schedule == Schedule::Folded {
                    assert_eq!(result, Err(VerifyError::InvalidBatch));
                } else {
                    assert_eq!(result, Ok(()));
                }
                let empty = OpeningBatch::new(&h.env, &vk, &challenge, schedule);
                assert_eq!(empty.aggregate(), Err(VerifyError::InvalidBatch));
            }
        }
    }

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
            let buffered = n % MAX_MSM_SIZE;
            assert_eq!(terms.used, buffered);
            assert_eq!(terms.points.len() as usize, n - buffered);
            assert_eq!(terms.scalars.len() as usize, n - buffered);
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
    fn zero_scalars_and_infinity_points_leave_the_opening_empty() {
        let env = test_env();
        let (mut proof, mut tp, vk) = zero_inputs(&env, Flavour::NonZk, 1);
        tp.gemini_r = Fr::from_u64(&env, 3);
        tp.shplonk_z = Fr::from_u64(&env, 5);
        // W1 is finite with a zero scalar because rho is zero.
        // Shplonk Q is at infinity with scalar one.
        proof.w1 = G1Point::generator(&env);
        let challenge = Fr::one(&env);
        let mut batch = OpeningBatch::new(&env, &vk, &challenge, Schedule::Folded);
        batch.push(&proof, &tp).unwrap();
        batch.push(&proof, &tp).unwrap();
        assert!(batch.p0_terms.is_empty());
        let infinity = G1Point::infinity(&env);
        assert_eq!(batch.aggregate(), Ok((infinity.clone(), infinity)));
    }

    #[test]
    fn opposite_weights_cancel_the_shared_coefficients() {
        for flavour in Flavour::all() {
            let h = Harness::default(flavour.into());
            let vk = h.vk();
            let proof = h.proof();
            let transcript = h.transcript();
            let challenge = Fr::minus_one(&h.env);
            let mut batch = OpeningBatch::new(&h.env, &vk, &challenge, Schedule::Folded);
            let infinity = G1Point::infinity(&h.env);
            batch.push(&proof, &transcript).unwrap();
            for (i, point) in vk.commitments.iter().enumerate() {
                assert_eq!(
                    batch.shared[i].is_zero(),
                    *point == infinity,
                    "{flavour:?} key {i}"
                );
            }
            assert!(!batch.shared[NUMBER_OF_PRECOMPUTED_ENTITIES].is_zero());

            batch.push(&proof, &transcript).unwrap();
            assert!(batch.shared.iter().all(Fr::is_zero));
            // Cancelled slots must not reach the host MSM.
            let unshared_terms = batch.p0_terms.points.len() as u64 + batch.p0_terms.used as u64;
            let budget = h.env.cost_estimate().budget();
            let inputs = || budget.tracker(ContractCostType::Bn254G1Msm).inputs.unwrap();
            let before = inputs();
            assert_eq!(batch.aggregate(), Ok((infinity.clone(), infinity)));
            assert_eq!(inputs() - before, unshared_terms, "{flavour:?}");
        }
    }
}
