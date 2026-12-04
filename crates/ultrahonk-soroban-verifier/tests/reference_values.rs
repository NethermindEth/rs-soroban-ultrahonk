//! Checks that the committed bb reference values load and have the shape the
//! stage tests rely on.

mod reference;

use reference::{Flavour, Reference};

const NUMBER_OF_SUBRELATIONS: usize = 31;
const NUMBER_OF_ALPHAS: usize = NUMBER_OF_SUBRELATIONS - 1;
const NUMBER_UNSHIFTED: usize = 36;

fn check_shape(flavour: Flavour) -> Reference {
    let r = Reference::load("simple_circuit", flavour);
    let log_n = r.log_n();

    assert_eq!(r.words("challenges.alphas").len(), NUMBER_OF_ALPHAS);
    assert_eq!(r.words("challenges.gateChallenges").len(), log_n);
    assert_eq!(r.words("challenges.sumCheckUChallenges").len(), log_n);
    assert_eq!(
        r.words("sumcheck.subrelations").len(),
        NUMBER_OF_SUBRELATIONS
    );
    // One target per round, and the one the relation sum is compared with.
    assert_eq!(r.words("sumcheck.roundTargets").len(), log_n + 1);

    for name in [
        "eta",
        "romLogupGamma",
        "beta",
        "gamma",
        "rho",
        "geminiR",
        "shplonkNu",
        "shplonkZ",
    ] {
        r.word(&format!("challenges.{name}"));
    }
    r.word("publicInputsDelta");
    r.word("sumcheck.powPartialEvaluation");

    assert_eq!(
        r.words("shplemini.powersOfEvaluationChallenge").len(),
        log_n
    );
    assert_eq!(r.words("shplemini.foldPosEvaluations").len(), log_n);
    // Every scalar of the MSM has the commitment it multiplies.
    assert_eq!(
        r.words("shplemini.scalars").len(),
        r.points("shplemini.commitments").len()
    );
    for name in [
        "unshiftedScalar",
        "shiftedScalar",
        "batchedEvaluation",
        "constantTermAccumulator",
    ] {
        r.word(&format!("shplemini.{name}"));
    }
    r.point("shplemini.P0");
    r.point("shplemini.P1");
    // simple_circuit verifies no other proof, so there is nothing to fold.
    assert!(r.flag("shplemini.pairingPointsDefault"));
    assert!(!r.has("shplemini.fold"));
    r
}

#[test]
fn non_zk_reference_values_load() {
    let r = check_shape(Flavour::NonZk);
    assert!(!r.has("challenges.libraChallenge"));
    // shplonkQ, the unshifted commitments, logN - 1 fold commitments, the
    // generator and the KZG quotient.
    assert_eq!(
        r.words("shplemini.scalars").len(),
        NUMBER_UNSHIFTED + r.log_n() + 2
    );
    assert_eq!(
        r.words("sumcheck.roundTargets").last(),
        Some(&r.word("sumcheck.grandHonkRelationSum"))
    );
}

#[test]
fn zk_reference_values_load() {
    let r = check_shape(Flavour::Zk);
    r.word("challenges.libraChallenge");
    r.word("sumcheck.rowDisablingProduct");
    // The ZK flavour adds the Gemini masking commitment and three Libra
    // commitments to the MSM.
    assert_eq!(
        r.words("shplemini.scalars").len(),
        NUMBER_UNSHIFTED + 1 + r.log_n() + 3 + 2
    );
    assert_eq!(r.words("shplemini.denominators").len(), 5);
    assert_eq!(r.words("shplemini.batchingScalars").len(), 5);
    for name in [
        "vanishingPolyEval",
        "challengePolyEval",
        "lagrangeFirst",
        "lagrangeLast",
    ] {
        r.word(&format!("shplemini.consistency.{name}"));
    }
    assert_eq!(
        r.words("sumcheck.roundTargets").last(),
        Some(&r.word("sumcheck.maskedRelationSum"))
    );
}

#[test]
#[should_panic(expected = "reference values were not produced from this proof")]
fn reference_values_reject_another_proof() {
    let r = Reference::load("simple_circuit", Flavour::Zk);
    let mut proof = r.proof.clone();
    proof[0] ^= 1;
    let json = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/reference/simple_circuit/evm/reference.json"
    ))
    .unwrap();
    Reference::from_parts(proof, r.vk, r.public_inputs, &json);
}
