//! Checks that the committed bb reference values load and have the shape the
//! stage tests rely on.

mod reference;

use reference::{Flavour, Reference};

const NUMBER_OF_SUBRELATIONS: usize = 31;
const NUMBER_OF_ALPHAS: usize = NUMBER_OF_SUBRELATIONS - 1;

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
    r
}

#[test]
fn non_zk_reference_values_load() {
    let r = check_shape(Flavour::NonZk);
    assert!(!r.has("challenges.libraChallenge"));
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
