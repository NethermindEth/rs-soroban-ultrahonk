//! Checks that the committed bb reference values load, which includes the
//! shape check in `Reference`, and that loading refuses a file that does not
//! belong to the proof or has lost a value.

mod reference;

use reference::{Flavour, Reference};

const ZK_JSON: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/reference/simple_circuit/evm/reference.json"
);

#[test]
fn non_zk_reference_values_load() {
    let r = Reference::load("simple_circuit", Flavour::NonZk);
    // simple_circuit verifies no other proof, so there is nothing to fold.
    assert!(r.flag("shplemini.pairingPointsDefault"));
    assert!(!r.has("shplemini.fold"));
}

#[test]
fn zk_reference_values_load() {
    let r = Reference::load("simple_circuit", Flavour::Zk);
    assert!(r.flag("shplemini.pairingPointsDefault"));
    assert!(!r.has("shplemini.fold"));
}

#[test]
#[should_panic(expected = "reference values were not produced from this proof")]
fn reference_values_reject_another_proof() {
    let r = Reference::load("simple_circuit", Flavour::Zk);
    let mut proof = r.proof.clone();
    proof[0] ^= 1;
    let json = std::fs::read(ZK_JSON).unwrap();
    Reference::from_parts(proof, r.vk, r.public_inputs, &json);
}

#[test]
#[should_panic(expected = "no reference value at challenges.eta")]
fn reference_values_reject_a_missing_value() {
    let r = Reference::load("simple_circuit", Flavour::Zk);
    let mut json: serde_json::Value =
        serde_json::from_slice(&std::fs::read(ZK_JSON).unwrap()).unwrap();
    json["challenges"]
        .as_object_mut()
        .unwrap()
        .remove("eta")
        .unwrap();
    Reference::from_parts(
        r.proof,
        r.vk,
        r.public_inputs,
        &serde_json::to_vec(&json).unwrap(),
    );
}

#[test]
#[should_panic(expected = "length of shplemini.foldPosEvaluations")]
fn reference_values_reject_a_short_array() {
    let r = Reference::load("simple_circuit", Flavour::Zk);
    let mut json: serde_json::Value =
        serde_json::from_slice(&std::fs::read(ZK_JSON).unwrap()).unwrap();
    json["shplemini"]["foldPosEvaluations"]
        .as_array_mut()
        .unwrap()
        .pop()
        .unwrap();
    Reference::from_parts(
        r.proof,
        r.vk,
        r.public_inputs,
        &serde_json::to_vec(&json).unwrap(),
    );
}
