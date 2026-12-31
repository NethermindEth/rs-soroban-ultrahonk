//! Check the private batch challenge and both sums before the pairing check.

use super::{BatchItem, Flavour, Fr, G1Point, HostVec, Schedule, UltraHonkVerifier};
use ruint::aliases::U256;
use sha3::{Digest, Keccak256};
use soroban_sdk::Bytes;
use std::path::Path;
use ultrahonk_test_utils::{
    corpus::{proof_groups, read},
    test_env, BbValues, BN254_FR_MODULUS,
};

fn reduce(hash: Keccak256) -> [u8; 32] {
    (U256::from_be_slice(&hash.finalize()) % BN254_FR_MODULUS).to_be_bytes()
}

fn check_batch(
    circuit: &str,
    flavour: Flavour,
    vk: &[u8],
    paths: &[&Path],
    schedule: Schedule,
) -> bool {
    let env = test_env();
    let bytes = |data: &[u8]| Bytes::from_slice(&env, data);
    let verifier = UltraHonkVerifier::new(&env, flavour, &bytes(vk)).unwrap();
    let mut items = HostVec::new(&env);
    let mut equations = Vec::new();
    let mut leaves = Vec::new();

    // Encode DEVIATIONS.md directly from the files, independently of BatchItem::digest.
    for path in paths {
        let proof = read(path);
        let inputs = read(&path.with_file_name("public_inputs"));
        let mut leaf = Keccak256::new();
        leaf.update(b"UH-ITEM-1");
        leaf.update((inputs.len() as u32).to_be_bytes());
        leaf.update(&inputs);
        leaf.update(&proof);
        leaves.push(leaf.finalize());

        let reference = BbValues::parse(
            circuit,
            flavour.into(),
            &proof,
            vk,
            &inputs,
            &read(&path.with_extension("reference.json")),
        );
        let pair = |p0, p1| [reference.point(p0), reference.point(p1)];
        let direct =
            schedule != Schedule::Folded && !reference.flag("shplemini.pairingPointsDefault");
        equations.push(if direct {
            vec![
                pair("shplemini.fold.P0BeforeFold", "shplemini.fold.P1BeforeFold"),
                pair("shplemini.fold.P0Other", "shplemini.fold.P1Other"),
            ]
        } else {
            vec![pair("shplemini.P0", "shplemini.P1")]
        });
        items.push_back(BatchItem {
            proof: bytes(&proof),
            public_inputs: bytes(&inputs),
        });
    }
    let mut root = Keccak256::new();
    root.update(if equations.iter().any(|pairs| pairs.len() == 2) {
        b"UH-OPEN-BATCH-2"
    } else {
        b"UH-OPEN-BATCH-1"
    });
    root.update(reduce(Keccak256::new_with_prefix(vk)));
    root.update([match flavour {
        Flavour::NonZk => 0,
        Flavour::Zk => 1,
    }]);
    root.update((paths.len() as u32).to_be_bytes());
    for leaf in leaves {
        root.update(leaf);
    }
    let challenge = Fr::from_array(&env, &reduce(root));
    assert_eq!(
        verifier.prepare_batch(&items, schedule).unwrap().challenge,
        challenge,
        "{schedule:?} {paths:?}"
    );

    let mut sums = [G1Point::infinity(&env), G1Point::infinity(&env)];
    for (i, pair) in equations.iter().flatten().enumerate() {
        let weight = challenge.pow(i as u64);
        for (sum, encoded) in sums.iter_mut().zip(pair) {
            let point = G1Point::try_from_bytes(&env, encoded).unwrap();
            let term = env.crypto().bn254().g1_mul(&point.0, &weight.0);
            sum.0 = sum.0.clone() + term;
        }
    }
    let (p0, p1) = verifier.batch_points(&items, schedule).unwrap();
    assert_eq!([p0, p1], sums, "{schedule:?} {paths:?}");
    equations.iter().any(|pairs| pairs != &equations[0])
}

#[test]
#[ignore = "needs PROOF_CORPUS generated with --references and distinct proofs under one key"]
fn batch_points_match_generated_references() {
    let mut proofs = 0;
    let mut batches = 0;
    let mut distinct = 0;
    for group in proof_groups() {
        let circuit = group.circuit.file_name().unwrap().to_str().unwrap();
        let vk = read(&group.circuit.join("vk"));
        proofs += group.proofs.len();
        for chunk in group.proofs.chunks(4) {
            let mut order: Vec<_> = chunk.iter().map(|path| path.as_path()).collect();
            // A circuit such as non-ZK small_circuit may have only one proof.
            if order.len() == 1 {
                order.resize(4, order[0]);
            }
            for _ in 0..2 {
                for &schedule in Schedule::ALL {
                    if check_batch(circuit, group.flavour.into(), &vk, &order, schedule) {
                        distinct += 1;
                    }
                    batches += 1;
                }
                order.reverse();
            }
        }
    }
    assert!(
        distinct > 0,
        "need distinct proof equations under one key and flavour"
    );
    println!("{proofs} proofs, {batches} ordered batches, {distinct} with distinct pairs");
}
