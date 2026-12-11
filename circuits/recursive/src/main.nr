// Verifies a non-ZK UltraHonk proof of `simple_circuit` with the Poseidon2 transcript, so this
// proof's pairing-point object is the inner proof's deferred KZG accumulator, not the default.
global HONK_VK_SIZE: u32 = 115;
global HONK_PROOF_SIZE: u32 = 410;
// bb 6.1 `PROOF_TYPE::HONK`.
global HONK_IDENTIFIER: u32 = 0;

fn main(
    verification_key: [Field; HONK_VK_SIZE],
    proof: [Field; HONK_PROOF_SIZE],
    public_inputs: pub [Field; 1],
    key_hash: Field,
) {
    std::verify_proof_with_type(verification_key, proof, public_inputs, key_hash, HONK_IDENTIFIER);
}
