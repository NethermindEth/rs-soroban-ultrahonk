// Verifies an UltraHonk proof of `simple_circuit`, so this proof's pairing-point object is
// the inner proof's deferred KZG accumulator rather than the default.
global HONK_VK_SIZE: u32 = 112;
global HONK_PROOF_SIZE: u32 = 456;
global HONK_IDENTIFIER: u32 = 1;

fn main(
    verification_key: [Field; HONK_VK_SIZE],
    proof: [Field; HONK_PROOF_SIZE],
    public_inputs: pub [Field; 1],
) {
    std::verify_proof_with_type(verification_key, proof, public_inputs, 0, HONK_IDENTIFIER);
}
