// Small circuit whose gates reach every UltraHonk relation, so a wrong relation
// cannot pass just because the other test circuits leave it at zero (issue #62).
// Gate kind -> relation, in bb 6.1:
//   ROM read, RAM write/read         -> memory
//   ECDSA secp256k1 (bigfield)       -> non-native field (and range, lookup)
//   multi_scalar_mul (cycle_group)   -> elliptic
//   poseidon2_permutation            -> poseidon2 external / internal
//   u8 xor                           -> lookup
//   byte/scalar range checks, bigfield limbs -> delta range
use std::embedded_curve_ops::{EmbeddedCurvePoint, EmbeddedCurveScalar, multi_scalar_mul};

global ROM: [Field; 4] = [11, 22, 33, 44];

fn main(
    i: u32,
    j: u32,
    x: Field,
    base_x: Field,
    base_y: Field,
    pub_key_x: [u8; 32],
    pub_key_y: [u8; 32],
    signature: [u8; 64],
    message_hash: [u8; 32],
) -> pub Field {
    // ROM: constant array read at a witness index.
    let rom = ROM[i];

    // RAM: writes and reads at witness indices (Prover.toml has i != j, so the
    // result depends on both the RAM write of x and the ROM value).
    let mut ram = [0; 4];
    ram[i] = x;
    ram[j] = rom;
    let mem = ram[i] + ram[j];

    // Non-native field arithmetic, via bb's bigfield ECDSA verifier.
    assert(std::ecdsa_secp256k1::verify_signature(pub_key_x, pub_key_y, signature, message_hash));

    // Lookup table read: 8-bit xor.
    let xor = (pub_key_x[0] ^ signature[0]) as Field;

    // Variable-base scalar multiplication on Grumpkin.
    let base = EmbeddedCurvePoint { x: base_x, y: base_y };
    let point = multi_scalar_mul([base], [EmbeddedCurveScalar::from_field(x)]);

    std::hash::poseidon2_permutation([mem, xor, point.x, point.y])[0]
}
