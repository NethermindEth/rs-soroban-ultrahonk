//! Negation of a G1 point given by its bytes.

use crate::proof::Word;

/// BN254 base-field modulus `p`, big-endian.
pub const FP_MODULUS_BE: Word = [
    0x30, 0x64, 0x4e, 0x72, 0xe1, 0x31, 0xa0, 0x29, 0xb8, 0x50, 0x45, 0xb6, 0x81, 0x81, 0x58, 0x5d,
    0x97, 0x81, 0x6a, 0x91, 0x68, 0x71, 0xca, 0x8d, 0x3c, 0x20, 0x8c, 0x16, 0xd8, 0x7c, 0xfd, 0x47,
];

/// The `y` coordinate of `-P` for a point `P` with the coordinate `y`: `p - y`, or zero for
/// zero, the `y` of the point at infinity. `y` must be below `p`.
pub fn negate_y(y: &Word) -> Word {
    let mut out = *y;
    if *y == [0; 32] {
        return out;
    }
    let mut borrow = 0u16;
    let mut i = 32;
    while i > 0 {
        i -= 1;
        let d = u16::from(FP_MODULUS_BE[i])
            .wrapping_sub(u16::from(y[i]))
            .wrapping_sub(borrow);
        out[i] = d as u8;
        borrow = (d >> 8) & 1;
    }
    out
}
