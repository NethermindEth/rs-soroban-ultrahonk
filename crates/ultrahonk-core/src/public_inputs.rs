//! The checks on a circuit's public inputs, and the public-input delta: the factor the permutation argument needs so that the grand product
//! accounts for the public inputs.
//!
//! It is a quotient of two products with one factor per public input. The caller absorbs the
//! inputs in order with [`PublicInputDelta::absorb`], computes the inverse of
//! [`PublicInputDelta::denominator`] elsewhere, and passes it to [`PublicInputDelta::finish`],
//! which checks it.

use crate::field::Fr;
use crate::host::Host;
use crate::proof::{fr_is_canonical, Word};
use crate::types::{FIELD_ELEMENT_SIZE, PAIRING_POINTS_SIZE};

/// bb's offset between the row indices of the two products.
// bb v6.1.0: honk_contract.hpp, PERMUTATION_ARGUMENT_VALUE_SEPARATOR
pub const PERMUTATION_ARGUMENT_VALUE_SEPARATOR: u64 = 1 << 28;

/// Bytes that [`check_public_inputs`] reads in one call: 32 words.
const BYTES_PER_READ: usize = 1024;

/// The bytes of the circuit's public inputs, which the caller can keep outside this crate.
pub trait PublicInputs {
    /// How many bytes there are.
    fn byte_len(&self) -> usize;

    /// Copies the bytes from `start` on into `out` and fills it. The caller of this method
    /// keeps `start + out.len()` within [`Self::byte_len`].
    fn read(&self, start: usize, out: &mut [u8]);
}

/// Why [`check_public_inputs`] rejected the public inputs.
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum PublicInputsError {
    /// The bytes are not a whole number of words, or not as many words as the key expects.
    PublicInputsLength,
    /// An input is at or above `r`.
    NonCanonicalField,
}

/// Whether every 32-byte word of `data` is below `r`.
fn words_are_canonical(data: &[u8]) -> bool {
    let mut i = 0;
    while i < data.len() / FIELD_ELEMENT_SIZE {
        let start = i * FIELD_ELEMENT_SIZE;
        let word = <&Word>::try_from(&data[start..start + FIELD_ELEMENT_SIZE]).unwrap();
        if !fr_is_canonical(word) {
            return false;
        }
        i += 1;
    }
    true
}

/// Checks the public inputs against the key's `num_public_inputs`, which includes the eight
/// limbs of the pairing-point object; `inputs` does not hold those.
///
/// bb checks each input while it hashes them. Here the checks are made first, so that the
/// transcript and the delta read inputs that are known to be canonical.
///
/// # Errors
///
/// - [`PublicInputsError::PublicInputsLength`] when `inputs` is not a whole number of 32-byte
///   words, or when their count is not `num_public_inputs - 8`.
/// - [`PublicInputsError::NonCanonicalField`] when an input is at or above `r`.
// bb v6.1.0: honk_contract.hpp, verify, generateEtaChallenge; honk_zk_contract.hpp, verify, generateEtaChallenge
pub fn check_public_inputs<P: PublicInputs>(
    inputs: &P,
    num_public_inputs: u64,
) -> Result<(), PublicInputsError> {
    let len = inputs.byte_len();
    let rest = len % FIELD_ELEMENT_SIZE;
    let limbs = PAIRING_POINTS_SIZE as u64;
    if rest != 0
        || num_public_inputs < limbs
        || (len / FIELD_ELEMENT_SIZE) as u64 != num_public_inputs - limbs
    {
        return Err(PublicInputsError::PublicInputsLength);
    }
    let mut buf = [0u8; BYTES_PER_READ];
    let mut start = 0;
    while start < len {
        let left = len - start;
        let count = if left < BYTES_PER_READ {
            left
        } else {
            BYTES_PER_READ
        };
        inputs.read(start, &mut buf[..count]);
        if !words_are_canonical(&buf[..count]) {
            return Err(PublicInputsError::NonCanonicalField);
        }
        start += count;
    }
    Ok(())
}

/// The two running products of the delta and the offsets of their next factors.
pub struct PublicInputDelta {
    beta: Fr,
    numerator: Fr,
    denominator: Fr,
    numerator_acc: Fr,
    denominator_acc: Fr,
}

impl PublicInputDelta {
    /// Empty products for the challenges `beta` and `gamma`. `offset` is the row of the first
    /// public input.
    // bb v6.1.0: honk_contract.hpp, computePublicInputDelta; honk_zk_contract.hpp, computePublicInputDelta
    #[inline(always)]
    pub fn new(beta: &Fr, gamma: &Fr, offset: u64) -> Self {
        let offset = Fr::from_u64(offset);
        let separator = Fr::from_u64(PERMUTATION_ARGUMENT_VALUE_SEPARATOR);
        Self {
            beta: beta.clone(),
            numerator: Fr::ONE,
            denominator: Fr::ONE,
            numerator_acc: gamma + beta * (separator + &offset),
            denominator_acc: gamma - beta * (offset + Fr::ONE),
        }
    }

    /// Multiplies one factor into each product: the next public input in circuit order.
    #[inline(always)]
    pub fn absorb(&mut self, input: &Fr) {
        self.numerator = &self.numerator * (&self.numerator_acc + input);
        self.denominator = &self.denominator * (&self.denominator_acc + input);
        self.numerator_acc = &self.numerator_acc + &self.beta;
        self.denominator_acc = &self.denominator_acc - &self.beta;
    }

    /// The product whose inverse [`Self::finish`] takes.
    #[inline(always)]
    pub fn denominator(&self) -> &Fr {
        &self.denominator
    }

    /// The numerator times `inverse_hint`, if `inverse_hint` is the inverse of the
    /// denominator; otherwise `None`. `None` for every hint when the denominator is zero.
    #[inline(always)]
    pub fn finish(&self, inverse_hint: &Fr) -> Option<Fr> {
        if (&self.denominator * inverse_hint) == Fr::ONE {
            Some(&self.numerator * inverse_hint)
        } else {
            None
        }
    }
}

/// Absorbs every 32-byte word of `data`.
fn absorb_words(delta: &mut PublicInputDelta, data: &[u8]) {
    let mut i = 0;
    while i < data.len() / FIELD_ELEMENT_SIZE {
        let start = i * FIELD_ELEMENT_SIZE;
        let word = <&Word>::try_from(&data[start..start + FIELD_ELEMENT_SIZE]).unwrap();
        delta.absorb(&Fr::from_array(word));
        i += 1;
    }
}

/// The public-input delta over the circuit's inputs, which `host` holds, and then the eight
/// limbs of the pairing-point object. `offset` is the row of the first public input. `None`
/// when the denominator is zero, or when the host's inverse of it is wrong.
///
/// The inputs must have passed [`check_public_inputs`]: one at or above `r` would be reduced
/// here, while the transcript hashes it as written.
// bb v6.1.0: honk_contract.hpp, computePublicInputDelta; honk_zk_contract.hpp, computePublicInputDelta
pub fn compute_public_input_delta<H: Host + PublicInputs>(
    host: &mut H,
    pairing_point_object: &[Fr; PAIRING_POINTS_SIZE],
    beta: &Fr,
    gamma: &Fr,
    offset: u64,
) -> Option<Fr> {
    let mut delta = PublicInputDelta::new(beta, gamma, offset);
    let len = host.byte_len();
    let mut buf = [0u8; BYTES_PER_READ];
    let mut start = 0;
    while start < len {
        let left = len - start;
        let count = if left < BYTES_PER_READ {
            left
        } else {
            BYTES_PER_READ
        };
        host.read(start, &mut buf[..count]);
        absorb_words(&mut delta, &buf[..count]);
        start += count;
    }
    let mut i = 0;
    while i < PAIRING_POINTS_SIZE {
        delta.absorb(&pairing_point_object[i]);
        i += 1;
    }

    // The host traps on zero; `finish` rejects a zero denominator for every hint.
    if delta.denominator().is_zero() {
        return None;
    }
    let hint = host.fr_inverse(delta.denominator());
    delta.finish(&hint)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The inverse of a non-zero `x`, by Fermat: `x^(r-2)`.
    fn inverse(x: &Fr) -> Fr {
        // r - 2, big-endian 64-bit words.
        let e = [
            0x3064_4e72_e131_a029_u64,
            0xb850_45b6_8181_585d,
            0x2833_e848_79b9_7091,
            0x43e1_f593_efff_ffff,
        ];
        let mut acc = Fr::ONE;
        for word in e {
            for bit in (0..64).rev() {
                acc = &acc * &acc;
                if (word >> bit) & 1 == 1 {
                    acc = &acc * x;
                }
            }
        }
        acc
    }

    fn delta(inputs: &[u64], beta: u64, gamma: u64, offset: u64) -> PublicInputDelta {
        let mut d = PublicInputDelta::new(&Fr::from_u64(beta), &Fr::from_u64(gamma), offset);
        for &x in inputs {
            d.absorb(&Fr::from_u64(x));
        }
        d
    }

    /// One input: `(gamma + beta * (2^28 + offset) + x) / (gamma - beta * (offset + 1) + x)`.
    #[test]
    fn one_input_gives_the_quotient_of_its_factors() {
        let d = delta(&[7], 3, 1000, 5);
        let numerator = Fr::from_u64(1000 + 3 * ((1 << 28) + 5) + 7);
        let denominator = Fr::from_u64(1000 - 3 * 6 + 7);
        assert_eq!(*d.denominator(), denominator);
        let expected = &numerator * &inverse(&denominator);
        assert_eq!(d.finish(&inverse(&denominator)), Some(expected));
    }

    #[test]
    fn a_wrong_hint_is_rejected() {
        let d = delta(&[1, 2, 3], 5, 77, 5);
        let good = inverse(d.denominator());
        assert!(d.finish(&good).is_some());
        assert_eq!(d.finish(&(&good + &Fr::ONE)), None);
        assert_eq!(d.finish(&Fr::ZERO), None);
    }

    /// With `beta = 1`, `gamma = 6` and offset 5 the first denominator factor is zero.
    #[test]
    fn a_zero_denominator_rejects_every_hint() {
        let d = delta(&[0, 9], 1, 6, 5);
        assert!(d.denominator().is_zero());
        for hint in [Fr::ZERO, Fr::ONE, Fr::from_u64(12345)] {
            assert_eq!(d.finish(&hint), None);
        }
    }
}
