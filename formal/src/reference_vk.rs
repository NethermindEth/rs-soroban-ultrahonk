pub const VK_BYTES: usize =
    VK_HEADER_WORDS * FIELD_ELEMENT_SIZE + NUMBER_OF_PRECOMPUTED_ENTITIES * GROUP_ELEMENT_SIZE;

/// Why a verification key could not be loaded from bytes.
///
/// The key is public data, so the variants only need to tell the deployer
/// what kind of mistake was made.
// Contracts expose these numbers to clients: never renumber or reuse one, here or in `VerifyError`.
// One block of 100 per enum, in a range that OpenZeppelin's Stellar contracts leave free.
#[contracterror]
#[repr(u32)]
#[derive(Debug, Copy, Clone, Eq, PartialEq)]
pub enum VkLoadError {
    /// The byte length is not that of a bb 6.1 key (1,888 bytes).
    InvalidLength = 9101,
    /// The header holds out-of-range or inconsistent values.
    InvalidParameters = 9102,
    /// A G1 commitment has a coordinate at or above the base-field modulus, or
    /// is not on the BN254 curve, or a sigma, ID or Lagrange commitment is at
    /// infinity.
    InvalidPoint = 9103,
}

/// A verifier bound to a Soroban environment, a proof flavour and a validated
/// verification key.
///
/// Construct with [`Self::new`], then use [`Self::verify`] for proofs of the
/// circuit the key represents. Key validation checks its encoding and
/// structural consistency; the application must establish that it is the
/// intended circuit's key.
///
/// A contract can store a verifier. One read from storage is not checked again:
/// read it only from the contract's own storage, and never take one from a caller.
pub struct UltraHonkVerifier {
    env: Env,
    flavour: Flavour,
    vk: VerificationKey,
    vk_hash: U256,
}

/// The stored form of [`UltraHonkVerifier`].
#[contracttype]
struct StoredVerifier {
    flavour: Flavour,
    vk_bytes: BytesN<{ vk::VK_BYTES }>,
    vk_hash: BytesN<32>,
}

fn header_word(w: &Word) -> Result<u64, VkLoadError> {
    match w.split_last_chunk::<8>() {
        Some((high, low)) if high.iter().all(|&b| b == 0) => Ok(u64::from_be_bytes(*low)),
        _ => Err(VkLoadError::InvalidParameters),
    }
}

// bb v6.1.0: honk_contract.hpp, loadVerificationKey; flavor.hpp, to_field_elements
pub fn load_vk_from_bytes(bytes: &Bytes) -> Result<VerificationKey, VkLoadError> {
    if bytes.len() as usize != VK_BYTES {
        return Err(VkLoadError::InvalidLength);
    }
    let mut buf = [Word::default(); VK_BYTES / FIELD_ELEMENT_SIZE];
    bytes.copy_into_slice(buf.as_flattened_mut());
    let [w0, w1, w2, points @ ..] = &buf;

    let log_circuit_size = header_word(w0)?;
    let num_public_inputs = header_word(w1)?;
    let pub_inputs_offset = header_word(w2)?;
    if !(1..=CONST_PROOF_SIZE_LOG_N as u64).contains(&log_circuit_size)
        || num_public_inputs < PAIRING_POINTS_SIZE as u64
        || pub_inputs_offset != 5
    {
        return Err(VkLoadError::InvalidParameters);
    }

    let infinity = Point::infinity();
    let mut commitments: [Point; NUMBER_OF_PRECOMPUTED_ENTITIES] =
        core::array::from_fn(|_| infinity.clone());
    for (commitment, point) in commitments
        .iter_mut()
        .zip(points.as_flattened().as_chunks::<GROUP_ELEMENT_SIZE>().0)
    {
        *commitment = Point::try_from_bytes(point).map_err(|_| VkLoadError::InvalidPoint)?;
    }
    // An all-zero key accepts an all-zero proof for any public inputs. bb never puts these
    // commitments at infinity, only those of unused selectors and tables, so the rest may be.
    if commitments[Wire::Sigma1.index()..=Wire::LagrangeLast.index()].contains(&infinity) {
        return Err(VkLoadError::InvalidPoint);
    }

    Ok(VerificationKey {
        log_circuit_size,
        num_public_inputs,
        pub_inputs_offset,
        commitments,
    })
}

/// Parse and validate a binary verification key written by bb 6.1's
/// `write_vk`, and bind it to the flavour of the proofs it will check.
///
/// The key does not record the flavour, since ZK and non-ZK proofs of a
/// circuit share one key. Pass the flavour the proofs were generated
/// with; a proof of the other flavour has a different length and is
/// rejected.
///
/// The integrator must fix the key, hardcoded or stored at deploy, and never
/// take it from a caller: a proof only shows that the circuit behind this key
/// accepts the public inputs.
///
/// # Errors
///
/// Returns [`VkLoadError::InvalidLength`] unless the key is 1,888 bytes,
/// [`VkLoadError::InvalidParameters`] if a header word exceeds 64 bits,
/// `log_circuit_size` is outside 1..=25, the public-input count is below 8,
/// or the offset is not 5, and [`VkLoadError::InvalidPoint`] if a
/// commitment has a coordinate at or above p or is off the curve, or if a
/// sigma, ID or Lagrange commitment is at infinity.
pub fn new(flavour: Flavour, vk_bytes: &Bytes) -> Result<Self, VkLoadError> {
    Ok(Self {
        env: env.clone(),
        flavour,
        vk: vk::load_vk_from_bytes(vk_bytes)?,
        // bb v6.1.0: flavor.hpp, NativeVerificationKey_::hash
        vk_hash: crate::hash::hash_to_fr(vk_bytes),
    })
}

/// The key in bb's byte layout, the inverse of the vk reader.
pub fn to_bytes(&self) -> Bytes {
    let header = [
        self.log_circuit_size,
        self.num_public_inputs,
        self.pub_inputs_offset,
    ]
    .map(|value| {
        let mut word = Word::default();
        word[24..].copy_from_slice(&value.to_be_bytes());
        word
    });
    let mut out = Bytes::from_slice(header.as_flattened());
    for point in &self.commitments {
        out.append(point.as_bn254().as_bytes().as_bytes());
    }
    out
}

/// Reads a key that [`load_vk_from_bytes`] accepted. Panics on a wrong length, its only check.
pub fn load_vk_unchecked(bytes: &Bytes) -> VerificationKey {
    let mut buf = [Word::default(); VK_BYTES / FIELD_ELEMENT_SIZE];
    bytes.copy_into_slice(buf.as_flattened_mut());
    let [w0, w1, w2, points @ ..] = &buf;
    let points = points.as_flattened().as_chunks::<GROUP_ELEMENT_SIZE>().0;
    let low_u64 = |w: &Word| u64::from_be_bytes(*w.last_chunk().expect("a word has 32 bytes"));

    VerificationKey {
        log_circuit_size: low_u64(w0),
        num_public_inputs: low_u64(w1),
        pub_inputs_offset: low_u64(w2),
        commitments: core::array::from_fn(|i| Point::from_bytes(&points[i])),
    }
}

fn try_from_val(verifier: &UltraHonkVerifier) -> Result<Self, Self::Error> {
    let stored = StoredVerifier {
        flavour: verifier.flavour,
        vk_bytes: verifier.vk.to_bytes().try_into()?,
        vk_hash: verifier.vk_hash.0.to_bytes(),
    };
    Ok(stored.into_val())
}

fn try_from_val(val: &Val) -> Result<Self, Self::Error> {
    let stored = StoredVerifier::try_from_val(val)?;
    Ok(Self {
        env: env.clone(),
        flavour: stored.flavour,
        vk: vk::load_vk_unchecked(stored.vk_bytes.as_bytes()),
        vk_hash: U256(Bn254Fr::from_bytes(stored.vk_hash)),
    })
}
