extern crate alloc;

use alloc::vec::Vec;
use soroban_poseidon::{poseidon2_hash, Field};
use soroban_sdk::{
    contract, contracterror, contractevent, contractimpl, crypto::BnScalar, symbol_short, Address,
    Bytes, BytesN, Env, IntoVal, InvokeError, Symbol, Val, Vec as SorobanVec, U256,
};

/// Tracks a depth-20 Poseidon2 tree and the nullifier hashes already spent.
/// The verifier address chosen at deployment determines the circuit and
/// proof flavour that the mixer trusts.
#[contract]
pub struct MixerContract;

/// Failures reported by the mixer, including calls to the external verifier.
#[contracterror]
#[repr(u32)]
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum MixerError {
    /// The same commitment bytes have already been deposited.
    CommitmentExists = 1,
    /// A successful withdrawal already consumed this nullifier hash.
    NullifierUsed = 2,
    /// The verifier call failed or did not return a successful result.
    VerificationFailed = 3,
    /// The proof names a different root from the current tree root.
    RootMismatch = 4,
    /// The mixer has no stored verifier address.
    VerifierNotSet = 5,
    /// All leaf positions in the tree are occupied.
    TreeFull = 6,
    /// No tree root has been stored yet.
    RootNotSet = 7,
    /// The verifier address has already been set.
    AlreadyInitialized = 8,
    /// The public inputs must contain exactly two 32-byte fields.
    InvalidPublicInputs = 9,
}

/// A deposit publishes the leaf index as a topic and the commitment in the data map.
#[contractevent(topics = ["deposit"], data_format = "map")]
pub struct DepositEvent<'a> {
    /// Zero-based position of the new leaf.
    #[topic]
    pub idx: &'a u32,
    /// The 32 bytes supplied to [`MixerContract::deposit`].
    pub commitment: &'a BytesN<32>,
}

/// A successful withdrawal publishes the spent nullifier hash as its only data value.
#[contractevent(topics = ["withdraw"], data_format = "single-value")]
pub struct WithdrawEvent<'a> {
    /// The second public input of the accepted proof.
    pub nullifier_hash: &'a BytesN<32>,
}

fn key_commitment_prefix() -> Symbol {
    symbol_short!("cm")
}
fn key_nullifier_prefix() -> Symbol {
    symbol_short!("nf")
}
fn key_root() -> Symbol {
    symbol_short!("root")
}
fn key_frontier_prefix() -> Symbol {
    symbol_short!("fr")
}
fn key_next_index() -> Symbol {
    symbol_short!("idx")
}
fn key_verifier() -> Symbol {
    symbol_short!("ver")
}

const TREE_DEPTH: u32 = 20;
const MAX_LEAVES: u32 = 1u32 << TREE_DEPTH;

fn poseidon2_hash2(env: &Env, a: &BytesN<32>, b: &BytesN<32>) -> BytesN<32> {
    let modulus = <BnScalar as Field>::modulus(env);
    let a_bytes = Bytes::from_array(env, &a.to_array());
    let b_bytes = Bytes::from_array(env, &b.to_array());
    let mut inputs = SorobanVec::new(env);
    inputs.push_back(U256::from_be_bytes(env, &a_bytes).rem_euclid(&modulus));
    inputs.push_back(U256::from_be_bytes(env, &b_bytes).rem_euclid(&modulus));
    let out = poseidon2_hash::<4, BnScalar>(env, &inputs);
    let out_bytes = out.to_be_bytes();
    let mut out_arr = [0u8; 32];
    out_bytes.copy_into_slice(&mut out_arr);
    BytesN::from_array(env, &out_arr)
}

fn zeroes_for_tree(env: &Env) -> Vec<BytesN<32>> {
    // zero[0] = 0; zero[i+1] = H(zero[i], zero[i])
    let mut zeroes = Vec::with_capacity(TREE_DEPTH as usize + 1);
    let mut cur = BytesN::from_array(env, &[0u8; 32]);
    zeroes.push(cur.clone());
    for _ in 0..TREE_DEPTH {
        cur = poseidon2_hash2(env, &cur, &cur);
        zeroes.push(cur.clone());
    }
    zeroes
}

fn parse_public_inputs(bytes: &Bytes) -> Result<([u8; 32], [u8; 32]), MixerError> {
    if bytes.len() != 64 {
        return Err(MixerError::InvalidPublicInputs);
    }
    let mut buf = [0u8; 64];
    bytes.copy_into_slice(&mut buf);
    let mut root = [0u8; 32];
    root.copy_from_slice(&buf[..32]);
    let mut nullifier_hash = [0u8; 32];
    nullifier_hash.copy_from_slice(&buf[32..]);
    Ok((root, nullifier_hash))
}

fn verify_proof(
    env: &Env,
    verifier: &Address,
    public_inputs: Bytes,
    proof_bytes: Bytes,
) -> Result<(), MixerError> {
    let mut args: SorobanVec<Val> = SorobanVec::new(env);
    args.push_back(public_inputs.into_val(env));
    args.push_back(proof_bytes.into_val(env));
    env.try_invoke_contract::<(), InvokeError>(verifier, &Symbol::new(env, "verify_proof"), args)
        .map_err(|_| MixerError::VerificationFailed)?
        .map_err(|_| MixerError::VerificationFailed)
}

#[contractimpl]
impl MixerContract {
    /// Store the address used for every withdrawal. The constructor does
    /// not call the verifier or validate its key.
    ///
    /// # Errors
    ///
    /// Returns [`MixerError::AlreadyInitialized`] if the address is already set.
    pub fn __constructor(env: Env, verifier: Address) -> Result<(), MixerError> {
        if env.storage().instance().has(&key_verifier()) {
            return Err(MixerError::AlreadyInitialized);
        }
        env.storage().instance().set(&key_verifier(), &verifier);
        Ok(())
    }

    /// Append a commitment, update the root and return the zero-based leaf
    /// index. A successful deposit emits a [`DepositEvent`].
    ///
    /// # Errors
    ///
    /// Returns [`MixerError::CommitmentExists`] for duplicate bytes or
    /// [`MixerError::TreeFull`] when the tree has no free leaf.
    pub fn deposit(env: Env, commitment: BytesN<32>) -> Result<u32, MixerError> {
        let cm_key = (key_commitment_prefix(), commitment.clone());
        if env.storage().instance().has(&cm_key) {
            return Err(MixerError::CommitmentExists);
        }
        // Incremental Merkle: frontier + next_index
        let zeroes = zeroes_for_tree(&env);
        let mut next_index: u32 = env
            .storage()
            .instance()
            .get(&key_next_index())
            .unwrap_or(0u32);
        if next_index >= MAX_LEAVES {
            return Err(MixerError::TreeFull);
        }
        let idx = next_index;
        env.storage().instance().set(&cm_key, &true);
        DepositEvent {
            idx: &idx,
            commitment: &commitment,
        }
        .publish(&env);
        // leaf index used for insertion
        let ins_idx = next_index;
        let mut cur = commitment.clone();
        let mut i = 0u32;
        while i < TREE_DEPTH {
            let bit = (ins_idx >> i) & 1;
            if bit == 0 {
                // save left sibling at this level, pair with zero
                let fk = (key_frontier_prefix(), i);
                env.storage().instance().set(&fk, &cur);
                let z = &zeroes[i as usize];
                cur = poseidon2_hash2(&env, &cur, z);
            } else {
                // combine with existing left sibling
                let fk = (key_frontier_prefix(), i);
                let left: BytesN<32> = env
                    .storage()
                    .instance()
                    .get(&fk)
                    .unwrap_or_else(|| zeroes[i as usize].clone());
                cur = poseidon2_hash2(&env, &left, &cur);
            }
            i += 1;
        }
        // update root and next_index
        env.storage().instance().set(&key_root(), &cur);
        next_index = next_index.saturating_add(1);
        env.storage().instance().set(&key_next_index(), &next_index);

        Ok(idx)
    }

    /// Check the current root and an unused nullifier hash, then call the
    /// configured verifier. Pass the root followed by the nullifier hash
    /// as two 32-byte fields. A successful call marks the hash as spent
    /// and emits a [`WithdrawEvent`].
    ///
    /// # Errors
    ///
    /// Returns [`MixerError::InvalidPublicInputs`] for a wrong input length
    /// or [`MixerError::NullifierUsed`] for a spent hash. A missing or stale
    /// root gives [`MixerError::RootNotSet`] or [`MixerError::RootMismatch`].
    /// A missing address gives [`MixerError::VerifierNotSet`]. Failures from
    /// the verifier are mapped to [`MixerError::VerificationFailed`].
    pub fn withdraw(env: Env, public_inputs: Bytes, proof_bytes: Bytes) -> Result<(), MixerError> {
        // Interpret public inputs as `[root, nullifier_hash]`.
        let (root_arr, nf_arr) = parse_public_inputs(&public_inputs)?;
        let nf_from_proof = BytesN::from_array(&env, &nf_arr);
        // Nullifier indicates a spent note; fail if already seen.
        let nf_key = (key_nullifier_prefix(), nf_from_proof.clone());
        if env.storage().instance().has(&nf_key) {
            return Err(MixerError::NullifierUsed);
        }
        let root_from_proof = BytesN::from_array(&env, &root_arr);
        // Proof must bind to the current Merkle root.
        let stored_root: BytesN<32> = env
            .storage()
            .instance()
            .get(&key_root())
            .ok_or(MixerError::RootNotSet)?;
        if stored_root != root_from_proof {
            return Err(MixerError::RootMismatch);
        }
        // Verify proof against the stored VK on the external verifier contract.
        let verifier: Address = env
            .storage()
            .instance()
            .get(&key_verifier())
            .ok_or(MixerError::VerifierNotSet)?;
        verify_proof(&env, &verifier, public_inputs, proof_bytes)?;
        // Mark nullifier as spent and emit withdraw event containing nullifier hash.
        env.storage().instance().set(&nf_key, &true);
        WithdrawEvent {
            nullifier_hash: &nf_from_proof,
        }
        .publish(&env);
        Ok(())
    }

    /// Returns true if the nullifier hash has already been consumed.
    pub fn is_nullifier_used(env: Env, nullifier_hash: BytesN<32>) -> bool {
        let nf_key = (key_nullifier_prefix(), nullifier_hash);
        env.storage().instance().has(&nf_key)
    }

    /// Return the current Poseidon2 root, or `None` before a root is stored.
    pub fn get_root(env: Env) -> Option<BytesN<32>> {
        env.storage().instance().get(&key_root())
    }
}

#[cfg(any(test, feature = "testutils"))]
#[contractimpl]
impl MixerContract {
    /// Override the root without updating the tree frontier or leaf index.
    /// Only available in tests and builds with the `testutils` feature.
    pub fn set_root(env: Env, root: BytesN<32>) -> Result<(), MixerError> {
        env.storage().instance().set(&key_root(), &root);
        Ok(())
    }
}
