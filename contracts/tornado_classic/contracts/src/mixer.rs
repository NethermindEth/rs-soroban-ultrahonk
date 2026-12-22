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
    /// All leaf positions in the tree are occupied.
    TreeFull = 5,
    /// No tree root has been stored yet.
    RootNotSet = 6,
    /// The public inputs must contain exactly two 32-byte fields.
    InvalidPublicInputs = 7,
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

/// Hashes two child nodes into their parent with Poseidon2.
fn hash_pair(env: &Env, left: &BytesN<32>, right: &BytesN<32>) -> BytesN<32> {
    let modulus = <BnScalar as Field>::modulus(env);
    let left_bytes = Bytes::from_array(env, &left.to_array());
    let right_bytes = Bytes::from_array(env, &right.to_array());
    let mut inputs = SorobanVec::new(env);
    inputs.push_back(U256::from_be_bytes(env, &left_bytes).rem_euclid(&modulus));
    inputs.push_back(U256::from_be_bytes(env, &right_bytes).rem_euclid(&modulus));
    let out = poseidon2_hash::<4, BnScalar>(env, &inputs);
    let out_bytes = out.to_be_bytes();
    let mut out_arr = [0u8; 32];
    out_bytes.copy_into_slice(&mut out_arr);
    BytesN::from_array(env, &out_arr)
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
    pub fn __constructor(env: Env, verifier: Address) {
        env.storage().instance().set(&key_verifier(), &verifier);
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
        if env.storage().persistent().has(&cm_key) {
            return Err(MixerError::CommitmentExists);
        }
        let next_index: u32 = env.storage().instance().get(&key_next_index()).unwrap_or(0);
        if next_index >= MAX_LEAVES {
            return Err(MixerError::TreeFull);
        }
        env.storage().persistent().set(&cm_key, &true);
        DepositEvent {
            idx: &next_index,
            commitment: &commitment,
        }
        .publish(&env);

        let mut cur = commitment;
        // Root of an empty subtree at the current level.
        let mut empty_subtree = BytesN::from_array(&env, &[0u8; 32]);
        for level in 0..TREE_DEPTH {
            let frontier_key = (key_frontier_prefix(), level);
            if (next_index >> level) & 1 == 0 {
                env.storage().instance().set(&frontier_key, &cur);
                cur = hash_pair(&env, &cur, &empty_subtree);
            } else {
                let left: BytesN<32> = env
                    .storage()
                    .instance()
                    .get(&frontier_key)
                    .expect("an earlier deposit stored the left sibling");
                cur = hash_pair(&env, &left, &cur);
            }
            empty_subtree = hash_pair(&env, &empty_subtree, &empty_subtree);
        }
        env.storage().instance().set(&key_root(), &cur);
        env.storage()
            .instance()
            .set(&key_next_index(), &(next_index + 1));

        Ok(next_index)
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
    /// Failures from the verifier are mapped to
    /// [`MixerError::VerificationFailed`].
    pub fn withdraw(env: Env, public_inputs: Bytes, proof_bytes: Bytes) -> Result<(), MixerError> {
        // Interpret public inputs as `[root, nullifier_hash]`.
        let (root_arr, nf_arr) = parse_public_inputs(&public_inputs)?;
        let nf_from_proof = BytesN::from_array(&env, &nf_arr);
        // Nullifier indicates a spent note; fail if already seen.
        let nf_key = (key_nullifier_prefix(), nf_from_proof.clone());
        if env.storage().persistent().has(&nf_key) {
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
            .expect("the constructor stored the verifier");
        verify_proof(&env, &verifier, public_inputs, proof_bytes)?;
        // Mark nullifier as spent and emit withdraw event containing nullifier hash.
        env.storage().persistent().set(&nf_key, &true);
        WithdrawEvent {
            nullifier_hash: &nf_from_proof,
        }
        .publish(&env);
        Ok(())
    }

    /// Returns true if the nullifier hash has already been consumed.
    pub fn is_nullifier_used(env: Env, nullifier_hash: BytesN<32>) -> bool {
        let nf_key = (key_nullifier_prefix(), nullifier_hash);
        env.storage().persistent().has(&nf_key)
    }

    /// Return the current Poseidon2 root, or `None` before a root is stored.
    pub fn get_root(env: Env) -> Option<BytesN<32>> {
        env.storage().instance().get(&key_root())
    }
}
