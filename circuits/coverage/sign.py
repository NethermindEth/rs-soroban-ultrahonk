#!/usr/bin/env python3
"""Print the ECDSA inputs of circuits/coverage/Prover.toml.

A real secp256k1 signature: RFC 6979 deterministic nonce, low-s normalised (which
Noir's verify_signature requires), so the output never changes. Key and message
are fixed test values. Needs `pip install ecdsa==0.19.1`.
"""
import hashlib

from ecdsa import SECP256k1, SigningKey
from ecdsa.util import sigencode_strings_canonize

secret = hashlib.sha256(b"coverage circuit test key").digest()
digest = hashlib.sha256(b"coverage circuit test message").digest()

sk = SigningKey.from_string(secret, curve=SECP256k1)
r, s = sk.sign_digest_deterministic(
    digest, hashfunc=hashlib.sha256, sigencode=sigencode_strings_canonize
)
assert sk.get_verifying_key().verify_digest(r + s, digest)
point = sk.get_verifying_key().to_string()  # x || y, 32 bytes each


def toml(name, data):
    print(f"{name} = [{', '.join(str(b) for b in data)}]")


toml("pub_key_x", point[:32])
toml("pub_key_y", point[32:])
toml("signature", r + s)
toml("message_hash", digest)
