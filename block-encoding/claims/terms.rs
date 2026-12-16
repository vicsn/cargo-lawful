//! What the claims are stated in.

use commonware_codec::{Copying, Decode as _};

use super::{Block, EncodingRule};

/// Whether `a` and `b` show a collision of the block hash: `Block::read_cfg` reads them as two
/// blocks with the same hash whose execution blocks `alloy_rlp` encodes differently. It reads
/// them under the rule that requires no canonical encoding, which accepts what any rule accepts.
///
/// The block hash is taken as any function of a block, in the way of the hash model of
/// Commonware's `cryptography/src/formal/environment.rs`: nothing is assumed of it, and a claim
/// that depends on it names the collision instead. `==` on two blocks compares their hashes
/// first (`PartialEq for SealedHeader` in reth), so two equal blocks that encode differently are
/// such a collision.
pub(crate) fn hash_collides(a: &[u8], b: &[u8]) -> bool {
    let rule = EncodingRule::default();
    match (
        Block::decode_cfg(Copying(a), &rule),
        Block::decode_cfg(Copying(b), &rule),
    ) {
        (Ok(x), Ok(y)) => {
            x.block().hash() == y.block().hash()
                && alloy_rlp::encode(x.block())[..] != alloy_rlp::encode(y.block())[..]
        }
        _ => false,
    }
}
