#[path = "claims/terms.rs"]
pub(crate) mod terms;

use commonware_codec::{Copying, Decode as _, Encode as _};
use terms::hash_collides;

use super::{
    super::Block,
    lawful::{CanonicalRule, LawfulBlock},
};

pub(super) type EncodingRule = <Block as commonware_codec::Read>::Cfg;

include!("binding.rs");

/// **`Write` writes the encoding of the block.** (Safety.) For a block of which `cfg` requires
/// the canonical encoding and that `Block::read_cfg` read from `bytes`, the bytes that `Write`
/// replays from the cache are the RLP encoding of the execution block, computed again. So
/// [`LawfulBlock::claim_round_trip`] is not only about the cache.
pub(crate) fn write_is_encoding(bytes: &[u8], cfg: &EncodingRule) -> bool {
    let block = match Block::decode_cfg(Copying(bytes), cfg) {
        Ok(block) => block,
        Err(_) => return true,
    };
    if !CanonicalRule::has_canonical_encoding(cfg, &block) {
        return true;
    }
    block.encode()[..] == alloy_rlp::encode(block.block())[..]
}
