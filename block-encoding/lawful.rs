//! What a block type must guarantee of its encoding, for any block type.
//!
//! [`LawfulBlock`] states what `commonware_consensus::Block` documents: a canonical encoding.
//! It belongs beside `Block` in Commonware; it lives here until it moves there.

use commonware_codec::{Copying, Decode as _, Encode, Read};

/// A decoder configuration that says of which blocks it requires the canonical encoding.
///
/// The default says: of every block. A configuration whose decoder does not always require it
/// overrides the method. A configuration that keeps the default without such a decoder makes
/// the laws false of its block type, so they cannot be proved.
pub(crate) trait CanonicalRule<B> {
    /// Whether the decoder under this configuration accepts `block` only in its canonical
    /// encoding.
    fn has_canonical_encoding(&self, _block: &B) -> bool {
        true
    }
}

/// A block type whose encoding meets the requirements of `commonware_consensus::Block`.
///
/// The laws are the provided methods. Each returns `true` on every input exactly when its
/// property holds of the type. They call the type's own decoder, encoder and equality, as a node
/// does: `Decode::decode_cfg`, `Encode::encode` and `==`. They also ask the decoder's
/// configuration what it requires ([`CanonicalRule`]). An implementation supplies the required
/// method and must not override a law. The required method limits what the laws say of the
/// type: review it with the laws.
pub(crate) trait LawfulBlock:
    commonware_consensus::Block + Read<Cfg: CanonicalRule<Self>> + Encode + PartialEq
{
    /// Whether the inputs `a` and `b` are a named exception to [`Self::claim_canonical_encoding`]: a
    /// pair for which the type does not claim it. A type without exceptions returns `false`.
    fn excepted(a: &[u8], b: &[u8]) -> bool;

    /// **Round trip.** (Safety.) When the decoder accepts `bytes` as a block under `cfg`,
    /// encoding that block gives exactly `bytes`: `encode(decode(bytes)) == bytes`.
    fn claim_round_trip(bytes: &[u8], cfg: &Self::Cfg) -> bool {
        match Self::decode_cfg(Copying(bytes), cfg) {
            Ok(block) => block.encode()[..] == bytes[..],
            Err(_) => true,
        }
    }

    /// **Canonical encoding.** (Safety.) When the decoder accepts both `a` and `b` under `cfg`
    /// as equal blocks, of which `cfg` requires the canonical encoding, `a` and `b` are the
    /// same bytes: the decoder rejects alternate encodings of the same block.
    ///
    /// Without this law, one faulty proposer can harm liveness past its own view. An erasure
    /// coding commitment covers the exact bytes of a block. A block proposed in an alternate
    /// encoding is valid, so honest validators finalize it with a commitment to those bytes. A
    /// node that later builds the same block from its contents writes the canonical bytes, whose
    /// commitment differs: it cannot serve or check shards for the finalized block. If no honest
    /// node kept the proposed bytes, the block cannot be recovered from shards. Safety is not
    /// affected: the nodes agree on the block and its digest.
    fn claim_canonical_encoding(a: &[u8], b: &[u8], cfg: &Self::Cfg) -> bool {
        let (x, y) = match (
            Self::decode_cfg(Copying(a), cfg),
            Self::decode_cfg(Copying(b), cfg),
        ) {
            (Ok(x), Ok(y)) => (x, y),
            _ => return true,
        };
        if !cfg.has_canonical_encoding(&x) || !cfg.has_canonical_encoding(&y) {
            return true;
        }
        if x != y {
            return true;
        }
        a[..] == b[..] || Self::excepted(a, b)
    }
}
