impl CanonicalRule<Block> for EncodingRule {
    /// What `Block::read_cfg` asks of the execution block it decoded.
    fn has_canonical_encoding(&self, block: &Block) -> bool {
        Self::has_canonical_encoding(self, block.block())
    }
}

impl LawfulBlock for Block {
    /// The two inputs show a collision of the block hash ([`hash_collides`]).
    fn excepted(a: &[u8], b: &[u8]) -> bool {
        hash_collides(a, b)
    }
}
