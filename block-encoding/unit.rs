impl CanonicalRule<Block> for () {}

impl LawfulBlock for Block {
    fn excepted(a: &[u8], b: &[u8]) -> bool {
        hash_collides(a, b)
    }
}
