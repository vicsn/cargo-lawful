module

public import Aeneas

/-! # Models of the `bytes` crate

Trusted. `bytes` 1.12.1 (`src/bytes.rs`, `src/buf/buf_impl.rs`): a `Bytes` is modeled by its
contents, a `&[u8]` reader by the bytes it has left.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace CommonwareModels

/-- `bytes::Bytes`: an immutable byte buffer, modeled by its contents. -/
@[rust_type "bytes::bytes::Bytes"]
abbrev Bytes : Type := alloc.vec.Vec U8

/-- `impl From<Vec<u8>> for Bytes`: takes the vector's contents. -/
@[rust_fun "bytes::bytes::{core::convert::From<bytes::bytes::Bytes, alloc::vec::Vec<u8>>}::from"]
def Bytes.from_vec (v : alloc.vec.Vec U8) : Result Bytes := ok v

/-- `impl Deref<Target = [u8]> for Bytes`: the contents. -/
@[rust_fun "bytes::bytes::{core::ops::deref::Deref<bytes::bytes::Bytes, [u8]>}::deref"]
def Bytes.deref (b : Bytes) : Result (Slice U8) := ok (alloc.vec.Vec.deref b)

/-- `Bytes::len` (`src/bytes.rs`): the number of bytes. -/
@[rust_fun "bytes::bytes::{bytes::bytes::Bytes}::len"]
def Bytes.len (b : Bytes) : Result Usize := ok (alloc.vec.Vec.len b)

/-- `Bytes::copy_from_slice` (`src/bytes.rs`): a buffer holding a copy of `data`. -/
@[rust_fun "bytes::bytes::{bytes::bytes::Bytes}::copy_from_slice"]
def Bytes.copy_from_slice (data : Slice U8) : Result Bytes := ok { slice := data }

/-- `impl AsRef<[u8]> for Bytes` (`src/bytes.rs`): the contents, as `Deref`. -/
@[rust_fun "bytes::bytes::{core::convert::AsRef<bytes::bytes::Bytes, [u8]>}::as_ref"]
def Bytes.as_ref (b : Bytes) : Result (Slice U8) := ok (alloc.vec.Vec.deref b)

/-- The trait `bytes::Buf`, with the methods extracted code calls. `get_u8` and `copy_to_bytes`
(`fn copy_to_bytes(&mut self, len: usize) -> Bytes`) have defaults. -/
@[rust_trait "bytes::buf::buf_impl::Buf" (defaultMethods := ["get_u8", "copy_to_bytes"])]
structure Buf (Self : Type _) where
  remaining : Self → Result Usize
  chunk : Self → Result (Slice U8)
  advance : Self → Usize → Result Self
  get_u8 : Self → Result (U8 × Self)
  copy_to_bytes : Self → Usize → Result (Bytes × Self)

/-- `Buf::get_u8`'s default: panics if nothing remains, otherwise the first byte of the chunk,
then advances by one. -/
@[trait_default]
def Buf.get_u8.default {Self : Type _} (inst : Buf Self) (s : Self) : Result (U8 × Self) := do
  let r ← inst.remaining s
  if r < 1#usize then fail .panic
  else
    let c ← inst.chunk s
    let b ← Slice.index_usize c 0#usize
    let s1 ← inst.advance s 1#usize
    ok (b, s1)

/-- `BytesMut::put(src.take(limit))` (`src/bytes_mut.rs`, `src/buf/take.rs`), as
`Buf::copy_to_bytes`'s default runs it: while `src` has bytes left and the limit is not reached,
it appends the chunk of `src`, cut at the limit, and advances `src` past it. `fuel` bounds the
steps: each takes at least one byte, so the limit is enough. On an empty chunk of a buffer that
has bytes left the Rust loop does not end; the model fails there, so a proof that the code
returns shows it does not happen. -/
def Buf.copy_to_bytes.loop {Self : Type _} (remaining : Self → Result Usize)
    (chunk : Self → Result (Slice U8)) (advance : Self → Usize → Result Self) :
    Nat → Self → Usize → List U8 → Result (List U8 × Self)
  | fuel, s, limit, acc => do
    let r ← remaining s
    if r.val = 0 ∨ limit.val = 0 then ok (acc, s)
    else
      match fuel with
      | 0 => fail .panic
      | fuel + 1 => do
        let c ← chunk s
        let k : Usize := if (Slice.len c).val ≤ limit.val then Slice.len c else limit
        if k.val = 0 then fail .panic
        else
          let s1 ← advance s k
          let limit1 ← limit - k
          Buf.copy_to_bytes.loop remaining chunk advance fuel s1 limit1
            (acc ++ c.val.take k.val)

/-- `Buf::copy_to_bytes`'s default (`src/buf/buf_impl.rs`): it panics if fewer than `len` bytes
remain, otherwise copies the next `len` bytes into a `BytesMut` with `put(self.take(len))`, and
advances past them. An implementation which defines `copy_to_bytes` does not use it. -/
@[trait_default]
def Buf.copy_to_bytes.default {Self : Type _} (inst : Buf Self) (s : Self) (len : Usize) :
    Result (Bytes × Self) := do
  let r ← inst.remaining s
  if r < len then fail .panic
  else
    let (acc, s1) ←
      Buf.copy_to_bytes.loop inst.remaining inst.chunk inst.advance len.val s len []
    if h : acc.length ≤ Usize.max then ok (alloc.vec.Vec.from acc h, s1) else fail .panic

/-- `impl Buf for &[u8]`: `remaining` is the length. -/
@[rust_fun "bytes::buf::buf_impl::{bytes::buf::buf_impl::Buf<&'0 [u8]>}::remaining"]
def SliceBuf.remaining (s : Slice U8) : Result Usize := ok (Slice.len s)

/-- `impl Buf for &[u8]`: `chunk` is the whole slice. -/
@[rust_fun "bytes::buf::buf_impl::{bytes::buf::buf_impl::Buf<&'0 [u8]>}::chunk"]
def SliceBuf.chunk (s : Slice U8) : Result (Slice U8) := ok s

/-- `impl Buf for &[u8]`: `advance` panics past the end, otherwise drops `cnt` bytes. -/
@[rust_fun "bytes::buf::buf_impl::{bytes::buf::buf_impl::Buf<&'0 [u8]>}::advance"]
def SliceBuf.advance (s : Slice U8) (cnt : Usize) : Result (Slice U8) :=
  if Slice.len s < cnt then fail .panic else ok (Slice.drop s cnt)

/-- `impl<T: Buf> Buf for &mut T` forwards `remaining` to `T`. -/
@[rust_fun "bytes::buf::buf_impl::{bytes::buf::buf_impl::Buf<&'0 mut @T>}::remaining"]
def MutBuf.remaining {T : Type _} (inst : Buf T) (s : T) : Result Usize := inst.remaining s

/-- `impl<T: Buf> Buf for &mut T` forwards `chunk` to `T` (`deref_forward_buf!`). -/
@[rust_fun "bytes::buf::buf_impl::{bytes::buf::buf_impl::Buf<&'0 mut @T>}::chunk"]
def MutBuf.chunk {T : Type _} (inst : Buf T) (s : T) : Result (Slice U8) := inst.chunk s

/-- `impl BufMut for Vec<u8>`, `put_slice` (`src/buf/buf_mut.rs`): `self.extend_from_slice(src)`. -/
@[rust_fun "bytes::buf::buf_mut::{bytes::buf::buf_mut::BufMut<alloc::vec::Vec<u8>>}::put_slice"]
def VecBufMut.put_slice (v : alloc.vec.Vec U8) (src : Slice U8) : Result (alloc.vec.Vec U8) :=
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v src

/-- `bytes::BytesMut` (`src/bytes_mut.rs`): a growable byte buffer, modeled by its contents. -/
@[rust_type "bytes::bytes_mut::BytesMut"]
abbrev BytesMut : Type := alloc.vec.Vec U8

/-- `BytesMut::with_capacity`: an empty buffer. The capacity is not modeled. -/
@[rust_fun "bytes::bytes_mut::{bytes::bytes_mut::BytesMut}::with_capacity"]
def BytesMut.with_capacity (_capacity : Usize) : Result BytesMut := ok (alloc.vec.Vec.new U8)

/-- `BytesMut::len`: the number of bytes. -/
@[rust_fun "bytes::bytes_mut::{bytes::bytes_mut::BytesMut}::len"]
def BytesMut.len (b : BytesMut) : Result Usize := ok (alloc.vec.Vec.len b)

/-- `BytesMut::freeze`: the contents, as `Bytes`. -/
@[rust_fun "bytes::bytes_mut::{bytes::bytes_mut::BytesMut}::freeze"]
def BytesMut.freeze (b : BytesMut) : Result Bytes := ok b

/-- `impl BufMut for BytesMut`, `put_slice` (`src/bytes_mut.rs`): `self.extend_from_slice(src)`. -/
@[rust_fun "bytes::bytes_mut::{bytes::buf::buf_mut::BufMut<bytes::bytes_mut::BytesMut>}::put_slice"]
def BytesMutBufMut.put_slice (b : BytesMut) (src : Slice U8) : Result BytesMut :=
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b src

end CommonwareModels
