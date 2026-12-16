module

public import Aeneas

/-! # Models of standard library items

Trusted. Rust's core library at the toolchain Charon pins; each model follows its source, cited.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace CommonwareModels

/-- `core::hint::unreachable_unchecked` (`core/src/hint.rs`): undefined behavior if reached, so
it fails. -/
@[rust_fun "core::hint::unreachable_unchecked"]
def unreachable_unchecked : Result Never := fail .panic

/-- `Option::unwrap_unchecked` (`core/src/option.rs`): the value of `Some`; undefined behavior on
`None`, where it fails. -/
@[rust_fun "core::option::{core::option::Option<@T>}::unwrap_unchecked"]
def Option.unwrap_unchecked {T : Type _} : Option T → Result T
  | some x => ok x
  | none => fail .panic

/-- `<[T]>::get_unchecked` (`core/src/slice/mod.rs`): what indexing with `index` returns, which
fails where `get_unchecked` is undefined behavior (an index or range out of bounds). Replaces the
opaque declaration of Aeneas's library. -/
@[rust_fun "core::slice::{[@T]}::get_unchecked"]
def Slice.get_unchecked {T I Output : Type _}
    (inst : core.slice.index.SliceIndex I (Slice T) Output) (s : Slice T) (i : I) :
    Result Output :=
  inst.index i s

/-- `<[T]>::get_unchecked_mut` (`core/src/slice/mod.rs`): `index_mut`, which fails where
`get_unchecked_mut` is undefined behavior. -/
@[rust_fun "core::slice::{[@T]}::get_unchecked_mut"]
def Slice.get_unchecked_mut {T I Output : Type _}
    (inst : core.slice.index.SliceIndex I (Slice T) Output) (s : Slice T) (i : I) :
    Result (Output × (Output → Slice T)) :=
  inst.index_mut i s

/-- `Option::ok_or_else` (`core/src/option.rs`): `Ok` of the value of `Some`; on `None`, `Err`
of what `err` returns. `err` is not called on `Some`. -/
@[rust_fun "core::option::{core::option::Option<@T>}::ok_or_else"]
def Option.ok_or_else {T E F : Type _} (inst : core.ops.function.FnOnce F Unit E)
    (o : Option T) (err : F) : Result (core.result.Result T E) :=
  match o with
  | some x => ok (.Ok x)
  | none => do
    let e ← inst.call_once err ()
    ok (.Err e)

/-- `impl<T> Default for Option<T>` (`core/src/option.rs`): `None`. -/
@[rust_fun "core::option::{core::default::Default<core::option::Option<@T>>}::default"]
def Option.default (T : Type _) : Result (Option T) := ok none

/-- `Result::map` (`core/src/result.rs`): applies `f` to an `Ok` value. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::map"]
def Result.map {T E U F : Type _} (inst : core.ops.function.FnOnce F T U)
    (r : core.result.Result T E) (f : F) : Result (core.result.Result U E) :=
  match r with
  | .Ok x => do
    let y ← inst.call_once f x
    ok (.Ok y)
  | .Err e => ok (.Err e)

/-- `usize::try_from(u64)` (`core/src/convert/num.rs`): `Ok` if the value fits in `usize`. -/
@[rust_fun "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u64, core::num::error::TryFromIntError>}::try_from"]
def TryFromU64Usize.try_from (x : U64) :
    Result (core.result.Result Usize core.num.error.TryFromIntError) :=
  core.num.tryFromUScalar .Usize x

/-- The `FnOnce` implementation of the function item `u64::from_be_bytes`
(`core/src/num/uint_macros.rs`): calls it. -/
@[rust_fun "core::num::{u64}::{core::ops::function::FnOnce<@, ([u8; 8]), u64>}::call_once"]
def FromBeBytesU64.call_once (_f : Array U8 8#usize → U64) (bytes : Array U8 8#usize) :
    Result U64 :=
  ok (core.num.U64.from_be_bytes bytes)

/-- `alloc::sync::Arc<T>` (`alloc/src/sync.rs`): a shared, immutable value, modeled by the value.
Sharing and the reference count are not modeled: no extracted code observes them. -/
@[rust_type "alloc::sync::Arc"]
abbrev Arc (T : Type u) : Type u := T

/-- `Arc::new`: the value. -/
@[rust_fun "alloc::sync::{alloc::sync::Arc<@T>}::new"]
def Arc.new {T : Type _} (x : T) : Result (Arc T) := ok x

/-- `impl Deref for Arc<T>`: the value. -/
@[rust_fun "alloc::sync::{core::ops::deref::Deref<alloc::sync::Arc<@T>, @T>}::deref"]
def Arc.deref {T : Type _} (_A : Type _) (x : Arc T) : Result T := ok x

/-- `std::sync::OnceLock<T>` (`std/src/sync/once_lock.rs`): a cell that is written at most once,
modeled by the value it holds, if any. Writing through a shared reference is not modeled: a read
of an empty cell computes the value again. -/
@[rust_type "std::sync::once_lock::OnceLock"]
abbrev OnceLock (T : Type u) : Type u := Option T

/-- `impl<T> From<T> for OnceLock<T>`: a cell that holds the value. -/
@[rust_fun "std::sync::once_lock::{core::convert::From<std::sync::once_lock::OnceLock<@T>, @T>}::from"]
def OnceLock.from {T : Type _} (x : T) : Result (OnceLock T) := ok (some x)

/-- `OnceLock::get_or_init`: the value the cell holds; if it holds none, what `f` returns. `f`
is not called on a cell that holds a value. -/
@[rust_fun "std::sync::once_lock::{std::sync::once_lock::OnceLock<@T>}::get_or_init"]
def OnceLock.get_or_init {T F : Type _} (inst : core.ops.function.FnOnce F Unit T)
    (cell : OnceLock T) (f : F) : Result T :=
  match cell with
  | some x => ok x
  | none => inst.call_once f ()

end CommonwareModels
