//! Implementations of `Drop`: those in `pure` have no effect but on the dropped value, and those in `kept` may
//! have one, or are too complex for the verification. The tests check the verdict of each type.

use std::mem::MaybeUninit;

/// The drops that are verified.
pub mod pure {
    use super::*;

    /// Wipes its bytes in a loop.
    pub struct Array(pub [u8; 32]);
    impl Drop for Array {
        fn drop(&mut self) {
            for byte in self.0.iter_mut() {
                *byte = 0;
            }
        }
    }

    pub trait Wipe {
        fn wipe(&mut self);
    }
    impl Wipe for u32 {
        fn wipe(&mut self) {
            *self = 0;
        }
    }
    impl<W: Wipe, const N: usize> Wipe for [W; N] {
        fn wipe(&mut self) {
            for element in self.iter_mut() {
                element.wipe();
            }
        }
    }

    /// Calls the methods of traits, which its type selects.
    pub struct Nested(pub [[u32; 3]; 2], pub u32);
    impl Drop for Nested {
        fn drop(&mut self) {
            self.0.wipe();
            if self.1 > 3 {
                self.1.wipe();
            }
        }
    }

    struct WipeBytes<T>(*mut T);
    impl<T> Drop for WipeBytes<T> {
        fn drop(&mut self) {
            // SAFETY: the pointer is to a value of type T.
            let bytes = unsafe {
                std::slice::from_raw_parts_mut(self.0.cast::<MaybeUninit<u8>>(), size_of::<T>())
            };
            for byte in bytes.iter_mut() {
                *byte = MaybeUninit::zeroed();
            }
        }
    }

    /// Drops a value of its parameter, and wipes it.
    pub struct Secret<T>(pub MaybeUninit<T>);
    impl<T> Drop for Secret<T> {
        fn drop(&mut self) {
            let guard = WipeBytes(self.0.as_mut_ptr());
            // SAFETY: the value is initialized, and nothing uses it afterwards.
            unsafe { guard.0.drop_in_place() };
        }
    }

    /// Only reads what it borrows.
    pub struct Reads<'a>(pub &'a u32, pub u32);
    impl Drop for Reads<'_> {
        fn drop(&mut self) {
            self.1 = *self.0;
        }
    }
}

/// The drops that are not verified.
pub mod kept {
    use std::cell::{Cell, UnsafeCell};
    use std::mem::ManuallyDrop;
    use std::sync::atomic::{AtomicU32, Ordering};

    macro_rules! drops {
        ($($(#[$doc:meta])* $name:ident [$($generics:tt)*] ($($field:ty),*) |$self:ident| $body:block)*) => {
            $($(#[$doc])* pub struct $name<$($generics)*>($(pub $field),*);
            impl<$($generics)*> Drop for $name<$($generics)*> {
                fn drop(&mut $self) $body
            })*
        };
    }

    pub struct Hidden;
    impl Drop for Hidden {
        fn drop(&mut self) {
            panic!()
        }
    }
    fn drop_inner<T>(value: ManuallyDrop<T>) {
        let _value = ManuallyDrop::into_inner(value);
    }

    union View<'a> {
        real: *const Option<&'a mut ()>,
        other: *const Option<bool>,
    }

    #[repr(transparent)]
    struct Holder<'a>(std::slice::IterMut<'a, u8>);

    pub union Overlap {
        pub pointer: *mut u8,
        pub bits: usize,
    }

    static COUNT: AtomicU32 = AtomicU32::new(0);

    fn first(a: &mut u32) -> *mut u32 {
        a
    }

    drops! {
        WritesBorrow['a](&'a mut u32) |self| { *self.0 = 0; }
        /// The slice may be empty, or not.
        WritesBorrowedSlice['a](&'a mut [u32]) |self| {
            for x in self.0.iter_mut() { *x = 0; }
        }
        WritesNested['a]((u32, Option<&'a mut u32>)) |self| {
            if let Some(x) = &mut self.0.1 { **x = 1; }
        }
        /// The pointer that it writes through is that of a variable, or the borrowed one.
        WritesEither['a](&'a mut u32, bool) |self| {
            let mut own = 0;
            let target = if self.1 { &mut own } else { &mut *self.0 };
            *target = 1;
        }
        WritesThroughVariable['a](&'a mut u32) |self| {
            let mut own = 0;
            let mut target = first(&mut own);
            let pointer = &mut target;
            *pointer = first(self.0);
            // SAFETY: the pointer is to the borrowed value.
            unsafe { *target = 1; }
        }
        WritesCell['a](&'a Cell<u32>) |self| { self.0.set(1); }
        WritesStatic[](u32) |self| { COUNT.store(self.0, Ordering::Relaxed); }
        Panics[](u32) |self| { if self.0 == 3 { panic!() } }
        Overflows[](u32) |self| { self.0 += 1; }
        Divides[](u32) |self| { self.0 = 3 / self.0; }
        Indexes[]([u32; 4], usize) |self| { self.0[self.1] = 0; }
        Loops[](bool) |self| { while self.0 {} }
        /// Takes no element in some iterations.
        LoopsSometimes[]([u32; 4]) |self| {
            let mut elements = self.0.iter_mut();
            loop {
                if let Some(x) = elements.next() {
                    if *x == 3 { return; }
                }
            }
        }
        /// Starts over in each iteration.
        LoopsAgain[]([u32; 4]) |self| {
            loop {
                let mut elements = self.0.iter_mut();
                if elements.next().is_none() { return; }
            }
        }
        /// Looks at the same element in each iteration.
        LoopsOnStale[]([u32; 4]) |self| {
            let mut elements = self.0.iter_mut();
            let first = elements.next();
            loop {
                if first.is_none() { return; }
                if let None = first { return; }
            }
        }
        /// The drop of the parameter may write its value, which is elsewhere.
        DropsBorrowed[T](*mut T) |self| {
            // SAFETY: the pointer is to a value that nothing else drops.
            unsafe { std::ptr::drop_in_place(self.0) }
        }
        /// The field without a pointer is where the other field has one.
        WritesUnion[](Overlap, bool) |self| {
            let mut own = 0u8;
            let mut pointer = &raw mut own;
            let target = if self.1 { (&raw mut self.0.bits).cast::<*mut u8>() } else { &raw mut pointer };
            // SAFETY: both hold a pointer.
            unsafe { **target = 1; }
        }
        /// The first write makes the variable point to the borrowed value.
        WritesThroughEither['a](&'a mut u8, bool, &'a mut u8) |self| {
            let mut own = 0u8;
            let mut x = &mut own;
            let mut y = &mut *self.2;
            let either = if self.1 { &mut x } else { &mut y };
            *either = &mut *self.0;
            *x = 1;
        }
        /// The branch leaves a pointer to a variable which holds the borrowed pointer afterwards.
        WritesAfterBranch[](*mut u8, bool) |self| {
            let (mut a, mut b) = (0u8, 0u8);
            let y = UnsafeCell::new(&raw mut b);
            let (x, pointer);
            if self.1 {
                x = UnsafeCell::new(&raw mut a);
                pointer = x.get();
            } else {
                x = UnsafeCell::new(self.0);
                pointer = y.get();
            }
            // SAFETY: the pointers are to variables that hold valid pointers.
            unsafe {
                *x.get() = self.0;
                **pointer = 1;
            }
        }
        /// The drop of the parameter may change the pointer.
        DropsPointer[T](std::marker::PhantomData<T>) |self| {
            let mut own = 0u8;
            let mut pointer = &raw mut own;
            // SAFETY: none, this needs a T that is transparent over a pointer.
            unsafe {
                std::ptr::drop_in_place((&raw mut pointer).cast::<T>());
                *pointer = 1;
            }
        }
        /// Writes an element where the iterator returned none.
        LoopsOnForged[]([(); 0]) |self| {
            let mut elements = self.0.iter_mut();
            loop {
                let mut next = elements.next();
                // SAFETY: a borrow of a value without a size is any address that is aligned.
                unsafe { *(&raw mut next).cast::<usize>() = 1; }
                if let None = next { return; }
            }
        }
        /// Replaces the iterator over its variable, through a wrapper.
        WritesForgedIterator['a](&'a mut [u8]) |self| {
            let mut own = [0u8];
            let mut elements = own.iter_mut();
            // SAFETY: the wrapper is transparent.
            unsafe {
                let holder = (&raw mut elements).cast::<Holder<'_>>();
                let inner = &raw mut (*holder).0;
                *inner = self.0.iter_mut();
            }
            if let Some(x) = elements.next() { *x = 1; }
        }
        /// Matches what the iterator returned as another type, for which none is something.
        LoopsOnCast[]([(); 0]) |self| {
            let mut elements = self.0.iter_mut();
            loop {
                let next = elements.next();
                let cast = (&raw const next).cast::<Option<bool>>();
                // SAFETY: the bytes of a null pointer are those of a boolean.
                if let None = unsafe { *cast } { return; }
            }
        }
        LoopsOnUnion[]([(); 0]) |self| {
            let mut elements = self.0.iter_mut();
            loop {
                let next = elements.next();
                // SAFETY: as above.
                if let None = unsafe { *View { real: &raw const next }.other } { return; }
            }
        }
        /// The branches leave different values in a borrowed variable.
        BorrowsBranches['a](&'a mut u32, bool) |self| {
            let mut own = 0;
            let mut target = &raw mut own;
            let pointer = &raw mut target;
            // SAFETY: the pointers are valid.
            unsafe {
                if self.1 { *pointer = &raw mut *self.0; }
                **pointer = 1;
            }
        }
        /// Only a generic function drops the value, so nothing names the implementation of its drop.
        DropsHidden[](Option<ManuallyDrop<Hidden>>) |self| {
            if let Some(value) = self.0.take() { drop_inner(value) }
        }
        /// Takes the first element of a copy of the iterator in each iteration.
        LoopsOnCopy[]([(); 1]) |self| {
            let elements = self.0.iter_mut();
            loop {
                // SAFETY: only one of the copies is used at a time.
                let mut copy = unsafe { std::ptr::read(&elements) };
                if let None = copy.next() { return; }
            }
        }
        Recurses[](u32) |self| { #[allow(unconditional_recursion)] fn f(x: u32) { f(x) } f(self.0); }
        Prints[](u32) |self| { println!("{}", self.0); }
        CallsPointer[](fn()) |self| { (self.0)(); }
        DropsAnother['a](Option<WritesBorrow<'a>>) |self| { self.0 = None; }
        DropsObject[](Option<Box<dyn std::any::Any>>) |self| { self.0 = None; }
        /// Its slice is longer than the value.
        TooLong[](u32) |self| {
            // SAFETY: none, this is undefined behavior.
            let bytes = unsafe {
                std::slice::from_raw_parts_mut((&raw mut self.0).cast::<u8>(), size_of::<u64>())
            };
            for byte in bytes.iter_mut() { *byte = 0; }
        }
    }

    pub struct CallsParameter<W: super::pure::Wipe>(pub W);
    impl<W: super::pure::Wipe> Drop for CallsParameter<W> {
        fn drop(&mut self) {
            self.0.wipe();
        }
    }
}

/// Uses of `Secret` with types whose drops may have effects or not.
pub mod uses {
    use super::{kept::WritesBorrow, pure::*};

    pub struct Wrap<T>(pub Secret<T>);

    pub fn safe(_: &Secret<([u8; 32], Array)>, _: &Wrap<Option<Array>>) {}
    pub fn direct(_: &Secret<Option<WritesBorrow<'_>>>) {}
    fn generic<T>(value: T) {
        let _secret = Secret(std::mem::MaybeUninit::new(value));
    }
    pub fn safe_through_function(value: Array) {
        generic(Some(value));
    }
    pub fn through_function(value: std::mem::ManuallyDrop<WritesBorrow<'_>>) {
        generic(std::mem::ManuallyDrop::into_inner(value));
    }

    pub trait Method: Sized {
        fn method<T>(&self, value: T);
        fn provided(self) {
            generic(self);
        }
    }
    impl Method for u8 {
        fn method<T>(&self, value: T) {
            generic(value);
        }
    }
    impl Method for WritesBorrow<'_> {
        fn method<T>(&self, _: T) {}
    }
    pub fn through_method(value: std::mem::ManuallyDrop<WritesBorrow<'_>>) {
        0u8.method(std::mem::ManuallyDrop::into_inner(value));
    }
    pub fn through_provided_method(value: std::mem::ManuallyDrop<WritesBorrow<'_>>) {
        std::mem::ManuallyDrop::into_inner(value).provided();
    }
    fn clause<M: Method>(value: M) {
        value.provided();
    }
    pub fn through_clause(value: std::mem::ManuallyDrop<WritesBorrow<'_>>) {
        clause(std::mem::ManuallyDrop::into_inner(value));
    }

    pub struct Constant<T>(std::marker::PhantomData<T>);
    impl<T> Constant<T> {
        const FUNCTION: fn(T) = generic::<T>;
    }
    pub trait Constants {
        const FUNCTION: fn(Self);
    }
    impl<T> Constants for Option<T> {
        const FUNCTION: fn(Self) = generic::<Self>;
    }
    pub fn through_constant(value: std::mem::ManuallyDrop<WritesBorrow<'_>>) {
        Constant::FUNCTION(std::mem::ManuallyDrop::into_inner(value));
    }
    pub fn through_trait_constant(value: std::mem::ManuallyDrop<WritesBorrow<'_>>) {
        Constants::FUNCTION(Some(std::mem::ManuallyDrop::into_inner(value)));
    }
    pub trait Provided<T> {
        fn consume(value: T) {
            generic(value);
        }
    }
    impl Provided<fn()> for u8 {}
    /// A function pointer has no drop, but the check knows nothing of its type.
    pub fn through_provided_pointer(value: fn()) {
        u8::consume(value);
    }

    pub struct Cycle(pub Secret<Option<Box<Cycle>>>);
    pub fn cyclic(_: &Cycle) {}
    /// Only the field of `Wrap` has the type.
    pub fn hidden(_: &Wrap<WritesBorrow<'_>>) {}
}
