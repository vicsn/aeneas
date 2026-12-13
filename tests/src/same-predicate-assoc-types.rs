//@ [!lean] skip
//! Several clauses reach the same trait predicate, whose associated types are the same; and an
//! ADT uses the parameters of its clauses only through `PhantomData`.
use std::marker::PhantomData;

pub trait X {
    type Assoc;
    fn method(&self) -> Self::Assoc;
}
pub trait A: X {}
pub trait B: X {}

pub fn a<T: A>(x: T) -> T::Assoc {
    x.method()
}
pub fn b<T: B>(x: T) -> T::Assoc {
    x.method()
}
pub fn both<T: A + B + Copy>(x: T) -> (T::Assoc, T::Assoc) {
    (a(x), b(x))
}

pub trait Family {
    type Peaks;
}

pub struct Location<F: Family>(u64, PhantomData<F>);

pub trait Hasher<F: Family> {
    fn commit(&self, leaves: Location<F>) -> u64;
}

/// The `F: Family` clause and the clause of `H: Hasher<F>` both supply the associated types of
/// `F`: `Location<F>` must be the same type for both.
pub fn commit<F: Family, H: Hasher<F>>(hasher: &H, leaves: u64) -> u64 {
    hasher.commit(Location(leaves, PhantomData))
}
