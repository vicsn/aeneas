//@ [!lean] skip
//@ [lean] subdir=Failures
//@ aeneas-args=-filter-trait-methods
//! A trait method with a default body returning `impl Trait` built with closures: the declaration
//! of the method returns the associated type of the `impl Trait`, so the trait declaration does not
//! depend on the closures of the default body. The output does not build: the Lean model of
//! `Iterator` has no `filter` method.
pub trait Family {
    fn peaks(size: u64) -> impl Iterator<Item = (u64, u32)>;
    fn nodes_to_pin(p: u64) -> impl Iterator<Item = u64> {
        Self::peaks(p).filter(move |&(pos, _)| pos < p).map(|(pos, _)| pos)
    }
}

pub struct Overrides;

impl Family for Overrides {
    fn peaks(size: u64) -> impl Iterator<Item = (u64, u32)> {
        core::iter::once((size, 0))
    }
    fn nodes_to_pin(p: u64) -> impl Iterator<Item = u64> {
        core::iter::once(p)
    }
}

pub fn first<F: Family>(p: u64) -> Option<u64> {
    F::nodes_to_pin(p).next()
}
