//@ [lean] known-failure
//@ [lean] no-abort-on-error
//@ [lean] subdir=Failures
//@ [!lean] skip
//! Aeneas can not translate generic associated types: it reports an error,
//! ignores the associated type and the items which use it, and translates the
//! rest of the crate.

pub trait Chunk<D> {
    fn get(&self) -> Option<&D>;
}

pub struct Single<D>(D);

impl<D> Chunk<D> for Single<D> {
    fn get(&self) -> Option<&D> {
        Some(&self.0)
    }
}

pub trait Family {
    type Pending<D: Copy>: Chunk<D>;

    fn peaks(size: u64) -> u64;

    fn pending<D: Copy>(d: D) -> Self::Pending<D>;
}

pub struct Mmr;

impl Family for Mmr {
    type Pending<D: Copy> = Single<D>;

    fn peaks(size: u64) -> u64 {
        size
    }

    fn pending<D: Copy>(d: D) -> Single<D> {
        Single(d)
    }
}

pub fn uses_peaks<F: Family>(size: u64) -> u64 {
    F::peaks(size)
}

pub fn uses_pending<F: Family>(d: u64) -> F::Pending<u64> {
    F::pending(d)
}

pub fn mmr_peaks(size: u64) -> u64 {
    uses_peaks::<Mmr>(size)
}
