//@ [!lean] skip
//! Regression test: a match on an enum which holds a shared borrow (`Bound<&K>`), before a second
//! match on the same value.
//!
//! The join after the first `match` generalizes `start` to a fresh symbolic value with a loan
//! projector, while a branch holds the shared loan of the expanded variant. The collapse of the
//! joined context could not match the two and failed with an internal error. The join now fails
//! recoverably, and the code after the `match` is duplicated in each branch.
use core::ops::{
    Bound::{Excluded, Included, Unbounded},
    RangeBounds,
};

pub fn contains_cyclic<K: Ord + ?Sized>(span: impl RangeBounds<K>, key: &K) -> bool {
    let start = span.start_bound();
    let end = span.end_bound();
    let after_start = match start {
        Included(start) => key >= start,
        Excluded(start) => key > start,
        Unbounded => true,
    };
    let before_end = match end {
        Included(end) => key <= end,
        Excluded(end) => key < end,
        Unbounded => true,
    };
    match (start, end) {
        (Included(start) | Excluded(start), Included(end) | Excluded(end)) if start >= end => {
            after_start || before_end
        }
        _ => after_start && before_end,
    }
}

pub fn contains_cyclic_range(start: u64, end: u64, key: u64) -> bool {
    contains_cyclic(start..end, &key)
}
