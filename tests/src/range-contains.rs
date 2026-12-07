//@ [!lean] skip
//@ [lean] subdir=RangeContains
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `contains` on the ranges, of `core::ops::Bound` and of the
//! `RangeBounds` implementations of the ranges.
//!
//! The tests are the examples of the documentation of `Range::contains`
//! (<https://doc.rust-lang.org/std/ops/struct.Range.html#method.contains>), `RangeFrom::contains`,
//! `RangeTo::contains`, `RangeInclusive::contains`, `RangeBounds::start_bound`
//! (<https://doc.rust-lang.org/std/ops/trait.RangeBounds.html#tymethod.start_bound>) and
//! `RangeBounds::end_bound`, without the floating-point ones.
use core::ops::{Bound, Range, RangeBounds, RangeFrom, RangeFull, RangeInclusive, RangeTo};

pub fn range_contains(r: &Range<u64>, x: u64) -> bool {
    r.contains(&x)
}

pub fn in_range(i: usize, a: usize, b: usize) -> bool {
    (a..b).contains(&i)
}

#[verify::test]
pub fn test_range_contains() {
    assert!(!range_contains(&(3..5), 2));
    assert!(range_contains(&(3..5), 3));
    assert!(range_contains(&(3..5), 4));
    assert!(!range_contains(&(3..5), 5));
    assert!(!range_contains(&(3..3), 3));
    assert!(!range_contains(&(3..2), 3));
    assert!(in_range(1, 0, 2));
}

pub fn range_inclusive_contains(x: i32) -> bool {
    (3..=5).contains(&x)
}

pub fn range_inclusive_contains_gen(r: &RangeInclusive<u8>, x: u8) -> bool {
    r.contains(&x)
}

#[verify::test]
pub fn test_range_inclusive_contains() {
    assert!(!range_inclusive_contains(2));
    assert!(range_inclusive_contains(3));
    assert!(range_inclusive_contains(4));
    assert!(range_inclusive_contains(5));
    assert!(!range_inclusive_contains(6));
    assert!(range_inclusive_contains_gen(&(3..=3), 3));
    assert!(!range_inclusive_contains_gen(&(3..=2), 3));
}

pub fn range_from_contains(r: &RangeFrom<u32>, x: u32) -> bool {
    r.contains(&x)
}

pub fn range_to_contains(r: &RangeTo<i32>, x: i32) -> bool {
    r.contains(&x)
}

#[verify::test]
pub fn test_range_from_to_contains() {
    assert!(!range_from_contains(&(3..), 2));
    assert!(range_from_contains(&(3..), 3));
    assert!(range_from_contains(&(3..), 1_000_000_000));
    assert!(range_to_contains(&(..5), -1_000_000_000));
    assert!(range_to_contains(&(..5), 4));
    assert!(!range_to_contains(&(..5), 5));
}

/// `0` for `Unbounded`, `1 + x` for `Included(x)`, `100 + x` for `Excluded(x)`.
pub fn bound_code(b: Bound<&u32>) -> u32 {
    match b {
        Bound::Unbounded => 0,
        Bound::Included(x) => 1 + *x,
        Bound::Excluded(x) => 100 + *x,
    }
}

pub fn range_start(r: &Range<u32>) -> u32 {
    bound_code(r.start_bound())
}

pub fn range_end(r: &Range<u32>) -> u32 {
    bound_code(r.end_bound())
}

pub fn range_to_start(r: &RangeTo<u32>) -> u32 {
    bound_code(r.start_bound())
}

pub fn range_from_end(r: &RangeFrom<u32>) -> u32 {
    bound_code(r.end_bound())
}

pub fn range_full_end(r: &RangeFull) -> u32 {
    bound_code(RangeBounds::<u32>::end_bound(r))
}

pub fn range_inclusive_end(r: &RangeInclusive<u32>) -> u32 {
    bound_code(r.end_bound())
}

/// A generic function: the start bound of any range.
pub fn start_code<R: RangeBounds<u32>>(r: &R) -> u32 {
    bound_code(r.start_bound())
}

pub fn cloned_end(r: &Range<u32>) -> Bound<u32> {
    r.end_bound().cloned()
}

#[verify::test]
pub fn test_bounds() {
    assert_eq!(range_to_start(&(..10)), 0);
    assert_eq!(range_start(&(3..10)), 4);
    assert_eq!(range_from_end(&(3..)), 0);
    assert_eq!(range_end(&(3..10)), 110);
    assert_eq!(range_full_end(&(..)), 0);
    assert_eq!(range_inclusive_end(&(3..=7)), 8);
    assert_eq!(start_code(&(5..7)), 6);
    assert_eq!(start_code(&(..7)), 0);
    assert!(matches!(cloned_end(&(3..10)), Bound::Excluded(10)));
}

#[cfg(test)]
mod tests {
    #[test]
    fn range_contains() {
        super::test_range_contains();
        super::test_range_inclusive_contains();
        super::test_range_from_to_contains();
        super::test_bounds();
    }
}
