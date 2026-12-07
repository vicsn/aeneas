//@ [!lean] skip
//@ [lean] subdir=IterSkipPeek
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `core::iter::zip`, `Iterator::skip`, `Iterator::peekable`,
//! `Peekable::peek` and `ExactSizeIterator::len` on slice iterators.
//!
//! The tests follow the examples of the documentation of `zip`
//! (<https://doc.rust-lang.org/std/iter/fn.zip.html>), `Iterator::skip`
//! (<https://doc.rust-lang.org/std/iter/trait.Iterator.html#method.skip>), `Peekable::peek`
//! (<https://doc.rust-lang.org/std/iter/struct.Peekable.html#method.peek>) and
//! `ExactSizeIterator::len` (<https://doc.rust-lang.org/std/iter/trait.ExactSizeIterator.html#method.len>),
//! on slices.
use core::iter::zip;

/// The first pair of `zip(xs, ys)`.
pub fn zip_first(xs: &[u8], ys: &[u8]) -> Option<(u8, u8)> {
    let mut it = zip(xs, ys);
    match it.next() {
        Some((x, y)) => Some((*x, *y)),
        None => None,
    }
}

/// The item after the `m` first items.
pub fn skip_first(xs: &[u8], m: usize) -> Option<u8> {
    let mut it = xs.iter().skip(m);
    match it.next() {
        Some(x) => Some(*x),
        None => None,
    }
}

/// The first item of a peekable iterator, through `next`.
pub fn peekable_next(xs: &[u8]) -> u8 {
    let mut it = xs.iter().peekable();
    match it.next() {
        Some(x) => *x,
        None => 0,
    }
}

/// The first item, as `peek` sees it.
pub fn first_or_zero(xs: &[u8]) -> u8 {
    let mut it = xs.iter().peekable();
    match it.peek() {
        Some(v) => **v,
        None => 0,
    }
}

/// The number of remaining items, before and after one call to `next`.
pub fn lens(xs: &[u8]) -> (usize, usize) {
    let mut it = xs.iter();
    let a = it.len();
    let _ = it.next();
    (a, it.len())
}

#[verify::test]
pub fn test_iter() {
    let mut bs = Vec::new();
    bs.push(1u8);
    bs.push(2);
    bs.push(3);
    let mut cs = Vec::new();
    cs.push(4u8);
    assert!(matches!(zip_first(&bs, &cs), Some((1, 4))));
    assert!(matches!(skip_first(&bs, 2), Some(3)));
    assert!(matches!(skip_first(&bs, 3), None));
    assert!(matches!(skip_first(&bs, 0), Some(1)));
    assert_eq!(peekable_next(&bs), 1);
    assert_eq!(first_or_zero(&bs), 1);
    assert_eq!(first_or_zero(&cs[1..]), 0);
    assert!(matches!(lens(&bs), (3, 2)));
}

#[cfg(test)]
mod tests {
    #[test]
    fn iter_skip_peek() {
        super::test_iter();
    }
}
