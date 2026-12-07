//@ [!lean] skip
//@ [lean] subdir=SliceMethods
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of slice methods (`slice::first`, `slice::split_first`,
//! `slice::split_last`).
//!
//! `test_first` runs the examples of the documentation of `slice::first`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.first>).
//! `test_split_first` runs the examples of the documentation of `slice::split_first`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.split_first>).
//! `test_split_last` runs the examples of the documentation of `slice::split_last`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.split_last>).

pub fn first_of(s: &[i32]) -> Option<i32> {
    match s.first() {
        Some(x) => Some(*x),
        None => None,
    }
}

#[verify::test]
pub fn test_first() {
    let v = [10, 40, 30];
    assert!(matches!(first_of(&v), Some(10)));
    let w: &[i32] = &[];
    assert!(first_of(w).is_none());
}

/// `first` guarding a slice: the first element, or `default` for an empty slice.
pub fn first_or(s: &[u32], default: u32) -> u32 {
    match s.first() {
        Some(x) => *x,
        None => default,
    }
}

#[verify::test]
pub fn test_first_or() {
    assert!(first_or(&[], 7) == 7);
    assert!(first_or(&[3, 4], 7) == 3);
}

/// The first element and the length of the rest.
pub fn split_first_parts(s: &[i32]) -> Option<(i32, usize)> {
    match s.split_first() {
        Some((first, rest)) => Some((*first, rest.len())),
        None => None,
    }
}

#[verify::test]
pub fn test_split_first() {
    let x = [0, 1, 2];
    assert!(matches!(split_first_parts(&x), Some((0, 2))));
    let none: &[i32] = &[];
    assert!(split_first_parts(none).is_none());
}

/// The first element plus the length of the rest, or `0` for an empty slice.
pub fn split_first_sum(v: &[u64]) -> u64 {
    if let Some((f, rest)) = v.split_first() {
        *f + rest.len() as u64
    } else {
        0
    }
}

#[verify::test]
pub fn test_split_first_sum() {
    assert!(split_first_sum(&[]) == 0);
    assert!(split_first_sum(&[5, 6, 7]) == 7);
}

/// The last element and the length of the rest.
pub fn split_last_parts(s: &[i32]) -> Option<(i32, usize)> {
    match s.split_last() {
        Some((last, rest)) => Some((*last, rest.len())),
        None => None,
    }
}

#[verify::test]
pub fn test_split_last() {
    let x = [0, 1, 2];
    assert!(matches!(split_last_parts(&x), Some((2, 2))));
    let none: &[i32] = &[];
    assert!(split_last_parts(none).is_none());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slice_methods() {
        test_first();
        test_first_or();
        test_split_first();
        test_split_first_sum();
        test_split_last();
    }
}
