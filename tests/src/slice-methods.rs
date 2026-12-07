//@ [!lean] skip
//@ [lean] subdir=SliceMethods
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of slice methods (`slice::first`, `slice::split_first`,
//! `slice::split_last`, `slice::copy_within`, `slice::binary_search_by`,
//! `slice::binary_search`, `slice::partition_point`).
//!
//! `test_first` runs the examples of the documentation of `slice::first`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.first>).
//! `test_split_first` runs the examples of the documentation of `slice::split_first`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.split_first>).
//! `test_split_last` runs the examples of the documentation of `slice::split_last`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.split_last>).
//! `test_copy_within` runs the example of the documentation of `slice::copy_within`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.copy_within>), with the bytes of
//! `b"Hello, World!"` written out.
//! `test_search_by` runs the examples of the documentation of `slice::binary_search_by`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.binary_search_by>).
//! `test_search` runs the examples of the documentation of `slice::binary_search`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.binary_search>).
//! `test_count_below` runs the examples of the documentation of `slice::partition_point`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.partition_point>), but the one
//! which inserts into a `Vec`.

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

/// `copy_within` on any slice, with a `Range`.
pub fn copy_within_range(s: &mut [u8], start: usize, end: usize, dest: usize) {
    s.copy_within(start..end, dest)
}

#[verify::test]
pub fn test_copy_within() {
    // b"Hello, World!"
    let mut bytes = [72u8, 101, 108, 108, 111, 44, 32, 87, 111, 114, 108, 100, 33];
    copy_within_range(&mut bytes, 1, 5, 8);
    // b"Hello, Wello!"
    assert!(bytes[0] == 72);
    assert!(bytes[7] == 87);
    assert!(bytes[8] == 101);
    assert!(bytes[9] == 108);
    assert!(bytes[10] == 108);
    assert!(bytes[11] == 111);
    assert!(bytes[12] == 33);
}

/// Moves the `data_len` bytes which follow a 4-byte header to the front, and drops the rest.
pub fn strip_header(mut restored: Vec<u8>, data_len: usize) -> Vec<u8> {
    restored.copy_within(4..4 + data_len, 0);
    restored.truncate(data_len);
    restored
}

#[verify::test]
pub fn test_strip_header() {
    let mut v = Vec::new();
    v.push(0);
    v.push(0);
    v.push(0);
    v.push(2);
    v.push(7);
    v.push(9);
    v.push(5);
    let v = strip_header(v, 2);
    assert!(v.len() == 2);
    assert!(v[0] == 7);
    assert!(v[1] == 9);
}

/// `binary_search_by` with the comparator of the documentation.
pub fn search_by(s: &[u32], seek: u32) -> Result<usize, usize> {
    s.binary_search_by(|probe| probe.cmp(&seek))
}

#[verify::test]
pub fn test_search_by() {
    let s = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    assert!(matches!(search_by(&s, 13), Ok(9)));
    assert!(matches!(search_by(&s, 4), Err(7)));
    assert!(matches!(search_by(&s, 100), Err(13)));
    assert!(match search_by(&s, 1) {
        Ok(i) => 1 <= i && i <= 4,
        Err(_) => false,
    });
    assert!(matches!(search_by(&[], 1), Err(0)));
}

pub fn search(s: &[u32], x: u32) -> Result<usize, usize> {
    s.binary_search(&x)
}

#[verify::test]
pub fn test_search() {
    let s = [0, 1, 1, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55];
    assert!(matches!(search(&s, 13), Ok(9)));
    assert!(matches!(search(&s, 4), Err(7)));
    assert!(matches!(search(&s, 100), Err(13)));
    assert!(match search(&s, 1) {
        Ok(i) => 1 <= i && i <= 4,
        Err(_) => false,
    });
}

/// The digest at the position `pos` of the sorted `positions`, if any.
pub fn digest_at(positions: &[u64], pos: u64, digests: &[u32]) -> Option<u32> {
    match positions.binary_search(&pos) {
        Ok(i) => Some(digests[i]),
        Err(_) => None,
    }
}

#[verify::test]
pub fn test_digest_at() {
    let positions = [2, 5, 9];
    let digests = [20, 50, 90];
    assert!(matches!(digest_at(&positions, 5, &digests), Some(50)));
    assert!(digest_at(&positions, 6, &digests).is_none());
}

/// The number of elements below `x` at the start of `s`.
pub fn count_below(s: &[u32], x: u32) -> usize {
    s.partition_point(|&y| y < x)
}

#[verify::test]
pub fn test_count_below() {
    let v = [1, 2, 3, 3, 5, 6, 7];
    assert!(count_below(&v, 5) == 4);
    let a = [2, 4, 8];
    assert!(count_below(&a, 100) == 3);
    assert!(count_below(&[], 100) == 0);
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
        test_copy_within();
        test_strip_header();
        test_search_by();
        test_search();
        test_digest_at();
        test_count_below();
    }
}
