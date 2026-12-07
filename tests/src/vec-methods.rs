//@ [!lean] skip
//@ [lean] subdir=VecMethods
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `Vec` methods (`Vec::is_empty`, `Vec::truncate`).
//!
//! `new_is_empty` and `pushed_is_empty` are the examples of the documentation of
//! `Vec::is_empty` (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.is_empty>).
//! `test_truncate_five` and `truncate_three` are the examples of the documentation of
//! `Vec::truncate` (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.truncate>).

pub fn new_is_empty() -> bool {
    let v: Vec<i32> = Vec::new();
    v.is_empty()
}

#[verify::test]
pub fn test_new_is_empty() {
    assert!(new_is_empty());
}

pub fn pushed_is_empty() -> bool {
    let mut v = Vec::new();
    v.push(1);
    v.is_empty()
}

#[verify::test]
pub fn test_pushed_is_empty() {
    assert!(!pushed_is_empty());
}

/// `is_empty` guarding an index: the first element, or `default` for an empty vector.
pub fn first_or(v: &Vec<u32>, default: u32) -> u32 {
    if v.is_empty() {
        default
    } else {
        v[0]
    }
}

#[verify::test]
pub fn test_first_or() {
    let mut v = Vec::new();
    assert_eq!(first_or(&v, 7), 7);
    v.push(3);
    assert_eq!(first_or(&v, 7), 3);
}

/// `truncate` on any vector.
pub fn truncate_vec(mut v: Vec<i32>, len: usize) -> Vec<i32> {
    v.truncate(len);
    v
}

#[verify::test]
pub fn test_truncate_five() {
    // Truncating a five element vector to two elements.
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    v.push(3);
    v.push(4);
    v.push(5);
    let v = truncate_vec(v, 2);
    assert_eq!(v.len(), 2);
    assert_eq!(v[0], 1);
    assert_eq!(v[1], 2);
}

/// Truncating `[1, 2, 3]` to `len` elements.
pub fn truncate_three(len: usize) -> Vec<i32> {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    v.push(3);
    v.truncate(len);
    v
}

#[verify::test]
pub fn test_truncate_three() {
    // No truncation occurs when `len` is at least the length.
    let v = truncate_three(8);
    assert_eq!(v.len(), 3);
    assert_eq!(v[0], 1);
    assert_eq!(v[2], 3);
    // Truncating to `0` clears the vector.
    assert!(truncate_three(0).is_empty());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vec_methods() {
        test_new_is_empty();
        test_pushed_is_empty();
        test_first_or();
        test_truncate_five();
        test_truncate_three();
    }
}
