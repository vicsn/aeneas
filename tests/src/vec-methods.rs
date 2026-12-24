//@ [!lean] skip
//@ [lean] subdir=VecMethods
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `Vec` methods (`Vec::is_empty`, `Vec::truncate`,
//! `Vec::split_off`, `Vec::pop`, `Vec::remove`, `Default for Vec`).
//!
//! `new_is_empty` and `pushed_is_empty` are the examples of the documentation of
//! `Vec::is_empty` (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.is_empty>).
//! `test_truncate_five` and `truncate_three` are the examples of the documentation of
//! `Vec::truncate` (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.truncate>).
//! `split_off_example` is the example of the documentation of `Vec::split_off`
//! (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.split_off>).
//! `pop_example` and `remove_example` are the examples of the documentation of `Vec::pop`
//! (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.pop>) and `Vec::remove`
//! (<https://doc.rust-lang.org/std/vec/struct.Vec.html#method.remove>), with `push` in place of
//! `vec!`.
//! The documentation of `Default for Vec` has no example: `default_vec`, `default_generic_vec`
//! and `default_buffer` call it directly, through a generic function and through `derive`.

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

pub fn split_off_example() -> (Vec<char>, Vec<char>) {
    let mut vec = Vec::new();
    vec.push('a');
    vec.push('b');
    vec.push('c');
    let vec2 = vec.split_off(1);
    (vec, vec2)
}

#[verify::test]
pub fn test_split_off_example() {
    let (vec, vec2) = split_off_example();
    assert!(vec.len() == 1);
    assert!(vec[0] == 'a');
    assert!(vec2.len() == 2);
    assert!(vec2[0] == 'b');
    assert!(vec2[1] == 'c');
}

/// `split_off` at the ends: at `0` it moves every element, at `len` it moves none.
pub fn split_off_at(v: &mut Vec<u32>, at: usize) -> Vec<u32> {
    v.split_off(at)
}

#[verify::test]
pub fn test_split_off_at() {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    let w = split_off_at(&mut v, 2);
    assert!(w.is_empty());
    assert!(v.len() == 2);
    let w = split_off_at(&mut v, 0);
    assert!(v.is_empty());
    assert!(w.len() == 2);
    assert!(w[0] == 1);
    assert!(w[1] == 2);
}

pub fn default_vec() -> Vec<u32> {
    Vec::default()
}

pub fn default_generic<T: Default>() -> T {
    T::default()
}

pub fn default_generic_vec() -> Vec<u32> {
    default_generic()
}

#[derive(Default)]
pub struct Buffer {
    pub data: Vec<u32>,
    pub count: u32,
}

pub fn default_buffer() -> Buffer {
    Buffer::default()
}

#[verify::test]
pub fn test_default_vec() {
    assert!(default_vec().is_empty());
    assert!(default_generic_vec().is_empty());
    let b = default_buffer();
    assert!(b.data.is_empty());
    assert!(b.count == 0);
}

/// The first example of the documentation of `Vec::resize`, with `u32`s: grow `[1]` to 3.
pub fn resize_grow_example() -> Vec<u32> {
    let mut v = Vec::new();
    v.push(1);
    v.resize(3, 2);
    v
}

/// The second example, with three elements: shrink `[1, 2, 3]` to 2.
pub fn resize_shrink_example() -> Vec<u32> {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    v.push(3);
    v.resize(2, 0);
    v
}

#[verify::test]
pub fn test_resize_examples() {
    let v = resize_grow_example();
    assert!(v.len() == 3);
    assert!(v[0] == 1);
    assert!(v[1] == 2);
    assert!(v[2] == 2);
    let w = resize_shrink_example();
    assert!(w.len() == 2);
    assert!(w[1] == 2);
}

/// Append `count` zeros.
pub fn put_zeros(v: &mut Vec<u8>, count: usize) {
    let len = v.len() + count;
    v.resize(len, 0);
}

/// Keep the first `len` elements, `len` at most the length.
pub fn shrink_to(v: &mut Vec<u8>, len: usize) {
    v.resize(len, 0);
}

pub fn pop_example() -> (Option<i32>, Vec<i32>) {
    let mut vec = Vec::new();
    vec.push(1);
    vec.push(2);
    vec.push(3);
    let last = vec.pop();
    (last, vec)
}

#[verify::test]
pub fn test_pop_example() {
    let (last, vec) = pop_example();
    assert!(matches!(last, Some(3)));
    assert!(vec.len() == 2);
    assert!(vec[0] == 1);
    assert!(vec[1] == 2);
}

/// `pop` on an empty vector: `None`, and the vector stays empty.
pub fn pop_empty() -> (Option<i32>, Vec<i32>) {
    let mut vec = Vec::new();
    let last = vec.pop();
    (last, vec)
}

#[verify::test]
pub fn test_pop_empty() {
    let (last, vec) = pop_empty();
    assert!(last.is_none());
    assert!(vec.is_empty());
}

/// `pop` then `push` of the popped element: the vector does not change.
pub fn pop_push(v: &mut Vec<u32>) {
    if let Some(x) = v.pop() {
        v.push(x)
    }
}

#[verify::test]
pub fn test_pop_push() {
    let mut v = Vec::new();
    pop_push(&mut v);
    assert!(v.is_empty());
    v.push(3);
    v.push(4);
    pop_push(&mut v);
    assert!(v.len() == 2);
    assert!(v[0] == 3);
    assert!(v[1] == 4);
}

/// `pop` in a loop, until the vector is empty: the elements of `v`, last to first.
pub fn pop_all(v: &mut Vec<u32>) -> Vec<u32> {
    let mut out = Vec::new();
    while let Some(x) = v.pop() {
        out.push(x);
    }
    out
}

#[verify::test]
pub fn test_pop_all() {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    v.push(3);
    let out = pop_all(&mut v);
    assert!(v.is_empty());
    assert!(out.len() == 3);
    assert!(out[0] == 3);
    assert!(out[1] == 2);
    assert!(out[2] == 1);
}

pub fn remove_example() -> (char, Vec<char>) {
    let mut v = Vec::new();
    v.push('a');
    v.push('b');
    v.push('c');
    let removed = v.remove(1);
    (removed, v)
}

#[verify::test]
pub fn test_remove_example() {
    let (removed, v) = remove_example();
    assert!(removed == 'b');
    assert!(v.len() == 2);
    assert!(v[0] == 'a');
    assert!(v[1] == 'c');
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
        test_split_off_example();
        test_split_off_at();
        test_default_vec();
        test_resize_examples();
        test_pop_example();
        test_pop_empty();
        test_pop_push();
        test_pop_all();
        test_remove_example();
    }
}
