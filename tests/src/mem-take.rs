//@ [!lean] skip
//@ [lean] subdir=MemTake
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean model of `mem::take`.
//!
//! `take_two` and `Buffer::get_and_reset` are the examples of the documentation of `mem::take`
//! (<https://doc.rust-lang.org/std/mem/fn.take.html>), with vectors built by `push`.
//! `take_u32` and `take_field` take a scalar and a field of a `&mut` argument.

use std::mem;

/// The first example: take `[1, 2]`, leaving an empty vector.
pub fn take_two() -> (Vec<i32>, Vec<i32>) {
    let mut v: Vec<i32> = Vec::new();
    v.push(1);
    v.push(2);
    let old_v = mem::take(&mut v);
    (old_v, v)
}

#[verify::test]
pub fn test_take_two() {
    let (old_v, v) = take_two();
    assert!(old_v.len() == 2);
    assert!(old_v[0] == 1);
    assert!(old_v[1] == 2);
    assert!(v.is_empty());
}

pub struct Buffer<T> {
    pub buf: Vec<T>,
}

impl<T> Buffer<T> {
    /// The second example: return the buffer and leave it empty.
    pub fn get_and_reset(&mut self) -> Vec<T> {
        mem::take(&mut self.buf)
    }
}

pub fn get_and_reset_example() -> (Vec<i32>, Buffer<i32>) {
    let mut buf = Vec::new();
    buf.push(0);
    buf.push(1);
    let mut buffer = Buffer { buf };
    let old = buffer.get_and_reset();
    (old, buffer)
}

#[verify::test]
pub fn test_get_and_reset_example() {
    let (old, buffer) = get_and_reset_example();
    assert!(old.len() == 2);
    assert!(old[0] == 0);
    assert!(old[1] == 1);
    assert!(buffer.buf.len() == 0);
}

/// Take a scalar: its default is `0`.
pub fn take_u32(x: &mut u32) -> u32 {
    mem::take(x)
}

#[verify::test]
pub fn test_take_u32() {
    let mut x = 3;
    assert!(take_u32(&mut x) == 3);
    assert!(x == 0);
}

/// Take a field of a `&mut` argument.
pub fn take_field(b: &mut Buffer<u64>) -> Vec<u64> {
    mem::take(&mut b.buf)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mem_take() {
        test_take_two();
        test_get_and_reset_example();
        test_take_u32();
    }
}
