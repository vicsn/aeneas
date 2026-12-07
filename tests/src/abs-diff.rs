//@ [!lean] skip
//@ [lean] subdir=AbsDiff
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `abs_diff` on the integers.
//!
//! `test_abs_diff_u32` and `test_abs_diff_i32` are the examples of the documentation of
//! `u32::abs_diff` (<https://doc.rust-lang.org/std/primitive.u32.html#method.abs_diff>) and
//! `i32::abs_diff` (<https://doc.rust-lang.org/std/primitive.i32.html#method.abs_diff>).

pub fn abs_diff_u32(x: u32, y: u32) -> u32 {
    x.abs_diff(y)
}

#[verify::test]
pub fn test_abs_diff_u32() {
    assert_eq!(abs_diff_u32(100, 80), 20);
    assert_eq!(abs_diff_u32(100, 110), 10);
    assert_eq!(abs_diff_u32(7, 7), 0);
    assert_eq!(abs_diff_u32(0, u32::MAX), u32::MAX);
}

pub fn abs_diff_i32(x: i32, y: i32) -> u32 {
    x.abs_diff(y)
}

#[verify::test]
pub fn test_abs_diff_i32() {
    assert_eq!(abs_diff_i32(100, 80), 20);
    assert_eq!(abs_diff_i32(100, 110), 10);
    assert_eq!(abs_diff_i32(-100, 80), 180);
    assert_eq!(abs_diff_i32(-100, -120), 20);
    assert_eq!(abs_diff_i32(i32::MIN, i32::MAX), u32::MAX);
}

pub fn abs_diff_u8(x: u8, y: u8) -> u8 {
    x.abs_diff(y)
}

#[verify::test]
pub fn test_abs_diff_u8() {
    assert_eq!(abs_diff_u8(3, 250), 247);
    assert_eq!(abs_diff_u8(250, 3), 247);
}

pub fn abs_diff_i8(x: i8, y: i8) -> u8 {
    x.abs_diff(y)
}

#[verify::test]
pub fn test_abs_diff_i8() {
    assert_eq!(abs_diff_i8(i8::MAX, i8::MIN), u8::MAX);
    assert_eq!(abs_diff_i8(-1, 1), 2);
}

pub fn abs_diff_usize(x: usize, y: usize) -> usize {
    x.abs_diff(y)
}

#[verify::test]
pub fn test_abs_diff_usize() {
    assert_eq!(abs_diff_usize(5, 12), 7);
}

pub fn abs_diff_i64(x: i64, y: i64) -> u64 {
    x.abs_diff(y)
}

#[verify::test]
pub fn test_abs_diff_i64() {
    assert_eq!(abs_diff_i64(i64::MIN, 0), 9223372036854775808);
}

#[cfg(test)]
mod tests {
    #[test]
    fn abs_diff() {
        super::test_abs_diff_u32();
        super::test_abs_diff_i32();
        super::test_abs_diff_u8();
        super::test_abs_diff_i8();
        super::test_abs_diff_usize();
        super::test_abs_diff_i64();
    }
}
