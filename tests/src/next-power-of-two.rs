//@ [!lean] skip
//@ [lean] subdir=NextPowerOfTwo
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `next_power_of_two` and `checked_next_power_of_two`.
//!
//! The tests of `npot_u8` and `checked_npot_u8` are the examples of the documentation of
//! `u8::next_power_of_two` (<https://doc.rust-lang.org/std/primitive.u8.html#method.next_power_of_two>)
//! and `u8::checked_next_power_of_two`
//! (<https://doc.rust-lang.org/std/primitive.u8.html#method.checked_next_power_of_two>).

pub fn npot_u8(x: u8) -> u8 {
    x.next_power_of_two()
}

#[verify::test]
pub fn test_npot_u8() {
    assert_eq!(npot_u8(2), 2);
    assert_eq!(npot_u8(3), 4);
    assert_eq!(npot_u8(0), 1);
    assert_eq!(npot_u8(128), 128);
}

pub fn checked_npot_u8(x: u8) -> Option<u8> {
    x.checked_next_power_of_two()
}

#[verify::test]
pub fn test_checked_npot_u8() {
    assert!(matches!(checked_npot_u8(2), Some(2)));
    assert!(matches!(checked_npot_u8(3), Some(4)));
    assert!(matches!(checked_npot_u8(u8::MAX), None));
    assert!(matches!(checked_npot_u8(129), None));
}

pub fn npot_usize(x: usize) -> usize {
    x.next_power_of_two()
}

#[verify::test]
pub fn test_npot_usize() {
    assert_eq!(npot_usize(5), 8);
    assert_eq!(npot_usize(1), 1);
}

pub fn npot_u32(x: u32) -> u32 {
    x.next_power_of_two()
}

#[verify::test]
pub fn test_npot_u32() {
    assert_eq!(npot_u32(1000), 1024);
}

pub fn checked_npot_u64(x: u64) -> Option<u64> {
    x.checked_next_power_of_two()
}

#[verify::test]
pub fn test_checked_npot_u64() {
    assert!(matches!(checked_npot_u64(1 << 40), Some(0x100_0000_0000)));
    assert!(matches!(checked_npot_u64(u64::MAX), None));
}

#[cfg(test)]
mod tests {
    #[test]
    fn next_power_of_two() {
        super::test_npot_u8();
        super::test_checked_npot_u8();
        super::test_npot_usize();
        super::test_npot_u32();
        super::test_checked_npot_u64();
    }
}
