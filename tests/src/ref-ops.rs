//@ [!lean] skip
//@ [lean] subdir=RefOps
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of the arithmetic and bitwise operators with operands taken by
//! reference, such as `BitXorAssign<&u8> for u8`
//! (<https://doc.rust-lang.org/std/ops/trait.BitXorAssign.html>).

pub fn xor_assign_ref(x: &mut u8, y: &u8) {
    *x ^= y;
}

pub fn add_assign_ref(x: &mut u32, y: &u32) {
    *x += y;
}

pub fn sub_assign_ref(x: &mut i64, y: &i64) {
    *x -= y;
}

pub fn mul_ref_ref(x: &u16, y: &u16) -> u16 {
    x * y
}

pub fn div_val_ref(x: usize, y: &usize) -> usize {
    x / y
}

pub fn rem_ref_val(x: &i32, y: i32) -> i32 {
    x % y
}

pub fn and_or_ref(x: &u64, y: &u64, z: &u64) -> u64 {
    (x & y) | z
}

#[verify::test]
pub fn test_ref_ops() {
    let mut x = 0b1100u8;
    xor_assign_ref(&mut x, &0b1010);
    assert_eq!(x, 0b0110);
    let mut y = 40u32;
    add_assign_ref(&mut y, &2);
    assert_eq!(y, 42);
    let mut z = -1i64;
    sub_assign_ref(&mut z, &1);
    assert_eq!(z, -2);
    assert_eq!(mul_ref_ref(&6, &7), 42);
    assert_eq!(div_val_ref(42, &5), 8);
    assert_eq!(rem_ref_val(&-7, 3), -1);
    assert_eq!(and_or_ref(&0b1100, &0b1010, &1), 0b1001);
}

#[cfg(test)]
mod tests {
    #[test]
    fn ref_ops() {
        super::test_ref_ops();
    }
}
