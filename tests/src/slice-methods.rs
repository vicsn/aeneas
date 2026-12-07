//@ [!lean] skip
//@ [lean] subdir=SliceMethods
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of slice methods (`slice::first`).
//!
//! `test_first` runs the examples of the documentation of `slice::first`
//! (<https://doc.rust-lang.org/std/primitive.slice.html#method.first>).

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slice_methods() {
        test_first();
        test_first_or();
    }
}
