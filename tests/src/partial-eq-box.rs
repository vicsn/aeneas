//@ [!lean] skip
//@ [lean] subdir=PartialEqBox
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `PartialEq::ne` for `bool` and of `PartialEq` for `Box<T>`
//! (<https://doc.rust-lang.org/std/cmp/trait.PartialEq.html>), and of
//! `#[derive(PartialEq)]` on a recursive enum with `bool` and `Box` fields, which needs both.

pub fn bool_ne(a: bool, b: bool) -> bool {
    a != b
}

#[verify::test]
pub fn test_bool_ne() {
    assert!(bool_ne(true, false));
    assert!(!bool_ne(true, true));
    assert!(!bool_ne(false, false));
}

/// `ne` through the `PartialEq` instance, which calls `<bool as PartialEq>::ne` on `bool`.
pub fn ne_generic<T: PartialEq>(a: &T, b: &T) -> bool {
    a != b
}

pub fn bool_ne_generic(a: bool, b: bool) -> bool {
    ne_generic(&a, &b)
}

#[verify::test]
pub fn test_bool_ne_generic() {
    assert!(bool_ne_generic(true, false));
    assert!(!bool_ne_generic(false, false));
}

pub fn box_eq(a: &Box<u32>, b: &Box<u32>) -> bool {
    a == b
}

pub fn box_ne(a: &Box<u32>, b: &Box<u32>) -> bool {
    a != b
}

#[verify::test]
pub fn test_box_eq_ne() {
    let a = Box::new(1u32);
    let b = Box::new(1u32);
    let c = Box::new(2u32);
    assert!(box_eq(&a, &b));
    assert!(!box_eq(&a, &c));
    assert!(!box_ne(&a, &b));
    assert!(box_ne(&a, &c));
}

/// A recursive enum, like a symbolic term.
#[derive(PartialEq)]
pub enum Term {
    Name(u64),
    Version(bool),
    Identity(Box<Term>),
    Pair(Box<Term>, Box<Term>),
}

pub fn term_eq(a: &Term, b: &Term) -> bool {
    a == b
}

pub fn term_ne(a: &Term, b: &Term) -> bool {
    a != b
}

#[verify::test]
pub fn test_term_eq() {
    let a = Term::Pair(Box::new(Term::Name(1)), Box::new(Term::Version(true)));
    let b = Term::Pair(Box::new(Term::Name(1)), Box::new(Term::Version(true)));
    let c = Term::Pair(Box::new(Term::Name(1)), Box::new(Term::Version(false)));
    assert!(term_eq(&a, &b));
    assert!(!term_eq(&a, &c));
    assert!(term_ne(&a, &c));
    assert!(!term_ne(&Term::Identity(Box::new(Term::Name(2))), &Term::Identity(Box::new(Term::Name(2)))));
    assert!(term_ne(&Term::Name(2), &Term::Version(true)));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partial_eq_box() {
        test_bool_ne();
        test_bool_ne_generic();
        test_box_eq_ne();
        test_term_eq();
    }
}
