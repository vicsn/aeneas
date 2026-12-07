//@ [!lean] skip
//@ [lean] subdir=OptionMethods
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `Option` methods. Each example says which example of the
//! documentation of `Option` (<https://doc.rust-lang.org/std/option/enum.Option.html>) it adapts.

/// The example of the documentation of `as_ref`, with a vector in place of a string: `as_ref`
/// borrows the payload, so the option is still usable after `map`.
pub fn as_ref_len(text: &Option<Vec<u32>>) -> Option<usize> {
    text.as_ref().map(|s| s.len())
}

#[verify::test]
pub fn test_as_ref_len() {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    let text = Some(v);
    assert!(matches!(as_ref_len(&text), Some(2)));
    assert!(matches!(as_ref_len(&None), None));
}

/// The example of the documentation of `as_mut`.
pub fn as_mut_example(x: &mut Option<u32>) {
    match x.as_mut() {
        Some(v) => *v = 42,
        None => {}
    }
}

#[verify::test]
pub fn test_as_mut_example() {
    let mut x = Some(2);
    as_mut_example(&mut x);
    assert!(matches!(x, Some(42)));
    let mut y = None;
    as_mut_example(&mut y);
    assert!(y.is_none());
}

/// `as_mut` on an option field, to increment its payload.
pub struct Counter {
    pub count: Option<u32>,
}

pub fn as_mut_incr(c: &mut Counter) {
    if let Some(v) = c.count.as_mut() {
        *v += 1;
    }
}

#[verify::test]
pub fn test_as_mut_incr() {
    let mut c = Counter { count: Some(2) };
    as_mut_incr(&mut c);
    assert!(matches!(c.count, Some(3)));
    let mut d = Counter { count: None };
    as_mut_incr(&mut d);
    assert!(d.count.is_none());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn option_methods() {
        test_as_ref_len();
        test_as_mut_example();
        test_as_mut_incr();
    }
}
