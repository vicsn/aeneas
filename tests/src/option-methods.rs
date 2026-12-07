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

/// `as_deref_mut` on a boxed payload, through `DerefMut` for `Box`. The example of the
/// documentation of `as_deref_mut` uses `String`, which has no model.
pub fn as_deref_mut_box(x: &mut Option<Box<u32>>) {
    if let Some(v) = x.as_deref_mut() {
        *v += 1;
    }
}

#[verify::test]
pub fn test_as_deref_mut_box() {
    let mut x = Some(Box::new(2));
    as_deref_mut_box(&mut x);
    assert!(*x.unwrap() == 3);
    let mut y: Option<Box<u32>> = None;
    as_deref_mut_box(&mut y);
    assert!(y.is_none());
}

/// `as_deref_mut` on a vector, through `DerefMut` for `Vec`: the payload is a slice.
pub fn as_deref_mut_vec(x: &mut Option<Vec<u32>>) {
    if let Some(s) = x.as_deref_mut() {
        if s.len() > 0 {
            s[0] = 7;
        }
    }
}

#[verify::test]
pub fn test_as_deref_mut_vec() {
    let mut v = Vec::new();
    v.push(1);
    v.push(2);
    let mut x = Some(v);
    as_deref_mut_vec(&mut x);
    let v = x.unwrap();
    assert!(v.len() == 2);
    assert!(v[0] == 7);
    assert!(v[1] == 2);
}

/// The example of the documentation of `get_or_insert_with`: the closure runs only on `None`.
pub fn get_or_insert_with_example(x: &mut Option<u32>) -> u32 {
    let y: &mut u32 = x.get_or_insert_with(|| 5);
    let r = *y;
    *y = 7;
    r
}

#[verify::test]
pub fn test_get_or_insert_with_example() {
    let mut x = None;
    assert!(get_or_insert_with_example(&mut x) == 5);
    assert!(matches!(x, Some(7)));
    let mut y = Some(1);
    assert!(get_or_insert_with_example(&mut y) == 1);
    assert!(matches!(y, Some(7)));
}

/// On `Some`, `get_or_insert_with` must not call the closure, which panics.
pub fn get_or_insert_with_some(x: &mut Option<u32>) -> u32 {
    *x.get_or_insert_with(|| panic!())
}

#[verify::test]
pub fn test_get_or_insert_with_some() {
    let mut x = Some(3);
    assert!(get_or_insert_with_some(&mut x) == 3);
}

/// The example of the documentation of `unwrap_or_default`.
pub fn unwrap_or_default_example(x: Option<u32>) -> u32 {
    x.unwrap_or_default()
}

#[verify::test]
pub fn test_unwrap_or_default_example() {
    assert!(unwrap_or_default_example(None) == 0);
    assert!(unwrap_or_default_example(Some(12)) == 12);
}

/// The example of the documentation of `copied`.
pub fn copied_example(opt_x: Option<&u32>) -> Option<u32> {
    opt_x.copied()
}

#[verify::test]
pub fn test_copied_example() {
    let x = 12;
    assert!(matches!(copied_example(Some(&x)), Some(12)));
    assert!(copied_example(None).is_none());
}

/// The example of the documentation of `filter`, with a closure in place of `is_even`.
pub fn filter_even(x: Option<i32>) -> Option<i32> {
    x.filter(|n| *n % 2 == 0)
}

#[verify::test]
pub fn test_filter_even() {
    assert!(filter_even(None).is_none());
    assert!(filter_even(Some(3)).is_none());
    assert!(matches!(filter_even(Some(4)), Some(4)));
}

/// The first example of the documentation of `and_then`, with `checked_mul` in place of
/// `sq_then_to_string`.
pub fn sq_then(x: Option<u32>) -> Option<u32> {
    x.and_then(|x| x.checked_mul(x))
}

#[verify::test]
pub fn test_sq_then() {
    assert!(matches!(sq_then(Some(2)), Some(4)));
    assert!(sq_then(Some(1_000_000)).is_none());
    assert!(sq_then(None).is_none());
}

/// `clone` of an option of a scalar.
pub fn clone_scalar(x: &Option<u32>) -> Option<u32> {
    x.clone()
}

#[verify::test]
pub fn test_clone_scalar() {
    assert!(matches!(clone_scalar(&Some(3)), Some(3)));
    assert!(clone_scalar(&None).is_none());
}

/// `clone` of an option of a pair: it calls `clone` of the pair.
pub fn clone_pair(x: &Option<(u32, bool)>) -> Option<(u32, bool)> {
    x.clone()
}

#[verify::test]
pub fn test_clone_pair() {
    assert!(matches!(clone_pair(&Some((1, true))), Some((1, true))));
    assert!(clone_pair(&None).is_none());
}

/// `clone_from`: `x` becomes a clone of `y`.
pub fn clone_from_scalar(x: &mut Option<u32>, y: &Option<u32>) {
    x.clone_from(y)
}

#[verify::test]
pub fn test_clone_from_scalar() {
    let mut x = Some(1);
    clone_from_scalar(&mut x, &Some(2));
    assert!(matches!(x, Some(2)));
    clone_from_scalar(&mut x, &None);
    assert!(x.is_none());
    clone_from_scalar(&mut x, &Some(3));
    assert!(matches!(x, Some(3)));
}

/// `==` on options.
pub fn eq_scalar(x: Option<u32>, y: Option<u32>) -> bool {
    x == y
}

#[verify::test]
pub fn test_eq_scalar() {
    assert!(eq_scalar(Some(1), Some(1)));
    assert!(!eq_scalar(Some(1), Some(2)));
    assert!(!eq_scalar(Some(1), None));
    assert!(!eq_scalar(None, Some(1)));
    assert!(eq_scalar(None, None));
}

/// `!=` on options: the default method of `PartialEq`.
pub fn ne_scalar(x: Option<u32>, y: Option<u32>) -> bool {
    x != y
}

#[verify::test]
pub fn test_ne_scalar() {
    assert!(!ne_scalar(Some(1), Some(1)));
    assert!(ne_scalar(Some(1), Some(2)));
    assert!(ne_scalar(None, Some(1)));
    assert!(!ne_scalar(None, None));
}

/// `filter` with `==` on options in the predicate.
pub fn filter_eq(d: Option<u32>, w: Option<u32>) -> Option<u32> {
    d.filter(|digest| w == Some(*digest))
}

#[verify::test]
pub fn test_filter_eq() {
    assert!(matches!(filter_eq(Some(1), Some(1)), Some(1)));
    assert!(filter_eq(Some(1), Some(2)).is_none());
    assert!(filter_eq(Some(1), None).is_none());
    assert!(filter_eq(None, Some(1)).is_none());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn option_methods() {
        test_as_ref_len();
        test_as_mut_example();
        test_as_mut_incr();
        test_as_deref_mut_box();
        test_as_deref_mut_vec();
        test_get_or_insert_with_example();
        test_get_or_insert_with_some();
        test_unwrap_or_default_example();
        test_copied_example();
        test_filter_even();
        test_sq_then();
        test_clone_scalar();
        test_clone_pair();
        test_clone_from_scalar();
        test_eq_scalar();
        test_ne_scalar();
        test_filter_eq();
    }
}
