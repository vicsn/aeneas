//@ [!lean] skip
//! Equality constraints on associated types in signatures, which
//! `--lift-associated-types` can't turn into parameters (e.g. the constraint
//! `Self: Iterator<Item = &'a T>` of `Iterator::copied`). The translation drops
//! them.

pub fn sum_copied(v: &[u32]) -> u32 {
    let mut s: u32 = 0;
    for x in v.iter().copied() {
        s = s.wrapping_add(x);
    }
    s
}

pub fn sum_refs<'a>(it: impl Iterator<Item = &'a u32>) -> u32 {
    let mut s: u32 = 0;
    for x in it {
        s = s.wrapping_add(*x);
    }
    s
}

pub fn call_sum_refs(v: &[u32]) -> u32 {
    sum_refs(v.iter())
}
