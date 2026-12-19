//@ [!lean] skip
//@ [lean] aeneas-args=-filter-trait-methods
//! `Iterator::filter` uses the `Filter` model of the standard library: `.filter(..)`, then
//! `.map(..)` and `.collect()`.

pub fn large_doubled(v: Vec<u32>) -> Vec<u32> {
    v.into_iter()
        .filter(|x| *x > 2)
        .map(|x| x.wrapping_mul(2))
        .collect()
}

pub fn first_even(v: Vec<u32>) -> Option<u32> {
    v.into_iter().filter(|x| x % 2 == 0).next()
}
