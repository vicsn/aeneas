//@ [!lean] skip
//! Function items whose types bind lifetimes, e.g. `Vec::len` given to
//! `Option::map_or` (`for<'a> Vec::len<'a, T>`), including the functions of
//! other crates; tuple-struct constructors given as closures; `impl Trait`
//! returned by a free function.

pub struct Encoded(pub u32);

pub fn first_len(v: Option<&Vec<u32>>) -> usize {
    v.map_or(0, Vec::len)
}

pub fn len_of(v: &Vec<u32>) -> usize {
    v.len()
}

pub fn first_len_local(v: Option<&Vec<u32>>) -> usize {
    v.map_or(0, len_of)
}

pub fn wrap(x: Option<u32>) -> Option<Encoded> {
    x.map(Encoded)
}

pub fn ops(v: &[u32]) -> impl Iterator<Item = u32> + '_ {
    v.iter().map(|x| x.wrapping_add(1))
}

pub fn sum_ops(v: &[u32]) -> u32 {
    let mut s: u32 = 0;
    for x in ops(v) {
        s = s.wrapping_add(x);
    }
    s
}
