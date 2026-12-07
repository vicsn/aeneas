//@ [!lean] skip
//@ [lean] subdir=AbstractExternals
//@ charon-args=--opaque=crate::hash --opaque=crate::mix --opaque=crate::absorb
//@ [lean] aeneas-args=-split-files -abstract-externals abstract_externals::hash -abstract-externals abstract_externals::mix -abstract-externals abstract_externals::absorb

//! Abstract external functions: the opaque functions `hash`, `mix` and
//! `absorb` become fields of a generated `Externals` structure, and every
//! definition that uses them (directly or not) takes this structure as an
//! explicit parameter.

/// External hash function (its body is hidden with `--opaque`).
fn hash(x: u32) -> u32 {
    x.wrapping_mul(31)
}

/// External mixing function (its body is hidden with `--opaque`).
fn mix(x: u32, y: u32) -> u32 {
    x ^ y
}

/// External function which updates a state in place (its body is hidden with
/// `--opaque`).
fn absorb(state: &mut u32, x: u32) {
    *state = mix(*state, x);
}

/// Uses the externals directly.
pub fn combine(x: u32, y: u32) -> u32 {
    mix(hash(x), hash(y))
}

/// Uses the externals transitively.
pub fn combine_twice(x: u32, y: u32) -> u32 {
    let z = combine(x, y);
    combine(z, z)
}

/// Uses an external in a loop.
pub fn sum_hashes(v: &[u32]) -> u32 {
    let mut acc = 0u32;
    let mut i = 0;
    while i < v.len() {
        acc = acc.wrapping_add(hash(v[i]));
        i += 1;
    }
    acc
}

/// Uses an external which takes a mutable borrow.
pub fn absorb_all(state: &mut u32, v: &[u32]) {
    let mut i = 0;
    while i < v.len() {
        absorb(state, v[i]);
        i += 1;
    }
}

/// Recursive function which uses an external.
pub fn iterate(n: u32, x: u32) -> u32 {
    if n == 0 {
        x
    } else {
        iterate(n - 1, hash(x))
    }
}

/// Mutually recursive functions which use an external.
pub fn even_hash(n: u32, x: u32) -> u32 {
    if n == 0 {
        x
    } else {
        odd_hash(n - 1, hash(x))
    }
}

pub fn odd_hash(n: u32, x: u32) -> u32 {
    if n == 0 {
        mix(x, x)
    } else {
        even_hash(n - 1, x)
    }
}

/// Does not use any external: it keeps its signature.
pub fn unrelated(x: u32) -> u32 {
    x.wrapping_add(1)
}

/// Calls an unrelated function and an external.
pub fn mixed(x: u32) -> u32 {
    hash(unrelated(x))
}
