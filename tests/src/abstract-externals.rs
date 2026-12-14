//@ [!lean] skip
//@ [lean] subdir=AbstractExternals
//@ charon-args=--opaque=crate::hash --opaque=crate::mix --opaque=crate::absorb --opaque=crate::digest --opaque=crate::write_all --opaque=crate::_::bump --opaque=crate::Hasher --opaque=crate::new_hasher --opaque=crate::update --opaque=crate::finish
//@ [lean] aeneas-args=-split-files -abstract-types abstract_externals::Hasher -abstract-externals abstract_externals::new_hasher -abstract-externals abstract_externals::update -abstract-externals abstract_externals::finish -abstract-externals abstract_externals::hash -abstract-externals abstract_externals::mix -abstract-externals abstract_externals::absorb -abstract-externals abstract_externals::digest -abstract-externals abstract_externals::write_all -abstract-externals abstract_externals::{abstract_externals::Counter}::bump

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

/// Generic external with a const generic: the structure has one field per
/// instantiation (its body is hidden with `--opaque`).
fn digest<T: Copy, const N: usize>(x: [T; N]) -> u32 {
    N as u32
}

/// Uses two instantiations of `digest`.
pub fn digest_both(a: [u8; 4], b: [u32; 2]) -> u32 {
    digest(a).wrapping_add(digest(b))
}

/// Uses one of the instantiations of `digest` again.
pub fn digest_bytes(a: [u8; 4]) -> u32 {
    digest(a)
}

pub trait Sink {
    fn put(&mut self, x: u8);
}

pub struct CountingSink {
    pub len: u32,
}

impl Sink for CountingSink {
    fn put(&mut self, _x: u8) {
        self.len = self.len.wrapping_add(1);
    }
}

/// Generic external with a trait clause (its body is hidden with `--opaque`).
fn write_all<S: Sink>(s: &mut S, x: u32) {
    s.put(x as u8);
}

/// Uses the external at a concrete implementation of the trait.
pub fn write_twice(s: &mut CountingSink, x: u32) {
    write_all(s, x);
    write_all(s, x);
}

/// A generic function which uses an external at its own type parameter: the
/// structure has a single field for all the instantiations of `write_all`,
/// which the calls apply to their generic arguments.
pub fn write_generic<S: Sink>(s: &mut S, x: u32) {
    write_all(s, x);
}

/// A generic function which uses an external at a closed instantiation.
pub fn generic_user<T>(x: T, y: u32) -> (T, u32) {
    (x, hash(y))
}

pub struct Counter {
    pub count: u32,
}

impl Counter {
    /// External inherent method (its body is hidden with `--opaque`).
    fn bump(&self) -> u32 {
        self.count.wrapping_add(1)
    }
}

/// Uses an external inherent method.
pub fn bump_twice(c: &Counter) -> u32 {
    c.bump().wrapping_add(c.bump())
}

/// External state: with `-abstract-types`, this opaque type becomes a type
/// parameter of the structure of the externals.
pub struct Hasher {
    state: u32,
}

/// External constructor (its body is hidden with `--opaque`).
fn new_hasher() -> Hasher {
    Hasher { state: 0 }
}

/// External update (its body is hidden with `--opaque`).
fn update(h: &mut Hasher, x: u32) {
    h.state = h.state.wrapping_mul(31).wrapping_add(x);
}

/// External finalization (its body is hidden with `--opaque`).
fn finish(h: &Hasher) -> u32 {
    h.state
}

/// Uses the abstract type through the externals, in a loop.
pub fn hash_all(v: &[u32]) -> u32 {
    let mut h = new_hasher();
    let mut i = 0;
    while i < v.len() {
        update(&mut h, v[i]);
        i += 1;
    }
    finish(&h)
}

/// Mentions the abstract type but uses no external: it only takes the type
/// parameter.
pub fn pass_through(h: Hasher) -> Hasher {
    h
}

/// Calls a function which takes the type parameter.
pub fn finish_passed(h: Hasher) -> u32 {
    finish(&pass_through(h))
}

/// Claims about the definitions which use externals, checked in Lean by
/// `#check_claims`: every claim takes the structure of the externals, and
/// holds for every implementation of the externals which doesn't panic.
pub mod claims {
    use super::*;

    /// The functions which use externals are deterministic.
    pub fn combine_deterministic(x: u32, y: u32) -> bool {
        combine(x, y) == combine(x, y)
    }

    /// The same, with a generic external.
    pub fn digest_both_deterministic(a: [u8; 4], b: [u32; 2]) -> bool {
        digest_both(a, b) == digest_both(a, b)
    }

    /// Inherent methods can also be abstracted.
    pub fn bump_twice_deterministic(c: &Counter) -> bool {
        bump_twice(c) == bump_twice(c)
    }

    /// A generic external called at a concrete type and at the type parameter
    /// of a generic caller: both calls use the same field.
    pub fn write_generic_consistent(s: &CountingSink, x: u32) -> bool {
        let mut a = CountingSink { len: s.len };
        let mut b = CountingSink { len: s.len };
        write_all(&mut a, x);
        write_generic(&mut b, x);
        a.len == b.len
    }

    /// The claims quantify over the abstract types too.
    pub fn finish_passed_consistent(h: Hasher) -> bool {
        let a = finish(&h);
        a == finish_passed(h)
    }
}
