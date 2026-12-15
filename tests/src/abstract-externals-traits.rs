//@ [!lean] skip
//@ [lean] subdir=AbstractExternalsTraits
//@ charon-args=--opaque=crate::hash --opaque=crate::_::eq --opaque=crate::Encode::encode --opaque=crate::Enc::enc
//@ [lean] aeneas-args=-split-files -abstract-externals abstract_externals_traits::hash -abstract-externals abstract_externals_traits::_::eq -abstract-externals abstract_externals_traits::Encode::encode -abstract-externals abstract_externals_traits::Enc::enc

//! Abstract externals and traits: the implementations of trait methods which
//! use externals, the abstracted implementations of trait methods and the
//! abstracted default methods. An instance which needs the externals takes the
//! structure as a parameter.

/// External function (its body is hidden with `--opaque`).
fn hash(x: u32) -> u32 {
    x.wrapping_mul(31)
}

pub trait Terms {
    fn time(&self, x: u32) -> u32;
}

pub struct Scheme;

/// The implementation of a method uses an external.
impl Terms for Scheme {
    fn time(&self, x: u32) -> u32 {
        hash(x)
    }
}

pub fn run<T: Terms>(t: &T, x: u32) -> u32 {
    t.time(x)
}

/// Uses the instance, which takes the externals.
pub fn run_scheme(x: u32) -> u32 {
    run(&Scheme, x)
}

pub struct Summary {
    pub v: u32,
}

/// An abstracted implementation of a trait method (its body is hidden with
/// `--opaque`).
impl PartialEq for Summary {
    fn eq(&self, other: &Summary) -> bool {
        self.v == other.v
    }
}

pub fn same(a: &Summary, b: &Summary) -> bool {
    a == b
}

pub fn same_generic<T: PartialEq>(a: &T, b: &T) -> bool {
    a == b
}

pub fn same_summary(a: &Summary, b: &Summary) -> bool {
    same_generic(a, b)
}

pub trait Encode {
    fn size(&self) -> u32;
    /// An abstracted default method (its body is hidden with `--opaque`).
    fn encode(&self) -> u32 {
        self.size()
    }
}

impl Encode for Summary {
    fn size(&self) -> u32 {
        self.v
    }
}

pub fn encode_summary(s: &Summary) -> u32 {
    s.encode()
}

pub fn encode_generic<E: Encode>(e: &E) -> u32 {
    e.encode()
}

pub trait Size {
    fn sz(&self) -> u32;
}

pub trait Enc: Size {
    /// An abstracted default method (its body is hidden with `--opaque`),
    /// used by a blanket implementation: its field is quantified over the
    /// parameters of the implementation.
    fn enc(&self) -> u32 {
        self.sz()
    }
}

impl<T: Size> Enc for T {}

impl Size for Scheme {
    fn sz(&self) -> u32 {
        1
    }
}

pub fn enc_generic<T: Size>(t: &T) -> u32 {
    t.enc()
}

pub fn enc_scheme() -> u32 {
    enc_generic(&Scheme)
}

pub mod claims {
    use super::*;

    pub fn enc_consistent() -> bool {
        enc_scheme() == Scheme.enc()
    }

    pub fn run_deterministic(x: u32) -> bool {
        run_scheme(x) == run(&Scheme, x)
    }

    pub fn same_consistent(a: &Summary, b: &Summary) -> bool {
        same(a, b) == same_summary(a, b)
    }

    pub fn encode_consistent(s: &Summary) -> bool {
        encode_summary(s) == encode_generic(s)
    }
}
