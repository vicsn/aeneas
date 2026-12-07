//@ [lean] known-failure
//@ [lean] no-abort-on-error
//@ [lean] subdir=Failures
//@ [!lean] skip
//@ charon-args=--opaque crate::opaque
//! Aeneas can not build a value of a type whose definition is opaque: it
//! reports an error for the functions which do so, and translates the rest of
//! the crate.

pub mod opaque {
    pub struct S {
        pub x: u32,
    }

    pub enum E {
        A(u32),
        B,
    }
}

pub fn mk_struct() -> opaque::S {
    opaque::S { x: 0 }
}

pub fn mk_inline_const() -> opaque::S {
    const { opaque::S { x: 1 } }
}

pub fn mk_enum() -> opaque::E {
    opaque::E::A(0)
}

pub fn read_field(s: &opaque::S) -> u32 {
    s.x
}

pub fn add(x: u32, y: u32) -> u32 {
    x + y
}
