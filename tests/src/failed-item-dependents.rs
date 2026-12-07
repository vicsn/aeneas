//@ [lean] known-failure
//@ [lean] no-abort-on-error
//@ [lean] subdir=Failures
//@ [!lean] skip
//! When Aeneas can not translate an item, it also removes the items which
//! refer to it, so that the generated code does not refer to missing
//! definitions: see issues #1241 and #1242.

// The type of the associated constant is not supported, so the whole trait
// declaration fails to translate
pub trait Bad {
    const F: fn(u32) -> u32;

    fn get(&self) -> u32;
}

pub struct S;

fn id(x: u32) -> u32 {
    x
}

impl Bad for S {
    const F: fn(u32) -> u32 = id;

    fn get(&self) -> u32 {
        0
    }
}

// The signature refers to the trait: we remove the function
pub fn call_get<T: Bad>(x: &T) -> u32 {
    x.get()
}

// The body refers to the trait implementation: we make the function opaque
pub fn call_s() -> u32 {
    call_get(&S)
}

// This function only refers to the opaque function: we translate it
pub fn caller() -> u32 {
    call_s()
}

pub fn add(x: u32, y: u32) -> u32 {
    x + y
}
