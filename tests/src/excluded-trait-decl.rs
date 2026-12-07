//@ [lean] known-failure
//@ [lean] no-abort-on-error
//@ [lean] subdir=Failures
//@ [!lean] skip
//@ charon-args=--exclude crate::Good
//! A trait declaration is excluded, but some items still refer to it: Aeneas
//! reports errors instead of crashing (issue #1241).

pub trait Good {
    fn get(&self) -> u32;
}

pub struct S;

impl Good for S {
    fn get(&self) -> u32 {
        0
    }
}

pub fn call_get<T: Good>(x: &T) -> u32 {
    x.get()
}

pub fn call_s() -> u32 {
    call_get(&S)
}

pub fn add(x: u32, y: u32) -> u32 {
    x + y
}
