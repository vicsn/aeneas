//@ [!lean] skip
//@ charon-args=--monomorphize-mut
//! A closure which captures a variable by mutable borrow, given to a generic
//! function: with `--monomorphize-mut`, Charon copies the function for the
//! closure, and the copy gives back the state of the closure.

pub struct Secret<T> {
    inner: T,
}

impl<T> Secret<T> {
    pub fn expose<R>(&self, f: impl for<'a> FnOnce(&'a T) -> R) -> R {
        f(&self.inner)
    }
}

pub struct Transcript {
    pub acc: u32,
}

impl Transcript {
    pub fn commit(&mut self, x: &u32) {
        self.acc = self.acc.wrapping_add(*x);
    }
}

/// The closure returns unit.
pub fn commit_secret(s: &Secret<u32>, t: &mut Transcript) {
    s.expose(|x| t.commit(x));
}

/// The closure returns a value.
pub fn commit_secret_value(s: &Secret<u32>, t: &mut Transcript) -> u32 {
    s.expose(|x| {
        t.commit(x);
        *x
    })
}

pub fn commit_twice(s: &Secret<u32>, mut t: Transcript) -> u32 {
    commit_secret(s, &mut t);
    commit_secret(s, &mut t);
    t.acc
}
