//@ [lean] known-failure
//@ [lean] no-abort-on-error
//@ [lean] subdir=Failures
//@ [!lean] skip
//! Aeneas can not translate the signature of a trait method: it reports an
//! error, ignores this method and translates the rest of the crate.

pub trait It {
    type Item;

    fn next(&mut self) -> Option<Self::Item>;

    // The equality constraint on `Self::Item` is not supported
    fn first_copied<'a, T: 'a + Copy>(mut self) -> Option<T>
    where
        Self: Sized + It<Item = &'a T>,
    {
        match self.next() {
            Some(x) => Some(*x),
            None => None,
        }
    }
}

pub struct Once<'a> {
    x: Option<&'a u32>,
}

impl<'a> It for Once<'a> {
    type Item = &'a u32;

    fn next(&mut self) -> Option<&'a u32> {
        self.x.take()
    }
}

pub fn next_generic<I: It>(i: &mut I) -> Option<I::Item> {
    i.next()
}

pub fn next_once<'a>(i: &mut Once<'a>) -> Option<&'a u32> {
    next_generic(i)
}

pub fn add(x: u32, y: u32) -> u32 {
    x + y
}
