//@ [!lean] skip
//! Regression test: a loop which walks a slice of a buffer owned by a local
//! variable, with a function whose result has both the lifetime of the slice
//! and (in the error) static references.
//!
//! The local buffer goes out of scope at the exits of the loop, which ends the
//! regions of the slices borrowed from it. Ending the region of the slice in
//! `Result<&'a [u8], Error>` introduced projectors over the given back value
//! in the region abstractions which track the static references of the error,
//! though nothing can be modified through a shared borrow. The joins don't
//! support those nested projectors and failed with an internal error.

pub enum Error {
    Short,
    Custom(&'static str),
}

pub struct Buffer {
    pub data: Vec<u8>,
}

impl Buffer {
    pub fn as_slice(&self) -> &[u8] {
        &self.data
    }
}

/// Split the first byte off the buffer and advance the buffer.
pub fn take<'a>(buf: &mut &'a [u8]) -> Result<&'a [u8], Error> {
    if buf.is_empty() {
        return Err(Error::Short);
    }
    let (first, rest) = buf.split_at(1);
    *buf = rest;
    Ok(first)
}

/// The error of the call is propagated from inside the loop.
pub fn count(input: Buffer) -> Result<usize, Error> {
    let bytes = input;
    let mut t = bytes.as_slice();
    let mut n = 0;
    while !t.is_empty() {
        n += 1;
        take(&mut t)?;
    }
    Ok(n)
}

/// The call is before the loop, which has an early return.
pub fn count_tail(input: Buffer) -> Result<usize, Error> {
    let bytes = input;
    let mut b = bytes.as_slice();
    let mut t = take(&mut b)?;
    let mut n = 0;
    while !t.is_empty() {
        n += 1;
        if n > 10 {
            return Err(Error::Custom("too many"));
        }
        t = &t[1..];
    }
    Ok(n)
}

/// The buffer is moved after the loop.
pub fn check(input: Buffer) -> Result<Buffer, Error> {
    let bytes = input;
    let mut t = bytes.as_slice();
    while !t.is_empty() {
        take(&mut t)?;
    }
    Ok(bytes)
}
