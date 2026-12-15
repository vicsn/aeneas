//@ [!lean] skip
//! Regression test: a constant whose value is a reference (`const C: &str`)
//! read on a path which leaves a loop.
//!
//! The returns inside a loop are joined with its other exits. To read `C` we
//! introduce a temporary reference to the constant (`tmp = &C; copy *tmp`),
//! that is a shared borrow of a (static) loan whose value is itself a shared
//! borrow. This temporary used to stay live until the end of the function, and
//! joining the exits of the loop then failed with "Unreachable" (nested
//! borrows).

pub const TOO_MANY: &str = "too many";
pub const NOT_CANONICAL: &str = "not canonical";

pub enum Error {
    Invalid(&'static str, &'static str),
    Short,
}

/// The constant is read inside the loop, before an early return.
pub fn count(bytes: &[u8]) -> Result<usize, Error> {
    let mut t = bytes;
    let mut n = 0;
    while !t.is_empty() {
        n += 1;
        if n > 10 {
            return Err(Error::Invalid("Block", TOO_MANY));
        }
        t = &t[1..];
    }
    Ok(n)
}

/// The constants are read inside and after the loop: the statements which
/// follow the loop are also evaluated before we join its exits.
pub fn count_strict(bytes: &[u8], strict: bool) -> Result<usize, Error> {
    let mut t = bytes;
    let mut n = 0;
    let mut odd = false;
    while !t.is_empty() {
        n += 1;
        if n > 10 {
            return Err(Error::Invalid("Block", TOO_MANY));
        }
        odd |= t[0] % 2 == 1;
        t = &t[1..];
    }
    if odd && strict {
        return Err(Error::Invalid("Block", NOT_CANONICAL));
    }
    Ok(n)
}

/// The constant is returned as is.
pub fn first_zero(bytes: &[u8]) -> Result<usize, &'static str> {
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == 0 {
            return Ok(i);
        }
        if i >= 10 {
            return Err(TOO_MANY);
        }
        i += 1;
    }
    Err(NOT_CANONICAL)
}
