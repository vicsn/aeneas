//@ [!lean] skip
//! Regression test: loops which advance a cursor `&[u8]` with a function
//! taking `&mut &[u8]` and returning a sub-slice in a `Result`, as the
//! decoders do.
//!
//! When the cursor is updated in two different ways in the branches of the
//! loop, the value of the cursor at the loop entry (a shared borrow) is joined
//! with a symbolic value. The region abstraction that the join introduces gave
//! the shared borrow a type with a fresh region, which no abstraction owned,
//! and matching the context at the loop entry with the fixed point failed with
//! "Could not match the contexts".

pub struct Header {
    pub list: bool,
    pub payload_length: usize,
}

pub enum Error {
    Short,
    Custom(u8),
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

/// Read a one-byte header and advance the buffer.
pub fn header(buf: &mut &[u8]) -> Result<Header, Error> {
    if buf.is_empty() {
        return Err(Error::Short);
    }
    let b = buf[0];
    *buf = &buf[1..];
    Ok(Header {
        list: b >= 0xc0,
        payload_length: (b & 0x3f) as usize,
    })
}

/// The cursor is only advanced by the call.
pub fn count(bytes: &[u8]) -> Result<usize, Error> {
    let mut t = bytes;
    let mut n = 0;
    while !t.is_empty() {
        take(&mut t)?;
        n += 1;
    }
    Ok(n)
}

/// The cursor is advanced by the call in one branch, and reassigned in the
/// other.
pub fn count_two_ways(bytes: &[u8]) -> Result<usize, Error> {
    let mut t = bytes;
    let mut n = 0;
    while !t.is_empty() {
        n += 1;
        if t[0] == 1 {
            t = &t[1..];
        } else {
            take(&mut t)?;
        }
    }
    Ok(n)
}

/// The shape of a walk over a list of items: step into the list before the
/// loop, read the header of each item through a copy of the cursor, then skip
/// the payload or the rest of the item. The flag records whether an item
/// started with a header which was not consumed.
pub fn walk(bytes: &[u8]) -> Result<bool, Error> {
    let to_error = |e: Error| match e {
        Error::Short => Error::Custom(0),
        Error::Custom(c) => Error::Custom(c),
    };
    let mut block = bytes;
    let mut fields = take(&mut block).map_err(to_error)?;
    take(&mut fields).map_err(to_error)?;
    let mut items = take(&mut fields).map_err(to_error)?;
    let mut count: usize = 0;
    let mut unwrapped = false;
    while !items.is_empty() {
        count += 1;
        if count > 10 {
            return Err(Error::Custom(1));
        }
        let mut item = items;
        let h = header(&mut item).map_err(to_error)?;
        if h.list {
            items = &item[h.payload_length..];
        } else {
            unwrapped |= item.len() == items.len();
            items = item.get(1..).ok_or(Error::Short)?;
            take(&mut items).map_err(to_error)?;
        }
    }
    Ok(unwrapped)
}
