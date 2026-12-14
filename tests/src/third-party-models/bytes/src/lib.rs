//! A mock of the `bytes` crate: a third-party crate whose items are modeled in Lean by the
//! project which uses it.

/// An immutable sequence of bytes. Its representation is private.
pub struct Bytes {
    data: Vec<u8>,
}

impl Bytes {
    pub fn from_vec(data: Vec<u8>) -> Self {
        Bytes { data }
    }

    pub fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    /// Panics if the sequence is empty.
    pub fn first(&self) -> u8 {
        self.data[0]
    }
}

/// Reads bytes from a buffer.
pub trait Buf {
    fn remaining(&self) -> usize;

    /// Panics if the buffer is empty.
    fn get_u8(&mut self) -> u8;
}

impl Buf for &[u8] {
    fn remaining(&self) -> usize {
        self.len()
    }

    fn get_u8(&mut self) -> u8 {
        let b = self[0];
        *self = &self[1..];
        b
    }
}

/// Writes bytes to a buffer.
pub trait BufMut {
    fn put_u8(&mut self, b: u8);
}

impl BufMut for Vec<u8> {
    fn put_u8(&mut self, b: u8) {
        self.push(b);
    }
}
