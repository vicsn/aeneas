//@ [!lean] skip
//! Generic trait methods whose type parameters are instantiated with types
//! living in an arbitrary universe.
pub trait BufMut {
    fn put_u8(&mut self, x: u8);
}

impl BufMut for Vec<u8> {
    fn put_u8(&mut self, x: u8) {
        self.push(x);
    }
}

pub trait Write {
    fn write(&self, buf: &mut impl BufMut);
}

impl Write for u8 {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_u8(*self);
    }
}

impl<T: Write> Write for Option<T> {
    fn write(&self, buf: &mut impl BufMut) {
        match self {
            None => buf.put_u8(0),
            Some(x) => {
                buf.put_u8(1);
                x.write(buf);
            }
        }
    }
}

/// A generic function: [B] is extracted as `Type _`
pub fn write_twice<T: Write, B: BufMut>(x: &T, buf: &mut B) {
    x.write(buf);
    x.write(buf);
}

pub fn encode<T: Write>(x: &T) -> Vec<u8> {
    let mut buf = Vec::new();
    write_twice(x, &mut buf);
    buf
}

pub fn encode_option(x: Option<u8>) -> Vec<u8> {
    encode(&x)
}

/// A trait whose parent clause refers to a trait with generic methods
pub trait Codec: Write {
    fn size(&self) -> usize;
}

impl Codec for u8 {
    fn size(&self) -> usize {
        1
    }
}

/// A trait with a generic method whose trait clause refers to a trait with
/// generic methods
pub trait Encoder {
    fn encode_with<T: Codec, B: BufMut>(&self, x: &T, buf: &mut B);
}

pub struct Twice;

impl Encoder for Twice {
    fn encode_with<T: Codec, B: BufMut>(&self, x: &T, buf: &mut B) {
        write_twice(x, buf)
    }
}

pub fn encode_with_twice(x: u8) -> Vec<u8> {
    let mut buf = Vec::new();
    Twice.encode_with(&x, &mut buf);
    buf
}
