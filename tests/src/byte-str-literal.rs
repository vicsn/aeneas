//@ [!lean] skip
//! Byte string literals and constant arrays behind references: Charon puts
//! them in globals, which may outlive the function.

pub fn label() -> &'static [u8] {
    b"abc"
}

pub fn label_array() -> &'static [u8; 3] {
    b"abc"
}

pub fn pick(b: bool) -> &'static [u8] {
    if b { b"yes" } else { b"no" }
}

pub fn label_len() -> usize {
    label().len()
}

pub fn first() -> u8 {
    let a: &[u8; 2] = &[1, 2];
    a[0]
}
