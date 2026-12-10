//@ [!lean] skip
//! Loops over a mutable borrow of a value which contains a mutable borrow and a shared borrow.

pub struct Pair<'a, 'b> {
    lut: &'b u8,
    data: &'a mut u8,
}

pub fn store<'s, 'a, 'b>(p: &'s mut Pair<'a, 'b>, v: u8) {
    *p.data = v + *p.lut;
}

/// When we end the region of the call to `store`, the abstraction of `'b` gets back a value
/// which contains no borrow of `'b`: `(_, _)`.
pub fn store_all<'s, 'a, 'b>(p: &'s mut Pair<'a, 'b>, n: u8) {
    let mut i = 0;
    while i < n {
        store(p, i);
        i += 1;
    }
}

pub fn store_then_read(lut: &u8, x: &mut u8, n: u8) -> u8 {
    let mut p = Pair { lut, data: x };
    store_all(&mut p, n);
    *x
}
