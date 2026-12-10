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

pub struct Table<'a> {
    lut: &'static [u8; 4],
    data: &'a mut [u8],
}

pub fn set<'s, 'a>(t: &'s mut Table<'a>, i: usize) {
    t.data[i] = t.lut[i % 4];
}

/// The call to `set` introduces a region abstraction for the static region, whose parent is
/// the abstraction of `'a`. The join with the context at the loop entry must preserve this
/// parent.
pub fn fill<'s, 'a>(t: &'s mut Table<'a>, n: usize) {
    let mut i = 0;
    while i < n {
        set(t, i);
        i += 1;
    }
}

pub fn fill_then_read(data: &mut [u8], lut: &'static [u8; 4], n: usize) -> u8 {
    let mut t = Table { lut, data };
    fill(&mut t, n);
    data[0]
}
