//@ [!lean] skip
//@ charon-args=--monomorphize-mut=except-types
//! With `--monomorphize-mut`, Charon copies the traits which are implemented for a type which
//! holds a mutable borrow, here `Index` and `IndexMut`. The copies have no model: the methods
//! of the model of `IndexMut` do not have the backward function which gives the borrowed
//! buffer back.
use std::ops::{Index, IndexMut};

pub struct View<'a> {
    width: usize,
    data: &'a mut [u8],
}

impl Index<usize> for View<'_> {
    type Output = [u8];
    fn index(&self, index: usize) -> &[u8] {
        &self.data[index * self.width..(index + 1) * self.width]
    }
}

impl IndexMut<usize> for View<'_> {
    fn index_mut(&mut self, index: usize) -> &mut [u8] {
        &mut self.data[index * self.width..(index + 1) * self.width]
    }
}

pub fn get(v: &View<'_>, i: usize) -> u8 {
    v[i][0]
}

pub fn set(v: &mut View<'_>, i: usize, x: u8) {
    v[i][0] = x;
}

pub fn set_then_get(data: &mut [u8], i: usize, x: u8) -> u8 {
    let mut v = View { width: 2, data };
    set(&mut v, i, x);
    let y = get(&v, i);
    data[1] = y;
    y
}
