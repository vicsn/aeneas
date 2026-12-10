//@ [!lean] skip
//! A branching which does not end in all its branches, inside a loop, after a
//! call to a function which also has an input without borrows: the region
//! abstraction of the call contains an ignored value for this input, and we
//! used to filter it when projecting the joined context, so that the context
//! of the branch did not match the joined context anymore ("Could not match
//! the contexts").

pub struct Chunk {
    pub root: u32,
    pub index: u32,
}

pub trait Backend {
    fn same(&self, a: &u32, b: &u32) -> bool;
}

fn is_zero(a: &u32) -> bool {
    *a == 0
}

/// The abstraction of the call to `index` has an ignored value for the index.
/// We project a field of the result: the abstraction then contains the fields
/// of the element and is still alive at the end of the `if`.
pub fn count_zeros(chunks: &[Chunk]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < chunks.len() {
        if is_zero(&chunks[i].root) {
            count += 1;
        }
        i += 1;
    }
    count
}

pub fn count_zeros_tuple(chunks: &[(u32, u32)]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < chunks.len() {
        if is_zero(&chunks[i].0) {
            count += 1;
        }
        i += 1;
    }
    count
}

/// The same with a trait method
pub fn foreign<B: Backend>(env: &B, root: &u32, chunks: &[Chunk]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < chunks.len() {
        if !env.same(&chunks[i].root, root) {
            count += 1;
        }
        i += 1;
    }
    count
}

/// The same without a loop
pub fn incr_if_zero(chunks: &[Chunk], i: usize, count: usize) -> usize {
    let mut count = count;
    if is_zero(&chunks[i].root) {
        count += 1;
    }
    count
}
