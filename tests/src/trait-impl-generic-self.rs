//@ [!lean] skip
//! Trait implementation methods which refer to their own implementation, for
//! instance by giving `self` to a generic function bounded by the implemented
//! trait. The method must be extracted before the implementation.
pub trait Butterflies {
    fn xor(&mut self, x: usize, y: usize);
    fn quad(&mut self, pos: usize, dist: usize);
}

pub fn two_layers<S: Butterflies>(s: &mut S, pos: usize, dist: usize) {
    s.xor(pos + dist, pos);
    s.xor(pos + 2 * dist, pos);
}

/// A generic function with a loop
pub fn layers<S: Butterflies>(s: &mut S, n: usize) {
    let mut i = 0;
    while i < n {
        s.xor(i + 1, i);
        i += 1;
    }
}

/// A recursive generic function
pub fn rec_layers<S: Butterflies>(s: &mut S, n: usize) {
    if n > 0 {
        s.xor(n, 0);
        rec_layers(s, n - 1)
    }
}

pub struct Elements {
    pub data: Vec<u16>,
}

impl Butterflies for Elements {
    fn xor(&mut self, x: usize, y: usize) {
        let v = self.data[y];
        self.data[x] ^= v;
    }

    fn quad(&mut self, pos: usize, dist: usize) {
        two_layers(self, pos, dist);
        layers(self, pos);
        rec_layers(self, dist);
    }
}

pub fn run<S: Butterflies>(s: &mut S, n: usize) {
    let mut i = 0;
    while i < n {
        s.quad(i, 1);
        i += 1;
    }
}

pub fn run_elements(e: &mut Elements, n: usize) {
    run(e, n);
}

/// Generic implementations
pub trait Value {
    fn value(&self) -> u32;
}

impl Value for u32 {
    fn value(&self) -> u32 {
        *self
    }
}

pub trait Sum {
    fn get(&self, i: usize) -> u32;
    fn sum(&self) -> u32;
}

pub fn sum2<T: Sum>(x: &T) -> u32 {
    x.get(0).wrapping_add(x.get(1))
}

pub struct Pair<T> {
    pub a: T,
    pub b: T,
}

impl<T: Value> Sum for Pair<T> {
    fn get(&self, i: usize) -> u32 {
        if i == 0 {
            self.a.value()
        } else {
            self.b.value()
        }
    }

    fn sum(&self) -> u32 {
        sum2(self)
    }
}

pub fn pair_sum(p: &Pair<u32>) -> u32 {
    p.sum()
}
