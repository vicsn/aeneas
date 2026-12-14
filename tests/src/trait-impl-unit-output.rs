//@ [!lean] skip
//! The implementation of a trait method whose output is a type parameter of
//! the trait, instantiated with unit: the implementation has the type of the
//! method in the trait, which doesn't eliminate the unit output.

pub trait Step<T> {
    fn step(&mut self) -> T;
}

pub struct Counter {
    pub n: u32,
}

impl Step<()> for Counter {
    fn step(&mut self) {
        self.n = self.n.wrapping_add(1);
    }
}

impl Step<u32> for u32 {
    fn step(&mut self) -> u32 {
        *self = self.wrapping_add(1);
        *self
    }
}

pub fn step_generic<S: Step<()>>(s: &mut S) {
    s.step()
}

pub fn step_counter(c: &mut Counter) {
    step_generic(c);
    c.step();
}
