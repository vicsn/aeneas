//@ [!lean] skip
//@ [lean] known-failure
//! A type argument can hide a mutable borrow. The translation of a generic function does not know
//! the types it is instantiated with, so it has no backward function for such a borrow. Aeneas must
//! reject a call which gives a mutable borrow to a generic function through a type argument.
//!
//! The caller of `pair` expects the value of `y` at the end of the call in the output of `pair`.
//! Without the check, it reads this value from the second field of the pair: `y` is then 0
//! after `set_then_pair`, but it is 7 in Rust.

pub fn pair<T>(_x: T) -> (u32, u32) {
    (0, 0)
}

pub fn set_then_pair(y: &mut u32) {
    *y = 7;
    let _ = pair(&mut *y);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hidden_borrow() {
        let mut y = 0;
        set_then_pair(&mut y);
        assert_eq!(y, 7);
    }
}
