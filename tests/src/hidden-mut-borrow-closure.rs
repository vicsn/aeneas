//@ [!lean] skip
//@ [lean] known-failure
//! A closure which captures a variable by mutable borrow hides this borrow in its type. Aeneas must
//! reject a call which gives such a closure to a generic function: the translation of the generic
//! function has no backward function for the borrow, so the caller can not get the new value of
//! the variable.

pub fn apply<F: FnMut(u32) -> u32>(mut f: F) -> u32 {
    f(2)
}

pub fn add_twice(mut n: u32) -> u32 {
    let r = apply(|a| {
        n += a;
        n
    });
    r + n
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hidden_borrow() {
        assert_eq!(add_twice(1), 6);
    }
}
