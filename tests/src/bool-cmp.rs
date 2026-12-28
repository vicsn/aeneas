//@ [!lean] skip
//! Regression test: comparison operators ([<], [<=], [>=], [>]) applied to
//! booleans.

pub fn le(a: bool, b: bool) -> bool {
    a <= b
}

pub fn lt(a: bool, b: bool) -> bool {
    a < b
}

pub fn ge(a: bool, b: bool) -> bool {
    a >= b
}

pub fn gt(a: bool, b: bool) -> bool {
    a > b
}

/// Regression test: a comparison at the end of a branch whose value is bound
/// by a monadic let-binding. In Lean, the expected type of the bound
/// expression is not known, so the binding needs a type annotation: without
/// it, Lean infers `Result Prop` for the `if` and rejects the function.
pub fn le_in_if(count: u64, limit: u64, len: usize, steps: usize) -> bool {
    let done = if count == limit { true } else { len <= steps };
    if done {
        count == limit || len <= steps
    } else {
        true
    }
}

/// Same as [le_in_if], with a `match`.
pub fn lt_in_match(x: Option<u32>, a: usize, b: usize) -> bool {
    let small = match x {
        None => true,
        Some(_) => a < b,
    };
    if small { a != b } else { false }
}

/// Same as [le_in_if], with a pattern which is not a variable: Lean accepts
/// no type ascription there, so we annotate the bound expression.
pub fn le_in_tuple(count: u64, limit: u64, a: usize, b: usize) -> (bool, usize) {
    let (le, max) = if count == limit { (true, a) } else { (a <= b, b) };
    if le { (le, max) } else { (false, a) }
}
