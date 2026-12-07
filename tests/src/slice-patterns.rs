//! Slice patterns read the length of the slice through the metadata of the
//! pointer to the slice.

pub fn singleton(s: &[u32]) -> u32 {
    let [x] = s else {
        return 0;
    };
    *x
}

pub fn singleton_pair(s: &[(u64, u32)]) -> u32 {
    let [(_, e)] = s else {
        return 0;
    };
    *e
}

pub fn sum_two(v: &[u8]) -> u8 {
    match v {
        [a, b] => a.wrapping_add(*b),
        _ => 0,
    }
}

/// The index of the last element is computed with a subtraction whose
/// overflow is undefined behavior.
pub fn first_last(v: &[u8]) -> u8 {
    match v {
        [] => 0,
        [x] => *x,
        [x, .., y] => x.wrapping_add(*y),
    }
}

pub fn set_singleton(s: &mut [u32]) {
    if let [x] = s {
        *x = 1;
    }
}
