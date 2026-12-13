//@ [!lean] skip
//! A loop leaves unchanged the region abstractions of calls made before it, which may hold ended
//! shared loans and ended projectors: matching the contexts of the loop must accept them.

/// The pattern `&first` copies through the shared borrow that `split_first` returns, which ends
/// one of the loans of the abstraction of the call.
pub fn ended_shared_loan<I: Iterator<Item = u64>>(locations: &[u64], peaks: I) -> Option<usize> {
    let Some((&_first, _rest)) = locations.split_first() else {
        return None;
    };
    let mut n = 0;
    let mut remaining = locations;
    for pos in peaks {
        remaining = &remaining[pos as usize..];
        n += 1;
    }
    Some(n + remaining.len())
}

/// The first loop ends the projectors of the abstraction of its last call to `next`.
pub fn loop_after_loop(locations: &[u64], peaks: &[u64]) -> Option<usize> {
    let mut previous = 0;
    for &loc in locations {
        if loc < previous {
            return None;
        }
        previous = loc;
    }
    let mut n = 0;
    let mut remaining = locations;
    for &pos in peaks {
        let (selected, rest) = remaining.split_at(remaining.partition_point(|loc| *loc < pos));
        remaining = rest;
        n += selected.len();
    }
    Some(n)
}
