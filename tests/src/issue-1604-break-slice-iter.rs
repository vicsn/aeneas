//@ [!lean] skip
//! Regression test for issue https://github.com/AeneasVerif/aeneas/issues/1604
//! A `break` inside a `for` loop over a slice iterator used to trigger an
//! internal error when joining the break contexts: the mutable borrow of the
//! iterator, which contains a shared borrow, was still alive at the breaks.

pub fn sum_until(what: &[u32], count: u32) -> u32 {
    let mut n = 0u32;
    for v in what {
        if n >= count {
            break;
        }
        n = n.wrapping_add(*v);
    }
    n
}

pub fn total_len_until(shards: &[Vec<u8>], max: usize) -> usize {
    let mut t = 0usize;
    for shard in shards {
        if t >= max {
            break;
        }
        t = t.saturating_add(shard.len());
    }
    t
}

pub fn first_zero(s: &[u8]) -> Option<usize> {
    let mut i = 0;
    let mut found = false;
    for x in s.iter() {
        if *x == 0 {
            found = true;
            break;
        }
        i += 1;
    }
    if found { Some(i) } else { None }
}
