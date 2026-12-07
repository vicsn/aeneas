//@ [!lean] skip
//! Early returns inside of loops which also contain breaks, when the return of
//! the function comes after the blocks enclosing the loop (for instance after
//! a `?` or an `if`). This used to fail with "Early returns inside of loops are
//! not supported yet".

pub enum Error {
    Inconsistent,
}

fn count(s: &[Vec<u8>]) -> Result<usize, Error> {
    if s.len() == 0 {
        Err(Error::Inconsistent)
    } else {
        Ok(s.len())
    }
}

/// A loop with a return after an earlier `?` exit.
pub fn check_padding(shards: &[Vec<u8>]) -> Result<usize, Error> {
    let n = count(shards)?;
    let mut d = n;
    for shard in shards {
        if d >= shard.len() {
            d -= shard.len();
            continue;
        }
        if shard[d] != 0 {
            return Err(Error::Inconsistent);
        }
        d = 0;
    }
    if d == 1 {
        return Err(Error::Inconsistent);
    }
    Ok(n)
}

/// A loop with a return and a break, inside an `if` followed by statements
/// which contain a return.
pub fn sum_in_branch(v: &[u32], b: bool) -> u32 {
    let mut s = 0u32;
    if b {
        for x in v {
            if *x == 0 {
                return 0;
            }
            if *x > 10 {
                break;
            }
            s = s.wrapping_add(*x);
        }
        s = s.wrapping_add(1);
    }
    if s > 100 {
        return 100;
    }
    s
}

/// Same as above, with a `while` loop and a match.
pub fn find_in_option(v: Option<&[u32]>, x: u32) -> Option<usize> {
    let mut i = 0;
    match v {
        Some(v) => {
            while i < v.len() {
                if v[i] == x {
                    return Some(i);
                }
                if v[i] > x {
                    break;
                }
                i += 1;
            }
        }
        None => {}
    }
    if i == 0 { None } else { Some(i) }
}
