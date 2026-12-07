//! Loops whose entry context contains a mutable loan where the context at the
//! end of an iteration contains a shared loan, or conversely.

/// Issue #1513
pub fn write_then_loop(x: u32) -> u32 {
    let mut w = [0u32; 2];
    w[0] = x;
    let mut s = 0;
    let mut j = 0;
    while j < 2 {
        s += w[j];
        j += 1;
    }
    s
}

pub const ORDER: usize = 16;

pub fn write_then_loop_mut(exp: &mut [u16; ORDER], log: &mut [u16; ORDER]) {
    exp[0] = 15;
    log[0] = 0;
    let mut i = 0;
    while i < ORDER {
        let p = log[i];
        log[i] = exp[p as usize % ORDER];
        i += 1;
    }
}
