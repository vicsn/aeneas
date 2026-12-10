//@ [!lean] skip
//! Loops which we exit with a `break`

pub struct Cursor<'a> {
    values: &'a mut Vec<u32>,
    pos: usize,
}

impl<'a> Cursor<'a> {
    pub fn next(&mut self) -> Option<&u32> {
        if self.pos < self.values.len() {
            let i = self.pos;
            self.pos += 1;
            Some(&self.values[i])
        } else {
            None
        }
    }

    pub fn finish(&mut self) {
        self.values.push(0);
    }
}

pub fn loop_match_break(s: &[u32]) -> u32 {
    let mut it = s.iter();
    let mut sum = 0u32;
    loop {
        match it.next() {
            Some(v) => sum = sum.wrapping_add(*v),
            None => break,
        }
    }
    sum
}

pub fn loop_match_break_cursor(values: &mut Vec<u32>) -> u32 {
    let mut cursor = Cursor { values, pos: 0 };
    let mut sum = 0u32;
    loop {
        match cursor.next() {
            Some(v) => sum = sum.wrapping_add(*v),
            None => break,
        }
    }
    cursor.finish();
    sum
}

pub fn while_break(s: &[u32], max: u32) -> usize {
    let mut i = 0;
    while i < s.len() {
        if s[i] > max {
            break;
        }
        i += 1;
    }
    i
}

/// The break is not the last statement of its branch, and there are
/// statements after the loop
pub fn while_break_continuation(s: &[u32], max: u32) -> u32 {
    let mut i = 0;
    let mut sum = 0u32;
    while i < s.len() {
        if s[i] > max {
            sum = 0;
            break;
        }
        sum = sum.wrapping_add(s[i]);
        i += 1;
    }
    sum.wrapping_add(1)
}

pub fn loop_break_value(s: &[u32]) -> usize {
    let mut i = 0;
    let found = loop {
        if i >= s.len() {
            break None;
        }
        if s[i] == 0 {
            break Some(i);
        }
        i += 1;
    };
    match found {
        Some(i) => i,
        None => s.len(),
    }
}

/// The loop condition calls a function on a temporary which contains a
/// borrow (the `while` desugars to a loop with a break): the temporary must
/// be dead when we join the contexts at the breaks.
pub fn while_is_some(values: &mut Vec<u32>) {
    let mut cursor = Cursor { values, pos: 0 };
    while cursor.next().is_some() {}
    cursor.finish();
}

pub fn while_let_some(values: &mut Vec<u32>) -> u32 {
    let mut cursor = Cursor { values, pos: 0 };
    let mut sum = 0u32;
    while let Some(v) = cursor.next() {
        sum = sum.wrapping_add(*v);
    }
    cursor.finish();
    sum
}
