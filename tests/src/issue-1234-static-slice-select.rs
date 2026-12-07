//! Select one of several globals which are static shared references (issue #1234).

const LEFT: &[u8] = b"left";
const RIGHT: &[u8] = b"right";

pub enum Side {
    Left,
    Right,
}

pub fn select(side: Side) -> &'static [u8] {
    let s: &'static [u8] = match side {
        Side::Left => LEFT,
        Side::Right => RIGHT,
    };
    s
}

pub fn select_len(side: Side) -> usize {
    let s: &[u8] = match side {
        Side::Left => LEFT,
        Side::Right => RIGHT,
    };
    s.len()
}

pub fn select_if(b: bool) -> u8 {
    let s = if b { LEFT } else { RIGHT };
    s[0]
}
