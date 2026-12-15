//! Uses a third-party crate, `bytes` (a mock of the crate of the same name), whose items are
//! mapped to the Lean models of a project library (`tests/lean/ThirdPartyModels.lean`) by the list
//! of external names which `lake exe extract_json` generates from it
//! (`tests/external-names/third-party-models.json`).

use bytes::{Buf, BufMut, Bytes};

/// Reads a big-endian `u16` length prefix and checks that the payload is complete.
pub fn read_len(buf: &mut &[u8]) -> Option<u16> {
    if buf.remaining() < 2 {
        return None;
    }
    let hi = buf.get_u8() as u16;
    let lo = buf.get_u8() as u16;
    let len = (hi << 8) | lo;
    if buf.remaining() < len as usize {
        None
    } else {
        Some(len)
    }
}

/// Writes a big-endian `u16` length prefix.
pub fn write_len(out: &mut Vec<u8>, len: u16) {
    out.put_u8((len >> 8) as u8);
    out.put_u8(len as u8);
}

/// Uses an opaque type of the crate and its inherent methods.
pub fn first_or_zero(b: &Bytes) -> u8 {
    if b.is_empty() {
        0
    } else {
        b.first()
    }
}

/// Builds the variants of a modeled type whose declaration holds a trait object, and reads a
/// modeled constant.
pub fn check_len(len: u16) -> Result<u16, bytes::Error> {
    if len == 0 {
        Err(bytes::Error::EndOfBuffer)
    } else if len > bytes::MAX_LEN {
        Err(bytes::Error::Invalid("too long"))
    } else {
        Ok(len)
    }
}
