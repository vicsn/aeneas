//@ [!lean] skip
//@ [lean] subdir=DisplayRef
#![feature(register_tool)]
#![register_tool(verify)]
//! Tests for the Lean models of `Display` for `&T` and for `str`
//! (<https://doc.rust-lang.org/std/fmt/trait.Display.html>), which the implementations of
//! `Display` derived by `thiserror` call.
use core::fmt;

pub struct Inner(pub u32);

impl fmt::Display for Inner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("inner")
    }
}

pub enum Error {
    Wrapped(Inner),
    Other,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            // `e` is a `&Inner`: this uses `Display for &Inner`
            Error::Wrapped(e) => write!(f, "wrapped: {}", e),
            Error::Other => f.write_str("other"),
        }
    }
}

/// Formats a string slice through `Display for str`.
pub fn display_str(s: &str, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Display::fmt(s, f)
}

/// Formats through `Display for &T`.
pub fn display_ref(e: &Inner, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fmt::Display::fmt(&e, f)
}
