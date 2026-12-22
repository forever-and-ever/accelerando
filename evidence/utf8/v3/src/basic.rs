//! Borrow strings without computing the location of a validation error.

use core::{fmt, str};

use crate::is_valid;

/// The input was not valid UTF-8.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Utf8Error;

impl fmt::Display for Utf8Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("invalid utf-8 sequence")
    }
}

impl core::error::Error for Utf8Error {}

/// Borrows the original slice as a string.
///
/// # Errors
///
/// Returns [`Utf8Error`] on invalid UTF-8.
#[inline]
pub fn from_utf8(bytes: &[u8]) -> Result<&str, Utf8Error> {
    borrow(bytes, false)
}

/// Like [`from_utf8`], using [`crate::is_valid_dense`] for multibyte text.
///
/// # Errors
///
/// Returns [`Utf8Error`] on invalid UTF-8.
#[inline]
pub fn from_utf8_dense(bytes: &[u8]) -> Result<&str, Utf8Error> {
    borrow(bytes, true)
}

#[inline]
fn borrow(bytes: &[u8], dense: bool) -> Result<&str, Utf8Error> {
    let valid = if dense {
        crate::is_valid_dense(bytes)
    } else {
        is_valid(bytes)
    };
    if valid {
        // SAFETY: the accepted bytes are still immutably borrowed.
        Ok(unsafe { str::from_utf8_unchecked(bytes) })
    } else {
        Err(Utf8Error)
    }
}

/// Borrows the original mutable slice as a string.
///
/// # Errors
///
/// Returns [`Utf8Error`] on invalid UTF-8 without changing any byte.
#[inline]
pub fn from_utf8_mut(bytes: &mut [u8]) -> Result<&mut str, Utf8Error> {
    if is_valid(bytes) {
        // SAFETY: the exclusive borrow has not changed since validation.
        Ok(unsafe { str::from_utf8_unchecked_mut(bytes) })
    } else {
        Err(Utf8Error)
    }
}
