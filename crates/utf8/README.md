# accelerando-utf8

Validate a byte slice or borrow it as a string. No dependencies, padding,
or alignment requirements.

```rust
use accelerando_utf8::{basic, from_utf8, is_valid};

let field = "東京🦀".as_bytes();
assert!(is_valid(field));
assert_eq!(basic::from_utf8(field), Ok("東京🦀"));
assert_eq!(from_utf8(b"a\xff").unwrap_err().valid_up_to(), 1);
```

Use `from_utf8` in place of `core::str::from_utf8` when you need the
same result type. It reruns the standard validator on rejection.
For a validity check use `is_valid`; for a string without detailed
errors use `basic::from_utf8`. These paths can read the entire input
even on an early error.

On Linux x86-64, the default `std` feature detects AVX2 at runtime.
Without it, the SIMD path requires AVX2 at compile time. Other targets
and slices below 32 bytes use the standard library.
