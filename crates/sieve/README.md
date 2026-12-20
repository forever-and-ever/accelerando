# accelerando-sieve

For long, usually ASCII records on Linux `AArch64` with SVE. No dependencies.

```rust
use accelerando_sieve::{from_utf8, is_ascii};

let record = b"host=example.org";
assert!(is_ascii(record));
assert_eq!(from_utf8(record)?, "host=example.org");
# Ok::<(), core::str::Utf8Error>(())
```

`from_utf8` preserves the standard error type and its prefix and error lengths. If a later
byte is non-ASCII it can scan the input twice. Keep the standard validator
for multilingual or untrusted traffic unless your own caller wins.

Below 2,816 bytes or without SVE the functions use the standard operations.
An early high bit in
the first 64 bytes rejects ASCII before dispatch. The default `std`
feature enables runtime CPU detection. Without it, the
SVE path requires a compile-time SVE target. No alignment or padding needed.

[Replay](https://github.com/forever-and-ever/accelerando) with
`bin/accelerando certify sieve --elf PATH` before stripping the linked
Linux executable. The time theorem covers the standalone 424-byte scanner,
not the UTF-8 adapter. Check the [caller results](../../evidence/sieve/)
before adopting it.
