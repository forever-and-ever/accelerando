# accelerando-widen

Widen a slice of integers without changing their values. Supports all twelve
pairs from 8, 16 or 32 bits to a wider type of the same signedness through 64 bits.

```rust
use accelerando_widen::{convert_latin1_to_utf16, widen};

let mut text = [0_u16; 2];
convert_latin1_to_utf16(b"n\xBA", &mut text);
assert_eq!(text, [110, 186]);

let mut samples = [0_i32; 3];
widen(&[-32768_i16, 0, 32767], &mut samples);
assert_eq!(samples, [-32768, 0, 32767]);
```

On little-endian 64-bit Linux `AArch64`, 2,048 bytes or more of output
can take the SVE path. The default `std` feature enables runtime detection.
Without it this path requires a compile-time SVE target. The fallback
uses `From`. No dependencies.

Replay with `bin/accelerando certify widen --elf PATH` before stripping
the linked executable. The time theorem covers the 240-byte functions;
the [caller tests](../../evidence/widen/) include dispatch and allocation.
The reusable-buffer comparisons passed. Allocating a vector or streaming
through a larger working set can lose the gain.
