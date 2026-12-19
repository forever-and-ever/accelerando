# Byte scans

Two real callers need different answers from nearly the same loop.

| Caller | Match | Result for a slice of length n |
|---|---|---|
| [JSON string escaping](https://github.com/serde-rs/json/blob/fb0e0849a5f39efdf2847519d762fd130ec9f290/src/ser.rs#L2079) | Byte < 32, quote or backslash | First matching offset, or n |
| [ASCII shortcut in UTF-8 validation](../impact/README.md#replacement-decision) | Byte ≥ 128 | True iff no match |

On a miss, changing any byte to a match must change the result. The
[least determining set](../Accelerando/Specs/Scan.lean) consists of
exactly the aligned sectors intersecting the slice. For a nonempty
slice at b and width w these run from ⌊b/w⌋ to ⌊(b+n−1)/w⌋ inclusive.
For n = 0 the set is empty. No scan may fetch padding.

[Scan.jsonOptimal and Scan.asciiOptimal](../Accelerando/Results/Scan.lean)
prove **n input byte probes** optimal in the worst case. The reader may
exit at any hit. Its trace depends on the data. The same sector theorem
gives the [conditional 65-cycle floor](../impact/AsciiBound.lean)
for a particular 4 KiB alignment and service rate.

## Integration boundary

- JSON: skip only the clean prefix. Resume at the matching byte with the
  original fragment and escape callbacks, preserving writer errors. Compare
  on whole documents. The [x86-64 function and inline region](json/)
  use AVX-512 byte masks. Both have a read-window minimum for each
  length and first hit in their contracts.
- UTF-8: an ASCII prefix ends on a scalar boundary. Pass the entire
  unconfirmed suffix to the normal validator and preserve error offsets
  relative to the original slice. Non-ASCII is not itself an error.

Unit probes, aligned sectors and unaligned read windows are different
objectives. None establishes a cycle optimum.
