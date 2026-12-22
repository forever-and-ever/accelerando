# Dense bitmaps on Linux AArch64

## Hot 8 KiB buffers

For repeatedly used, 64-byte-aligned bitmaps on Graviton5, link
[hot.S](hot.S) and include [hot.h](hot.h):

```c
accelerando_hot_andnot_8192(dst, a, b);  // dst[i] = a[i] & ~b[i]
```

The other operations are `and`, `or` and `xor`. The same span and
alias rules apply as for the counted loop below. The selector tests
address bits only. All four branches establish the same bytewise
result through return. Keep the incumbent if alignment, working set
or size varies outside the [measured envelope](../../evidence/hot).
This is a Boolean pass; it does not maintain a population count.

```sh
bin/accelerando certify hot-mask --elf linked-program
```

To check a custom 1,576-byte selector, use `certify mask --panel`
as below. The [entry layout](../../semantics.md#dispatch-by-address)
is fixed. Each of the four 348-byte loops may use a different valid
order and register allocation.

## Counted loops

Use the declaration in [mask.h](mask.h) and assemble [mask.S](mask.S)
with the same `ACCELERANDO_MASK_BYTES` in both translation units.
The default 8,192 bytes cover 65,536 rows. Call the function on three
16-byte-aligned spans of exactly the chosen size. Sources can overlap.
The destination must be identical to or disjoint from each one.

| Symbol stem | Each output byte |
|---|---|
| `accelerando_and` | A & B |
| `accelerando_or` | A \| B |
| `accelerando_xor` | A ^ B |
| `accelerando_andnot` | A & ~B |

Append the decimal byte count, e.g. `accelerando_xor_8192`. These
replace full overwrites with the indicated operation. Keep caller
checks for length, alignment and aliasing. A pass that counts bits,
combines compressed containers or clears tail bits does more work.
Benchmark the whole caller: [hot and streaming results differ](../../evidence/dense/).

## Generate one

```sh
bin/accelerando emit mask --op xor --bytes 8192 mine.S
bin/accelerando emit mask --op xor --bytes 8192 --order 42 other.S
```

Each output is self-contained GNU assembly. The symbol name includes
the order number. The command checks its linked bytes against the
[Lean generator](../../Accelerando/Results/Dense/Factory.lean) before
writing the file. Orders run from 0 through 20,922,789,887,999.
Alternatively pass all sixteen tile indices as a comma-separated
permutation. The default walks columns of a 4 × 4 array of pairs.
Different orders can have different hardware costs.

## Certify your own panel

```sh
bin/accelerando certify mask --bytes 8192 --elf program
bin/accelerando certify mask --bytes 8192 --elf program --op xor --panel my_xor
```

The first checks for matching stock symbols. The second reads a sized
symbol in a linked ELF64 executable or shared library and generates
a Lean proof for **those bytes**. No candidate code runs. Add `--json`
for the instructions, dispatch and service calendars, bounds and axioms.

Keep MOVZ X3, the three pointer updates, SUBS, B.NE and RET as in
`mask.S`. Inside the loop use 16 LDP Q pairs per source, 32 vector
operations and 16 STP Q pairs. Reorder them and choose registers
freely within the decoder's grammar. Each pair covers 32 bytes at
a multiple of 32 relative to its pointer. Compute each result from
the two corresponding loads. Use V0–V7 and V16–V31; preserve the
operand order even for commutative operations. See
[Panel.lean](../../Accelerando/ISA/AArch64/Panel.lean) for the exact
test. Rejection means the proof did not apply.

[Dense.specialize](../../Accelerando/Results/Dense/Launch.lean) proves
the same minimum interval for every accepted panel and supplies a
joint schedule meeting a finite response deadline. The grammar limits
the automatic **witness** check, not the [competitors](../../semantics.md#competitors-and-observation).
