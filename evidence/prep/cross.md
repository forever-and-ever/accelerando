# Can the placement of two equal-count functions reverse the result?

Fix masks **55** (predicted faster) and **c6** (slower), hexadecimal,
selected from the store-order sweep. Use four new guests in ABBA order.
A and B are static executables with the same addresses. At every A64
instruction alignment within a 64-byte line, place the two 156-byte
functions in neighboring slots. B exchanges their bodies. The rest of
the executable text, the call loop and the data addresses stay fixed.

Run all 32 slots at both second-plane offsets on each guest. At each
offset and placement use seven shuffled windows of 131,072 calls after
65,536 warmups per window. Input and rejection rules as in the sweep.
The name in the TSV is the slot: 2k and 2k+1 both enter at 4k modulo
64. On A the even slot holds 55; on B it holds c6.

Test both clocks. Require >1.10× in favor of 55 in **every** matched
alignment, offset and guest, pooling windows per cell. Separately
compare identical virtual addresses across A/B and B/A guest pairs,
reporting the minimum ratio. Those comparisons change guests. Neither
experiment bounds other placements or untested rivals.

| Panel | ELF SHA-256 |
|---|---|
| A | `685a4d6acadc1b37dd194a86adbb49fbe341380e93679bb0e4ef4f9e080028cb` |
| B | `fc24c20ad55bda704dfa92870ae5c1e7777a8e3885bc1c54c5584fc9a18bdb9f` |
