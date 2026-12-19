# RAID-5 page reconstruction

Recover any missing page of a five-member stripe. Each output byte is
the XOR of the corresponding bytes in the four surviving pages.

Minimum **worst-case model cycles** under two different contracts:

| Target | ISA | [Function](../../semantics.md#function-contract) | Inline region |
|---|---|---:|---:|
| [Zen 2 hot-v4](zen2.md) | x86-64 AVX2 | [257](../../evidence/function.json) | [256](../../evidence/raid5.json) |
| [Neoverse V3 hot-v4](neoverse.md) | AArch64 Advanced SIMD | [436](../../evidence/aarch64/function.json) | [436](../../evidence/aarch64/rendezvous.json) |
| [Neoverse V2 hot-v3](neoverse.md) | AArch64 Advanced SIMD | [544](../../evidence/aarch64/function.json) | [544](../../evidence/aarch64/rendezvous.json) |

A function owes the caller the result, the ABI-preserved state and a
normal return. It can use scratch registers, spills, tables and helpers.
An inline region must fall through with additional live registers intact.
The [operational transfer](../../Accelerando/Results/Raid5/Transfer.lean)
covers the function class without requiring the same instructions as the
witness. Linking physical execution to the model remains an assumption.

All use the same [specification](../../Accelerando/Specs/Raid5.lean)
and [sensitivity proof](../../Accelerando/Results/Raid5/Bounds.lean).
Transfer widths and rates belong to the [models](../../semantics.md).
Cycles on different processors are not units of equal duration.

The two Neoverse targets share one implementation. Their lower bounds
also charge 256 output transfers on a hard input. The [V3 hot-v1 pilot](neoverse-v3.md)
certifies a different region under a clock that missed its accuracy target.

Run commands from the repository root.
