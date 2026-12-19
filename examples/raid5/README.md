# RAID-5 page reconstruction

Recover any missing page of a five-member stripe. Each output byte is
the XOR of the corresponding bytes in the four surviving pages.

| Replacement contract | ISA | Price | Read transfers |
|---|---|---:|---:|
| [Zen 2](zen2.md) | x86-64 AVX2 | 256 cycles | 512 × 32 B |
| [Neoverse V3 hot-v4](neoverse.md) | AArch64 Advanced SIMD | 436 cycles | 1,024 × 16 B |
| [Neoverse V2 hot-v3](neoverse.md) | AArch64 Advanced SIMD | 544 cycles | 1,024 × 16 B |

All use the same [specification](../../Accelerando/Specs/Raid5.lean)
and [sensitivity proof](../../Accelerando/Results/Raid5/Bounds.lean).
Transfer widths and rates belong to the [models](../../semantics.md).
Cycles on different processors are not units of equal duration.

The two Neoverse targets share one implementation. Their lower bounds
also charge 256 output transfers on a hard input. The [V3 hot-v1 pilot](neoverse-v3.md)
certifies a different region under a clock that missed its accuracy target.

Run commands from the repository root.
