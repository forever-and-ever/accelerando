# 16×16 sum of absolute differences

[Function receipt](../../evidence/sad16.json) · [Assembly](../../kernels/sad/sad16.S) · [Contract](../../semantics.md#motion-estimation)

FFmpeg's `deshake` filter [selects a 16×16 SAD callback](https://github.com/FFmpeg/FFmpeg/blob/ba1c5ca5783518dd70ac9a4d39456f7be247f253/libavfilter/vf_deshake.c#L483)
and [calls it inside the motion search](https://github.com/FFmpeg/FFmpeg/blob/ba1c5ca5783518dd70ac9a4d39456f7be247f253/libavfilter/vf_deshake.c#L182).
For each candidate displacement, the score is the sum of 256 unsigned
pixel differences in absolute value. Lower is a closer match.

## Substitution

On little-endian Linux AArch64 with Advanced SIMD and the
[stated platform conditions](../../semantics.md#aapcs64), the
[header](../../kernels/sad/sad16.h) matches this callback:

```c
#include <libavutil/pixelutils.h>
#include "sad16.h"

av_pixelutils_sad_fn score = av_pixelutils_get_sad_fn(4, 4, 0, NULL);
if (score && use_certified_path)
    score = accelerando_sad16;
```

Use only after the caller has selected the 8-bit, single-candidate
16×16 operation. Keep dispatch, missing-callback handling and fallbacks.
Each pointer addresses row zero. Each signed byte stride leads to the
next row. Sixteen bytes per row must be readable; no padding, alignment,
positive stride or non-overlap assumption is needed. The function reads
exactly those rows, never writes memory and returns the same C `int`
in [0, 65280]. It cannot replace a batched search or a transform score.

## Why 64 transfers

A [read transfer](../../Accelerando/Bounds/Sector.lean) buys one
aligned 16-byte sector for one operand. Thirty-two 16-byte loads touch
at most 64 sectors. Choose disjoint blocks at offsets 4097 and 4609 with
stride 32, all pixels zero. Every row crosses a boundary. Change one
pixel in any of the 64 sectors: zero is no longer a valid answer.
Even a reader that learns an entire sector at once must visit each one.
Allowing overlap or cheaper aligned calls cannot reduce this worst case.

[Lean](../../Accelerando/Results/Sad.lean) derives the lower bound for
adaptive readers from a [local charge law](../../Accelerando/Bounds/Port.lean).
The [witness proof](../../Accelerando/Results/SadKernel.lean) decodes and
steps 268 bytes through return. Each row adds at most 510 to a halfword;
16 rows cannot wrap it. The [instruction slice](../../Accelerando/ISA/AArch64/Pairwise.lean)
is specific to the witness. The proof assumes faithful projection of
hardware execution and accesses. This objective leaves arithmetic free:
64 is neither an instruction count nor a cycle prediction.

## Replay

From the repository root:

```sh
bin/accelerando bounds sad16
clang --target=aarch64-linux-gnu -c kernels/sad/sad16.S -o sad16.o
bin/accelerando certify sad16 --elf sad16.o --json
examples/sad/compare sad16.o
```

Repeat certification on the final unstripped ELF. The optional last
command needs uv and a local FFmpeg build exposing pixel utilities.
It compares the certified bytes in an AArch64 emulator with libavutil,
checks every load and probes preserved registers. It does not time either
implementation. Measure through the filter before enabling dispatch.
