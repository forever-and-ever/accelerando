# Rust workload screen

These are measurements of prototypes. The [read bound](AsciiBound.lean)
for the 4 KiB ASCII test [`fold16`](blocks.S) is conditional on sector
accounting and replay. On a Ryzen 9 3900XT,
the [adapter](strike.rs) took 91–93 cycles instead of 404–413 on a
4 KiB ASCII string. Decoding a Protobuf `StringValue` gave
**1.80–1.88× over stock** and **1.08–1.18× over an existing SIMD option**.

## US rollout screen

Rank by electricity avoided at fixed useful output. For each deployment,
multiply eligible bytes/s by the **net** cycles saved per byte through
the caller. Divide by core Hz and multiply by marginal facility watts per
busy core. Include dispatch, fallbacks and losses. Count the same work once.

One scenario for US AVX2 deployments, using 3 GHz and 10 W including
cooling. **Traffic is a guess**, already restricted to applicable calls
on the slower path. Move any row two decades either way. The last column
is how much eligible traffic would have to exist for that row alone to save
one millionth of US retail electricity.

| Rank | Operation | Assumed GB/s | Cycles saved/B | Average saved | GB/s for 1 ppm |
|---:|:---|---:|---:|---:|---:|
| 1 | Long ASCII strings through `str::from_utf8` | 1,000 | 0.08 | ~300 W | 1,700,000 |
| 2 | `serde_json` string escaping inside `to_vec` | 100 | 0.3 | ~100 W | 460,000 |
| 3 | `base64` standard padded decode, bulk | 10 | 1.7 | ~60 W | 82,000 |
| 4 | `hex::encode` on 32-byte identifiers | 1 | 16 | ~50 W | 8,700 |

The scale reference is [Datadog’s 100 trillion events/day](https://www.datadoghq.com/blog/engineering/husky-query-architecture/).
At a hypothetical 1 kB per event, one pass is about 1 TB/s. Use that
order for validation across many Rust callers, a tenth for one serializer,
a hundredth for embedded binary and a thousandth for identifiers.
This is a workload analogy; Datadog reports neither US Rust traffic nor
these fractions. JSON assumes half text-heavy and half neutral. The
other rows round measured savings. For a real deployment replace these
priors with profiled bytes by length, alignment, text mix and implementation.

At 1 TB/s of validation, **5 GB/s of hex ties it**. Just 60 GB/s of bulk
Base64 would beat both. Count the improvement over the deployed version:
if the UTF-8 incumbent is already `simdutf8`, the direct 4 KiB saving
falls to ~0.01 cycle/B, about 35 W at that same volume.

[US retail electricity sales](https://www.eia.gov/energyexplained/electricity/electricity-in-the-us-generation-capacity-and-sales.php)
were 4,058 TWh in 2025. 0.0001% is 4.06 GWh/year, or 463 kW, about 46,000
continuously busy cores at the assumed marginal draw. Cycles are measured;
joules are not. Freed capacity only saves power if load falls or machines
can be consolidated.

## Production CPUs

Test AVX2 first on [EPYC Milan and Xeon Ice Lake](https://docs.cloud.google.com/compute/docs/general-purpose-machines):
the same instruction bytes run on both, but their clocks need separate
calibration. Next try AArch64 NEON on [Graviton3](https://aws.amazon.com/ec2/instance-types/m7g/).
The sector proof can be adapted; the implementation and price must be
checked again. Both builds below ran on Zen 2. No server was measured.

## Replacement decision

[Prost 0.14.4](https://github.com/tokio-rs/prost/blob/13646cde7eab75c81b3047767aa0a86e7dbecf12/prost/src/encoding.rs#L596)
copies the string field, validates it, then disarms its drop guard. The
trial changes just the validator call and links each variant separately.
The validator still returns a borrowed `&str` or `std::str::Utf8Error`.

* A successful block is all ASCII. It ends on a scalar boundary, so only
  the suffix needs validation. On the first failed block, include that
  entire block in the suffix: non-ASCII need not be invalid.
* [`simdutf8::compat`](https://docs.rs/simdutf8/0.1.5/simdutf8/compat/fn.from_utf8.html)
  validates that suffix. On error, recheck the original slice with `std`
  to recover its exact error type and offsets. Small inputs use `std`.
* The trial targets x86-64 Linux with runtime AVX2 detection. Only
  16-byte-aligned 4 KiB blocks use `fold16`. Other alignments use `fold32`,
  with a full-width first load. No padding or reads past either end.

Median paired elapsed speedups over stock, **generic / x86-64-v3**
compilation on the same Zen 2. The control is `simdutf8::compat` with
standard error recovery. Protobuf cases include allocation and copying.

| Work | SIMD control | With ASCII path |
|:---|---:|---:|
| Validate 4 KiB ASCII | 3.04 / 2.98 | 4.43 / 4.44 |
| Decode 4 KiB ASCII `StringValue` | 1.76 / 1.53 | 1.88 / 1.80 |
| Decode 100 tweet texts | 3.34 / 3.28 | 3.24 / 3.14 |
| Decode 4 KiB ending in `é` | 1.80 / 1.54 | 1.52 / 1.43 |
| Validate 128 B ASCII | 0.89 / 0.82 | 0.78 / 0.73 |

Target long ASCII-heavy fields. A 1.8× speedup needs 1.13% of original
CPU time in the accelerated operation to cut total CPU time by 0.5%.
The tweet result favors the existing library. Profile short fields and
late non-ASCII before enabling the extra scan.

## ASCII block: remaining proof obligations

The function tests **a 4,096-byte block for ASCII**, on any input starting
at a multiple of 16. Return 1 in AL iff every high bit is clear. No writes.
Allow ordinary input reads only, no prior information about contents.
Use worst-case hot-v1 price across contents and both alignments.

1. On an all-ASCII input, any unobserved byte can become `0xff` without
   changing the execution. The predicate must change. At address 16 mod 32
   the input touches **129 distinct sectors**, requiring at least
   ⌈129/2⌉ = **65 cycles**. The proof needs sector identity in the
   observation model: arbitrary groups of 32 bytes would only give 64.
2. Read the first 16 bytes and last 32, then 127 consecutive 32-byte
   vectors starting at the first 32-byte boundary at or after the input.
   The initial gap is 0 or 16, the final gap 32 or 16. OR ignores overlap.
   Extract the high bits of the combined vector and test for zero.
3. The [hand-translated trace](Forecast.lean) has 129 or 130 read
   transfers, 184 instructions and a span of 43. Both alignments cost 65.
   Next: certify the 159 bytes from `fold16` to `fold16_end` and refine
   adaptive reads to sectors. The [abstract scans](../examples/scans.md)
   have tight probe bounds. Neither this assembly nor a complete UTF-8
   validator has a cycle certificate.

[Direct calls](direct.tsv), median core cycles per block, including return:

| Address mod 32 | Plain loop | `fold16` | hot-v1 for `fold16` |
|---:|---:|---:|---:|
| 0 | 68.03 | 68.03 | 65 |
| 16 | 103.96 | 69.27 | 65 |

The plain loop reads 128 vectors relative to the input. At offset 16
hot-v1 predicts 128 cycles, missing the 1.2× target. The Rust harness
also adds dispatch: its generic offset-zero `fold16` median was 87 cycles.
Keep the model check separate from the caller measurement.

## Other routes

* **JSON.** [`format_escaped_str_contents`](https://github.com/serde-rs/json/blob/fb0e0849a5f39efdf2847519d762fd130ec9f290/src/ser.rs#L2079)
  needs byte values 0–31, 34 and 92. Unsigned saturating subtraction of
  31 maps these to 0, 3 and 61, the only fixed points of the
  [shuffle](escape.rs). Skip only clean bytes; retain fragment boundaries,
  escape callbacks and the first writer error. On the full Twitter document
  this gave 1.22 / 1.16× versus 1.45 / 1.33× for
  [portable PR #1366](https://github.com/serde-rs/json/pull/1366).
  On the text fields alone it won, but dense escaping regressed.
  See the separate [EPYC trials](../evidence/json/) for the certified
  AVX-512 scanner and private output buffer.
* **Base64.** In [0.23.1](https://github.com/marshallpierce/rust-base64/blob/069bf7067b949f5c0a92b6ceb82492920502f2c2/src/engine/simd.rs#L502),
  cache `Simd::standard(PAD)` instead of `STANDARD` for the same alphabet
  and padding. Valid 4 KiB decodes gained 4.76 / 4.83×. The 32-byte case
  lost. Check malformed input handling separately. No new kernel needed.
* **Hex.** [`const_hex::encode`](https://github.com/DaniPopes/const-hex/blob/980ebbab9b8841b322fb75b44e5e42fbe51cd9aa/src/lib.rs#L262)
  and [`hex::encode`](https://github.com/KokaKiwi/rust-hex/blob/b2b4370b5bf021b98ee7adc92233e8de3f2de792/src/lib.rs#L259)
  both take `AsRef<[u8]>` and return two lowercase digits per byte,
  high nibble first. The existing alternative gained 6.11–7.58× on
  32-byte arrays and 3.33–3.34× through the
  [`serde_with` adapter](https://github.com/jonasbb/serde_with/blob/d32ab8afca00a5cb56bf522de7340217f8661748/serde_with/src/hex.rs#L107)
  and JSON. Our [multiply and shuffle](nibble.rs) did not beat it
  through that adapter. The aligned `mul8` loop took 512 cycles against
  hot-v1’s 256. Revisit vector execution costs before proving it.

## Replay

`./run` summarizes [generic.tsv](generic.tsv); `./run v3.tsv` and
`./run direct.tsv` select the other recordings. Each row contains the
case, bytes per call, round, arm, calls, batch user cycles and elapsed ns.
The [harness](bench.rs) checks equal results, then runs all arm orders
over 18 rounds on one Slurm timing worker. Positive cycle deltas favor
the replacement. Inputs are prepared outside the timed calls. Slurm
isolates one cache domain, not package power or DRAM. Another timing
job was running before the generic build; exact overlap is unknown.

| Case | Arm 0 | Arm 1 | Arm 2 |
|:---|:---|:---|:---|
| `builtin` | `[u8]::is_ascii` | `fold16` | |
| `ascii` | `eight` | `fold16` | `fold32` |
| `validate`, `utf8`, `prost` | `std` | `compat` | `strike` |
| `tile` | `mul4` | `mul8` | `shift8` |
| `json` | `serde_json` | PR #1366 | `clean_run` |
| `fixed`, `wire`, `hex` | `hex` | `const-hex` | `nibble` |
| `b64` | `STANDARD` | `Simd` | |

`builtin`, `ascii` and `validate` suffixes are offsets mod 32.
`json` counts encoded bytes, `b64` and hex count raw bytes. `fixed`
uses arrays and `wire` serializes them as hex strings to JSON.
`prost` decodes `google.protobuf.StringValue`. Named inputs are the
[Serde benchmark files](https://github.com/serde-rs/json-benchmark/tree/17b13dd2d7a5e5fdd5594e847077932f955b5e2b/data);
`texts` uses 100 status texts. Whole-file Protobuf cases put the entire
file in one string. These are controlled workloads, not fleet traces.

Rebuild on the original Linux host with uv, rustc 1.100.1, the cached
crates, GCC, Slurm, user cycle counters and `gh`. Measurement fetches
three pinned inputs and the pinned comparator, checks their SHA-256s,
then builds disposable crate copies offline. Run from this directory:

```sh
./run --measure generic /tmp/generic-new.tsv
./run --measure v3 /tmp/v3-new.tsv
```

For the direct loop and hot-v1 forecasts:

```sh
set -eu
bulk=$HOME/.local/libexec/cpu-lanes
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
"$bulk" gcc -O3 -Wall -Wextra -Werror direct.c blocks.S -o "$tmp/direct"
srun --partition=timing --exact --ntasks=1 --cpus-per-task=1 --cpu-bind=threads \
    --mem=512M --time=00:02:00 "$tmp/direct" > "$tmp/counts.tsv"
./run "$tmp/counts.tsv"
(cd .. && lake build && lake env lean --run impact/Forecast.lean)
```
