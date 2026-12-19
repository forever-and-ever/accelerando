# JSON escape scan

[132-byte function](../../kernels/json/scan.S) · [72-byte inline region](../../kernels/json/short.S) · [Rust adapter](../../kernels/json/scan.rs) · [Receipt](../../evidence/json-prefix.json) · [Serializer trials](../../evidence/json/)

Find the first byte below 32, double quote or backslash. Return the length
if none. This scans **unescaped string contents**, not encoded JSON.

On an EPYC 9R45, the patch delivered **48–52% more throughput** than
serde_json 1.0.157 on the Twitter document and **5.5–11.5% more** than
[PR #1366](https://github.com/serde-rs/json/pull/1366). Canada took
up to 2.95% longer than stock. Use the [measurements](../../evidence/json/)
to choose a workload, not to predict application savings.

## Use in serde_json 1.0.157

From the consuming workspace, with the release in Cargo’s crates.io cache:

```sh
cargo fetch --locked
python3 /path/to/accelerando/examples/json/prepare.py vendor/serde_json
```

The [installer](prepare.py) checks the archive digest, requires a new
directory and leaves the cache alone. Supply `--archive PATH` for a
nonstandard cache. Use Python 3.12 or later.

In the workspace’s root `Cargo.toml`:

```toml
[patch.crates-io]
serde_json = { path = "vendor/serde_json" }
```

Run `cargo tree -i serde_json` and check that it selects the local copy.
Commit the updated lockfile with the patch.
Keep the generated library with its upstream licenses. No Lean dependency
or API change. Test the release build against the original application.

**Replacement argument.** The predicate agrees with the original escape
table. Every hit is ASCII, so it starts and ends at UTF-8 boundaries.
The [writer](writer.rs) skips only clean bytes and emits exactly the
same nonempty fragments. The original code selects the escape kind and
propagates the first error. Early hits select scalar processing to avoid
restarting SIMD between adjacent escapes.

For compact `to_vec` and `to_string`, a [private sink](sink.rs)
extends the same vector by the entire byte slice on each write.
This assumes serialization does not inspect the concrete writer type.
Public writers are unchanged.

**Target:** 64-bit Linux x86-64 with `std`, AVX2, BMI2, AVX-512BW and
AVX-512VL. Other builds keep the original code. Without CPU or OS
support the runtime falls back to the stock scan, not the original
sink. Avoid deploying to AVX2-only fleets: some inputs regressed.
The [C function](../../kernels/json/scan.h) has **no dispatch**. Use
System V calls without enforced CET landing pads. No padding, alignment or
writable input is required. Include the assembly in only one linked crate.

## Check the deployed bytes

From Accelerando, before stripping the application:

```sh
bin/accelerando certify json-prefix --elf /path/to/application --json
bin/accelerando bounds json-prefix
```

Compare the output with the receipt. The symbol and every marked copy
of the inline region must match. Keep the symbol table and
`.accelerando.json` section until the check completes. The proofs do not
verify the Rust compiler, dispatch, formatter or sink.
[Guard pages](guard.c) exercise both slice edges.
[Caller checks](verify.rs) compare output, callback arguments, write
boundaries and errors injected at every write in mixed strings.

## What is optimal?

For length n and answer i, set d = min(n, i + 1). The least worst-case
number of 32-byte read windows is **1 + ⌈d/32⌉**. A hit at offset 31
costs two including return. A hit at 32 costs three. A 4 KiB miss costs 129.

For a native scan of fewer than 32 bytes the adapter uses a
[separately proved region](../../Accelerando/Results/Json/Inline.lean). Its minimum is
**zero** for an empty slice and **one** otherwise. There is no return
address to read. Masked-off lanes read nothing and produce zero, a
control byte. The first inactive lane gives the length on a miss.

Every byte through the answer can change it. A caller can place the return
slot too far from the slice to share any read. The scanner builds its
lookup table in registers and reads full vectors until a hit or the last
byte. Its final load can overlap earlier clean bytes.

The [proof](../../Accelerando/Results/Json/Optimal.lean) admits branching,
spills and helpers. The [bridge](../../Accelerando/ISA/X86/Slice.lean)
requires that the paid observations suffice to replay the answer and
continuation. Applying it to arbitrary hardware requires the
[execution and accounting assumptions](../../semantics.md#json-escape-prefix).
An unaligned vector costs one window even across a cache-line boundary.
This proves no minimum cycle count.
