# Sieve · independent calls on Graviton5

Two Rust builds per panel, three new c9g.medium launches per build.
The code, gates, cases and four worker hashes were fixed in
`b822f14` before the twelve replications. These repeat pilot conditions;
they are not a blind test of the model.

| 4096 ASCII bytes | vs stock, cycles | vs best control, cycles | vs best, wall | wins / 384 |
|---|---:|---:|---:|---:|
| ASCII | 1.271–1.324× | 1.271–1.324× | 1.248–1.296× | 384 |
| UTF-8 status | 4.555–4.660× | 1.271–1.295× | 1.249–1.271× | 384 |
| prost merge | 2.096–2.109× | 1.036–1.040× | 1.035–1.039× | 372 |
| prost decode | 1.839–1.845× | 1.036–1.039× | 1.035–1.038× | 383 |

Each cell compares gross per-record medians of 27 shuffled rounds.
Take baseline / Sieve at each of 64 offsets, then the median over
offsets on **one launch**. Ranges span the six medians. The best
control can change at each offset and between the two metrics. A win
requires both. In the prost tasks the offset is for the wire record;
all six launches reused a destination at offset 32 mod 64 for merge.
Decode includes creating a String and dropping the previous one.

The shuffled table interleaves 128 distinct ASCII records (2816–16384
bytes). Validation cleared 1.05× on all launches, merge on only two.
Decode lost on at least one metric on five. A high bit near the middle
of 4096 bytes made the public ASCII function take roughly 1.5× stock.
With a two-byte scalar every eight bytes, simdutf8 was over four times
as fast at validation. Do not switch on a corpus average without
pricing misses.

The raw function missed the 1.2× test **480/480** times, worst 1.4188×.
The predicted interval is Q/3, not a fit to the measured public calls.

## Replay

```sh
bin/accelerando certify sieve --json
bin/accelerando validate sieve --table   # nonzero: clock and adoption gates
```

- glass: bare assembly, stock slice check, public ASCII; then six
  validators on borrowed input, consuming validity.
- letter: std, plain prefilter, matched prefilter, simdutf8 compat and
  basic, Sieve. Use the same six validators in prost 0.14.4's
  StringValue merge path. Only change the call and remove its unused
  import. The basic control does not return a standard error.
- Worker 0 is generic, 1 targets Neoverse V3. The builds use one
  static executable per panel and CPU with fat LTO and the default
  allocator. Compiler layout and inlining can affect the baselines.
  Source and linked symbol hashes are in freeze.json. The probe build
  checks direct BL targets. The worker checks exact outputs, invalid
  strings, edges against protected pages and 64 offsets before timing.
- Each compressed TSV records start time relative to the worker,
  raw elapsed ns, grouped user cycles and retired instructions.
  Replay checks non-overlap, no multiplexing and the entire round
  roster. The raw loop retires 23 instructions per call outside
  the kernel; replay also checks this against the dynamic path length.
  No instruction or cycle overhead is subtracted.

Rebuild on x86-64 Linux with the repository toolchain. The probe
requires the exact Rust release, target and cached registry archives.
Use a fresh output path. Run only on a dedicated Graviton5 worker with
128-bit SVE and user perf events enabled.

```sh
rustup target add --toolchain 1.100.1 aarch64-unknown-linux-musl
cargo info prost@0.14.4
cargo info bytes@1.11.1
cargo info simdutf8@0.1.5
bin/accelerando probe sieve --target neoverse-v3 --cohort glass-generic worker
bin/accelerando certify sieve --elf worker
# On the target: ./worker > glass.tsv
bin/accelerando validate sieve --cohort glass-generic --samples glass.tsv
```

The other cohorts are glass-neoverse-v3, letter-generic and
letter-neoverse-v3. With a supplied TSV the host and build identity
are the experimenter's responsibility.
