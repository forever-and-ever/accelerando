# Measurement sources

## AArch64

[Build and run the Graviton cohorts](../../evidence/aarch64/).
Each `aarch64/NAME.h` is the ordered roster for `NAME.S` and the
[Linux worker](aarch64/probe.c). The [pilot](../../evidence/neoverse-v3/)
uses `cases.h` and `controls.S`.

## x86-64

`probe.c` compares every function with bytewise XOR and checks that the
inputs survive. `controls.S` includes the [audit](audit.S), [challenge](challenge.S),
[RMW experiments](rmw.S), [transfer](transfer.S) and [final holdout](holdout.S).
`bin/accelerando measure raid5 NEW.tsv` builds and runs the full set.

For the working-set, placement and counter experiments, build from the
repository root. Use the same compiler and single-worker timing arrangement
as the main probe. The placement addresses differ in paired virtual
address bits; the working-set probe cycles through contiguous stripes.

```sh
set -eu
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
src=calibration/raid5
kernel=kernels/raid5/rebuild.S
awk 'NR>1 {print "X(" $1 ")"}' evidence/baseline.tsv > "$out/cases.h"
gcc -O3 "$src/placement.c" "$kernel" -o "$out/placement"
gcc -O3 "$src/cold.c" "$kernel" "$src/controls.S" -o "$out/cold"
gcc -O3 -I"$out" "$src/one.c" "$kernel" "$src/controls.S" -o "$out/one"
timing() {
  srun --partition=timing --exact --ntasks=1 --cpus-per-task=1 \
    --cpu-bind=threads --mem=512M --time=00:03:00 "$@"
}
timing "$out/placement"
timing "$out/cold"
timing perf stat -e cycles:u,ex_ret_cops:u,ls_dispatch.ld_dispatch:u,ls_dispatch.store_dispatch:u,ls_dispatch.ld_st_dispatch:u,ls_stlf:u \
  "$out/one" patch64 200000
```

[dispatch.tsv](../../evidence/dispatch.tsv) and
[serial-dispatch.tsv](../../evidence/serial-dispatch.tsv) give per-call
event counts from two passes of 200,000 calls per case. The first group
is above. The second uses cycles and the last five events in the header.
The [initial counter sample](../../evidence/counters.json) used groups of
up to five events plus cycles and 2,000,000 calls for v1 prices below 700,
200,000 otherwise. Counters diagnose mechanisms; only the timed probe
feeds the accuracy gate.
