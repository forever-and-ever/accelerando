# When an extra load saves a tick

`986725f` froze the workers, code identities, intervention criteria
and predictions before six launches on c9g.medium. Each reported
cell is a median of 27 permuted rounds, not 27 independent machines.
Runs with the same letter in different cohorts are **not** paired.

## Turn

Use `bin/accelerando certify turn --json` for the 12 linked bodies,
Lean axiom lists, release ticks and joint schedules. The job graph
has dispatch jobs followed by execution jobs. Each placement gives
[start tick, route index]. The invoice prices **all** read slots;
only a read-once path must spend the entire invoice on its answer.
Prime deliberately discards the second read of word zero, in X17.

| Body | Slots | With replay | Without replay |
|---|---:|---|---|
| Prime | 15 | 10/10/10 | 10/10/11 |
| Trim0 | 14 | 11/10/10 | 11/10/10 |
| Trim1 | 14 | 10/11/10 | 10/11/10 |
| Trim2 | 14 | 10/10/11 | 10/10/11 |
| Hush | 14 | 11/10/10 | 10/10/10 |
| Jam | 14 | 13/13/12 | 10/10/10 |

The two clocks differ only in the notice sent to a wave two steps
later. Removing it can change *which* loads collide. The numbers are
the policy's completion times, not claims that every phase coordinate
of every losing body is independently minimal. The theorems characterize
all attainable triples with a capacity bound for one fixed program.

The pendulum runs use 131,072 calls per round. In each dependent
ring the answer in X0 is already the next address. Across the 24
primary cells (2 operations × 4 placements × 3 launches), Prime cost
10.833–11.824 cycles. Wins require **both** lower elapsed time and
fewer cycles. Ratios take the smaller of the two advantages.

| Alternative | Prime wins | Ratio range |
|---|---:|---:|
| Delete the extra load | 23/24 | 0.968–1.099 |
| Replace with NOP | 20/24 | 0.971–1.103 |
| Replace with register move | 21/24 | 0.984–1.102 |
| Move to first load | 24/24 | 1.097–1.187 |
| Move to last load | 24/24 | 1.005–1.103 |
| Clang 23.1.7 -O3 | 24/24 | 1.524–1.846 |
| Clang, vectorizers off | 24/24 | 1.021–1.121 |
| Trim2: delete and reassociate | 13/24 | 0.952–1.058 |

The strict intervention gate **failed**. This does not establish
that the extra instruction always helps. With independent calls Prime
lost to stock Clang in all 48 cells. Do not dispatch to it for batches
of unrelated inputs. With a fixed offset of 8 mod 16 the primary
alignment condition is gone; Prime beat scalar Clang in only 12/24.

The pilots informed body selection. For a separate blind check, the
worker also ran 200 distinct, untuned functions. The same inputs and
linked bodies were priced by all four policies. Compare maximum phase
time with gross cycles, retaining misses on each launch.

| Clock | Above 1.2× / 600 | Worst | Mean absolute error (cycles) |
|---|---:|---:|---:|
| rotor-v1 | 0 | 1.1941 | 0.434 |
| rotor-direct | 0 | 1.1941 | 0.553 |
| relay-v1 | 61 | 1.3019 | 1.210 |
| triad-v1 | 6 | 1.2434 | 0.761 |

The blind maximum alone cannot choose between the two rotation laws.
Among the six tuned shapes × two operations, rotor-direct missed
25/144 and rotor-v1 missed 0/144. Within the blind set a predicted
winner could still be 1.137× as expensive as the fastest measured
alternative for the same operation and length.

## Sonar

Each ping run puts the next pointer in every word. A mask names
the singles and pairs in waves zero and one. Each of six isolated
dependencies feeds a six-EOR chain. The mixed-phase prediction
including the chain was within 0.0031 cycles on all 1,152 cells.

With one opening pair, the interaction hypothesis predicts which
of three later loads is delayed. Join that pointer with an equal
pointer delayed to tick seven. A reply at six is hidden; a reply
at eight adds one tick. Subtract the matched reference from the
median for each lane. The predicted lane had the largest excess in
71/72 cells, with median excess 0.3335 cycles. In the failure,
`ping-a/spsspp`, the third lane added 0.500 cycles against the
second lane's 0.335. Even a mask without an opening pair sometimes
had a positive excess. These are timing consequences, not a reading
of an internal phase counter.

## Replay

```sh
bin/accelerando validate turn --table
bin/accelerando validate turn --cohort sonar --table
bin/accelerando probe turn --target neoverse-v3 turn.elf
bin/accelerando probe turn --target neoverse-v3 --cohort sonar sonar.elf
```

Both validation commands return nonzero for the missed gates.
`./check` requires the failures to reproduce. Supply raw TSV from a
new matching worker with `--samples PATH`. Forecasts are in
`cohort.json` (blind), `forecast.json` (linked frontier) and
`sonar.json` (integer thirds of cycles).
