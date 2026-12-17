# Zen 2 measurements

Ryzen 9 3900XT, Linux x86-64, one worker on a reserved L3 domain.
[Probe](../calibration/raid5/probe.c): five contiguous aligned pages,
500 warmup calls, 27 rotating batches of 10,000 calls per variant.
Use median user-mode core cycles per call. Each call includes cleanup,
return and caller overhead. The v1 comparison used just the region
price; later comparisons add four cycles. The error factor is the
larger of predicted/observed and observed/predicted.

## Frozen predictions

| Clock | Test | Misses over 1.2× | Worst | Case |
|---|---|---:|---:|---|
| v1 | [Original holdout](zen2.tsv) | 0/7 | 1.0785 | tree |
| v1 | [Additional implementations](audit.tsv) | 32/56 | 1.6911 | restart16 |
| v2 | [Fit](fit.tsv) | 0/51 | 1.1004 | octet |
| v2 | [Later, same generators](audit.tsv) | 0/13 | 1.0390 | tmi6 |
| v2 | [Fresh schedules](challenge.tsv) | 1/8 | 1.3238 | patch64 |
| v3 | [Relinked known cases](transfer.tsv) | 1/87 | 1.2153 | passes4 |
| v3 | [Fresh schedules](transfer.tsv) | 2/8 | 1.2255 | crossed |
| v4 | [Relinked known cases](holdout.tsv) | 0/95 | 1.1444 | crossed |
| v4 | [Fresh schedules](holdout.tsv) | 3/8 | 1.3055 | returnpass |

Each fit can use the preceding failures. Later revisions do not turn
those measurements back into holdouts. [baseline.tsv](baseline.tsv)
binds each variant to its first cohort, function hash, dynamic counts,
region prices and spans. [raid5.json](raid5.json) identifies the shorter
proof region, target sources, competitor class and checked axioms.

The final misses go in both directions. `quarters` costs 261 cycles
against 323 predicted. `returnpass` costs 2,065 against 1,582; `uneven`
costs 2,141 against 2,605. A single multiplier cannot fix these errors.

## What the controls isolate

- **v1:** a restarted vector dependency chain exposed a finite scheduler.
  Prefix padding inflated fetch pressure without slowing hot execution.
  Vector moves and scalar stores also consumed resources v1 omitted.
- **v2:** [pressure.tsv](pressure.tsv) holds traffic constant while
  separating updates to the same output. Three scalar read-modify-writes
  (RMWs) per word cost 3,083 cycles adjacent (`patch64`) and 2,055 with
  sixteen independent words (`wave16`). Load-queue stall counts fell from
  1,861 to zero. A [serial carry](serial.tsv) already fit v2, arguing
  against a blanket increase in forwarding latency.
- **v3:** each RMW contributes two extra read-history entries. The fit
  uses `challenge.tsv` followed by `pressure.tsv` and `serial.tsv`;
  later measurements supersede repeats. Peak fit error: 1.1613×. This
  weight approximates queue pressure, not a physical slot count.
- **v4:** an extra cycle for RMW result reuse and a shared predictable-exit
  allowance fit the 95 prior cases. The final failures expose unresolved
  effects of loop structure and scheduling.

The clean-entry legacy SSE control is reported separately after v1.
With clean and dirty YMM upper halves the **same body** takes 537 and
865 cycles. Any predictor seeing just that body incurs at least
√(865/537) ≈ 1.269× error on one case. See `bin/accelerando distinguish raid5`.

## Outside the prediction envelope

| [Resident stripes](cold.tsv) | Certified loop | Indexed stores | Register tree |
|---:|---:|---:|---:|
| 1 | 262 | 323 | 277 |
| 8 | 642 | 642 | 642 |
| 128 | 786 | 786 | 788 |
| 16,384 | 6,521 | 5,365 | 6,108 |

Medians of nine sweeps at each working-set size, cycles per page.
The advantage disappears well before DRAM. [Page placement](placement.tsv)
alone changed a hot call from 260 to 328 cycles with a colliding pair
and 642 with four colliding inputs. L1 residency does not fix placement.

## Replay

From the repository root:

```sh
./check
bin/accelerando calibrate raid5 --model hot-v2
bin/accelerando calibrate raid5 --model hot-v3
bin/accelerando calibrate raid5 --model hot-v4
bin/accelerando validate raid5 --table > prices.tsv
bin/accelerando measure raid5 NEW.tsv
```

`check` verifies the historical failures too. `validate` compares a
selected model with the 104-case run and returns nonzero on a miss.
`measure` requires a Slurm timing partition and access to user-mode
cycles. It preserves raw counts in a new file even if the accuracy gate
fails. Re-score with `validate raid5 --samples NEW.tsv`. Parameter sweeps
vary scheduler depth, extra read entries and result lag respectively;
the last sweep keeps the v4 exit rule fixed.

[Auxiliary measurements and counters](../calibration/raid5/README.md)
