# Rake and Brace

[Protocol](../../semantics.md#hedge-measurement) ·
[Worker](../../calibration/fold/) ·
[Freeze](https://github.com/forever-and-ever/accelerando/commit/ebed3eba2a1dda85c1d1168f5e90e7f66d02faaf)

Three fresh Graviton5 c9g.medium launches. Each comparison fixes
operation, placement and launch. Both candidates load exactly the same
words in the same order, in twelve instructions. Only the fifteen
arithmetic instructions differ.

| Result slots | Picks | Wins / 48 | Over 1.20× / 96 | Worst error | Worst choice / faster |
|---|---|---:|---:|---:|---:|
| 4 | Rake | 38 | 35 | 1.291× | 1.040× |
| 3 | Brace | 6 | 0 | 1.191× | 1.105× |

A win requires both median cycles and median nanoseconds to improve.
Four comparisons had no strict winner. Error is the larger of observed
cycles divided by forecast or its reciprocal. Choice cost is the cycle
ratio of the predicted winner to the faster of these two candidates.
The clock with smaller worst error made the worse choices.

| Dependent calls | Cycles | ns | Beats scalar Clang | Beats original selector |
|---|---:|---:|---:|---:|
| Rake | 11.64–12.91 | 3.58–3.98 | 47/48 | 12/48 |
| Brace | 11.98–13.10 | 3.68–4.04 | 44/48 | 0/48 |

Both beat ordinary Clang in all 48 dependent cases. Both lost in
all 48 independent cases. These are replications after pilot selection,
not tests of unseen algorithms. The clocks charge completion of all
jobs. The ring measures gross time per dependent hop; in general
speculation can expose a value before all work completes.

`bin/accelerando validate hedge --table` exits 1: neither model
predicted every matchup correctly.
