# Is the ceiling shared?

The exploratory controls suggested a possible issue limit: two points per
vector shift or 16-byte vector store, one per other operation, eight per
tick. These weights were chosen *after* seeing predictor timings. Test
the rule on new synthetic loops at pitch 64. They use the same counter
bracket but compute no predictor. One new guest, all six windows pooled.

| Probe | Mixture | Shared ceiling, ticks | Separate pipes, ticks |
|---|---|---:|---:|
| anvil | 1024 shifts | 262 | 256 |
| ballast | add 1024 independent additions | 390 | 256 |
| freight | 256 store pairs + 1536 additions | 326 | 256 |
| husk | 512 shifts + 256 unrelated store pairs | 262 | 256 |
| huskx | add 256 integer loads to husk | 294 | 256 |
| huskq | add 128 vector load pairs to husk | 294 | 256 |
| ferry | duplicate the loaded vectors instead of shifting | 256 | 256 |

A ballast time near 256 rather than 390 rejects the shared ceiling.
If husk already takes about 290 cycles, removing the input loads cannot
by itself explain the pilot plateau. Also try five real predictors using
multi-register loads, multi-register stores, both together, polynomial
multiplication and an interleaving store. Exclude all synthetic probes
from the predictor ranking.

Worker SHA-256: `65df0bd14237af4df1fe27ffb04696e280e2627984073fe05934a62e1175b637`.
