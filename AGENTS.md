Superoptimization: machine-checked x86-64 kernel bounds and silicon measurements.

## gate
- `./check` verifies the linked kernel and its bounds; `./check --measure NEW.tsv` runs the Zen 2 comparison

## invariants
- Under formalization: `semantics.md` alone defines correctness within its scope; presume conflicting code or proofs wrong
- A new witness decoder does not narrow the set of competitors.
