Accelerando: Lean certificates for machine-code cost bounds and measured prediction errors

## gate
- `./check` replays proofs, linked bytes, measurements and expected counterexamples
- `bin/accelerando validate raid5` tests prediction accuracy separately

## invariants
- Under formalization: `semantics.md` alone defines correctness within its scope; presume conflicting code or proofs wrong
- Witness decoder coverage never restricts competitors
- Freeze clock and cohorts before scoring holdouts; preserve failed predictions under their original model identities
