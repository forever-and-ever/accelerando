Accelerando: Lean certificates for machine-code cost bounds and measured prediction errors

## gate
- `./check` replays proofs, linked bytes, measurements and expected counterexamples
- `bin/accelerando validate RESULT` tests prediction accuracy separately
- `python3 tools/rust.py verify` checks the Rust consumer without rewriting files

## invariants
- Under formalization: `semantics.md` alone defines correctness within its scope; presume conflicting code or proofs wrong
- Witness decoder coverage never restricts competitors
- In `site/`, ask the author before changing or removing text or markers inside `<!-- human -->` … `<!-- /human -->`, including during rewrites
- Freeze clock and cohorts before scoring holdouts; preserve failed predictions under their original model identities
