# Accelerando

A Lean library for proving how cheaply a computation can run under
a processor model. A certificate pairs a lower bound for every admitted
competitor with the checked cost of one implementation. If the bounds
meet, the implementation is optimal in that model.

[Library guide](docs/library.md) · [Worked examples](examples/) · [Semantics](semantics.md)

## Replay

```sh
lake build             # Lean proofs
bin/accelerando list   # kernels and targets
./check                # proofs, machine code and recorded evidence
```

Use [Elan](https://github.com/leanprover/elan) for the pinned Lean version.
Full replay uses Linux x86-64 with AVX2, uv, GCC, GNU binutils, LLD and
Clang with the AArch64 backend. It requires no cloud access.

`check` verifies that the published evidence reproduces, including
counterexamples. `validate` asks whether a model met its accuracy target.
Neither proves a speedup on your workload.

## Agent skills

[Adopt a kernel](skills/accelerando/SKILL.md) · [Model a target](skills/accelerando-target/SKILL.md) · [Prove a result](skills/accelerando-prove/SKILL.md)

[MIT-0](LICENSE)
