# Accelerando

A Lean library for proving how cheaply a computation can run under
a cost model. A certificate pairs a lower bound for every admitted
competitor with the checked cost of one implementation. If the bounds
meet, the implementation is optimal in that model.

[Research](https://accelerando.eternalist.moe/) · [Library guide](docs/library.md) · [Worked examples](examples/) · [Semantics](semantics.md)

[AV1 predictor preparation](docs/prep.md) · [UTF-8 validation](docs/utf8.md) · [Rust consumer](crates/utf8/)

## Replay

```sh
lake build             # Lean proofs
bin/accelerando list   # kernels and targets
./check                # proofs, machine code and recorded evidence
```

Use [Elan](https://github.com/leanprover/elan) for the pinned Lean version.
Full replay uses Linux x86-64 with AVX2, uv, stable Rust, GCC, GNU binutils,
LLD and Clang with AArch64 support for `-mcpu=neoverse-v3`. No cloud
access is required. On a 16 GiB machine, set `LEAN_NUM_THREADS=2`
before building or replaying.

`check` verifies that the published evidence reproduces, including
counterexamples. `validate` asks whether a model met its accuracy target.
Neither proves a speedup on your workload.

## Boundaries

Use `--scope function` for a callable symbol, including return and all
callee work. Use `--scope region` for a fragment with its own live-state
contract. Check the unit and competitor assumptions in the receipt.
A read minimum, a cycle minimum and a measurement are different claims.

## Agent skills

[Adopt a kernel](skills/accelerando/SKILL.md) · [Model a target](skills/accelerando-target/SKILL.md) · [Prove a result](skills/accelerando-prove/SKILL.md)

[MIT-0](LICENSE)
