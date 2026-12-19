---
name: accelerando-prove
description: Produce or review an Accelerando optimality certificate. Use to formalize a computation, prove mandatory work, verify a machine-code witness, or close a certified cost gap in Lean.
---

# Certify a result

Start from `semantics.md` and `docs/library.md` in the Accelerando checkout.

1. Fix observable behavior and legal replacements, including termination,
   initial state, safety and continuation. For a function use the ABI
   observer, including register results and caller memory; permit temporary
   clobbers and restoration. Justify extra restrictions. For a region
   record the actual live state. Choose the target and cost statistic.
   Define the mathematical answer in `Accelerando/Specs` without timing.
2. Identify work that all correct challengers must do. For observations
   prove sensitivity, replay and coverage separately. A hard input suffices
   for a worst-case bound; a bound on every trace needs the stronger
   quantifier. For fixed wiring, `FanIn.Circuit.feasible` counts disjoint
   essential dependencies even with shared intermediate values.
   Use the target's capacity theorem, not a benchmark constant.
3. State the competitor relaxation and its refinement obligations. Never
   use the witness decoder's coverage as a filter for challengers. Keep any
   unproved ISA correspondence explicit in the result and receipt.
   Derive replay from local charges via `Store.Port.replay`. Exhibit a
   correct admitted machine; a global traffic premise can restate the goal.
4. Search outside the trust boundary. Inventory instruction families
   independently of decoder support. Cross fused and unfused operations
   with the same schedules, including optimized compiler output.
   Decode the complete linked witness, verify the executed path, output and bounds
   on memory, and project that path to model events.
   For an input-dependent path prove a worst-case envelope rather than
   applying the fixed-trace interface to one sample.
5. Use `WorstCertified` for functions: all witness runs below the ceiling,
   some run of each correct rival above the floor (both inclusive). Use
   `Certified` for a single-trace region. Report any gap. Inspect the axioms and replay from a clean
   build. Avoid trusted evaluation shortcuts.
6. Supply a replacement argument, receipt, independent linked-byte checks
   and measurements where available. Follow `tools/FunctionSeal.lean` for
   symbols and `tools/Seal.lean` for regions. Run `./check` and report prediction failures
   separately from proof failures. Before recommending a winner, check
   for dominating alternatives with `NoMore`, then measure through the
   real caller. A time guarantee needs the independent service and
   witness bounds in `WorstCertified.competitive` or, for a per-trace
   lower bound, `Certified.competitive`.
