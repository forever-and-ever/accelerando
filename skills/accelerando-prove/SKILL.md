---
name: accelerando-prove
description: Produce or review an Accelerando optimality certificate. Use to formalize a computation, prove mandatory work, verify a machine-code witness, or close a certified cost gap in Lean.
---

# Certify a result

Start from `semantics.md` and `docs/library.md` in the Accelerando checkout.

1. Fix observable behavior and legal replacements, including termination,
   initial state, safety and clobbers. Choose the target and cost statistic.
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
4. Search outside the trust boundary. Inventory instruction families
   independently of decoder support. Cross fused and unfused operations
   with the same schedules, including optimized compiler output.
   Decode the linked region, verify the executed path, output and bounds
   on memory, and project that path to model events.
   For an input-dependent path prove a worst-case envelope rather than
   applying the fixed-trace interface to one sample.
5. Build `Certified` with separate endpoints. Report the gap until they
   meet. Use `Certified.addConstraint` for a stronger maximum that leaves
   the witness price unchanged. Inspect the axioms and replay from a clean
   build. Avoid trusted evaluation shortcuts.
6. Supply a replacement argument, receipt, independent linked-byte checks
   and measurements. Follow `Accelerando/Results/Raid5`, `tools/Seal.lean`
   and `tools/Replay.lean`. Run `./check` and report prediction failures
   separately from proof failures. Before recommending a winner, check
   for dominating alternatives with `NoMore`, then measure through the
   real caller. A time guarantee needs the independent service and
   witness bounds in `Certified.competitive`.
