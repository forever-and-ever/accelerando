---
name: accelerando-target
description: Add, port, calibrate or falsify an Accelerando processor cost model. Use for new microarchitectures, ISA projections, validation cohorts, or changes to the model's event accounting.
---

# Model a target

Work from the Accelerando root. Read `semantics.md` and `docs/library.md`
before choosing a representation.

- Identify ISA extensions, ABI, microarchitecture, metric, entry state,
  working set, caller and validation host separately. Define the envelope,
  failure threshold and held-out families before measurement.
- Keep instruction behavior in `Accelerando/ISA`. Translate executed facts
  to `Op` in a target adapter. Account for implicit accesses, sector splits,
  read-modify-write, partial writes, last writers and control sites.
- Build a `Flow.Profile` from `Resource` rows, packing, release and start
  gates, completion and availability delays. Reuse `Window.fifo` and
  `Pending.blocked`. Infer the constants locally. Use `Profile.covers` and
  `Resource.unscale` to prove capacity for every trace.
- Expose unrounded demands with `Tariff`. Prove the composed price
  agrees with the evaluator on all traces. Measure transfers alone,
  then vary arithmetic at fixed traffic and traffic at fixed arithmetic.
  Incomplete controls can refute universal rate limits that cover
  them. Keep them out of the competition among correct programs.
- Before fitting, group measurements by proposed features. Apply
  `Validation.feasible_iff` to find pairs that no tuning can reconcile.
  `bin/accelerando distinguish raid5` illustrates the method. Vary one
  dependency, competing resource or entry condition at a time.
- Freeze a ranking tolerance separately from prediction accuracy.
  Within each launch compare the cheapest ties, the undominated choices
  and the fastest observed case. Run `Validation.inversions` on both
  price and work order. A reversal forced by the work order needs a
  changed observable, not retuned weights. Check `repair_iff` before fitting.
- Freeze the model identity. Calibrate on fit cases only. Check fresh
  families on a scheduled measurement worker, preserve failed predictions
  and separate diagnostic controls. Use `evidence/README.md` for the file
  contracts. A holdout used to revise a rule becomes calibration data.
- For a refactor prove price equality on all traces, as in
  `Accelerando/Models/Zen2/Pipeline.lean`. For a changed price assign a new
  version and transfer or reprove the affected certificates. Run `./check`
  and the separate `bin/accelerando validate` gate.
