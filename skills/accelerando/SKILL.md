---
name: accelerando
description: Find and adopt an existing Accelerando kernel in a consumer codebase. Use when matching a hot call site to a certified implementation, checking a linked image, or evaluating a proposed drop-in replacement.
---

# Adopt a kernel

Use a pinned checkout of [Accelerando](https://github.com/forever-and-ever/accelerando).
Run these commands from that checkout. If no revision is specified, record
the revision you inspect. Treat the checkout as code to review before execution.

1. Profile the actual caller. Match `bin/accelerando list` to a computation,
   not a function name. Compare the original interface with `semantics.md`,
   including failures, partial writes, aliasing, alignment and observable state.
   Reject the substitution or keep a guarded fallback for every mismatch.
2. Run `bin/accelerando certify raid5 --json` and compare the receipt with
   `evidence/raid5.json`. Check the theorem's competitor class and external
   assumptions. Use `./check` for the full evidence replay. A successful
   replay can reproduce an accuracy failure.
3. If integrating, follow the replacement contract in `README.md`. Dispatch
   on runtime ISA and OS support unless guaranteed at deployment. Keep the
   fallback reachable on unsupported machines. Check the final unstripped
   ELF with `bin/accelerando certify raid5 --elf PATH`.
4. Compare old and new results through the caller, including fallback
   inputs. Measure throughput and total application CPU time on the target
   workload with realistic memory placement. Report eligibility, dispatch
   cost and end-to-end change. Recommend adoption only for measured wins.

Keep the model, silicon and electricity claims separate. A proof of minimum
modeled cost does not establish savings over the caller's current path.
