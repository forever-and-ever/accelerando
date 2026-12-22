import Accelerando.Results.Utf8.Machine
import Accelerando.Results.Utf8.Solver

namespace Accelerando.Utf8
open X86.SysV

/-- All lengths, both paths, including the actual return. -/
theorem implements (h : mismatch.Closed) : Implements validator (Slice.function answer) :=
  (machine (laneOfUnsat h)).1

theorem correct : Implements validator (Slice.function answer) := implements mismatch.unsat

theorem traced {s t tr} (ok : Legal s) (ran : validator.returns s t tr) :
    tr = record s := (machine laneLaw).2 ok ran

end Accelerando.Utf8
