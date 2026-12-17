import Accelerando.Core.Certificate

namespace Accelerando

variable {Program Code Trace Cost : Type}

/-- The bridge required from a concrete semantics to a competitor relaxation.
    Correctness must include termination. Program need not be the witness ISA. -/
def Refines (correct : Program → Prop) (runs : Program → Trace → Prop)
    (eligible : Trace → Prop) : Prop :=
  ∀ p, correct p → ∀ trace, runs p trace → eligible trace

theorem Certified.excludes [LE Cost] {realizes : Code → Trace → Prop}
    {eligible : Trace → Prop} {price : Trace → Cost} {code : Code} {lo hi : Cost}
    {correct : Program → Prop} {runs : Program → Trace → Prop}
    (proof : Certified realizes eligible price code lo hi)
    (bridge : Refines correct runs eligible) {p : Program} {trace : Trace}
    (ok : correct p) (ran : runs p trace) : lo ≤ price trace :=
  proof.bound trace (bridge p ok trace ran)

end Accelerando
