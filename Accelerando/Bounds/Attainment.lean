import Accelerando.Core.Certificate
import Accelerando.Models.Shared

namespace Accelerando

/-- Attainment via one service row, independent of the trace representation
    or of other constraints in the price. Mandatory work is per run. -/
theorem Shared.optimal {Event Code Trace : Type} (s : Shared Event)
    {ops : Trace → List Event} {realizes : Code → Trace → Prop}
    {eligible : Trace → Prop} {price : Trace → Nat} {code : Code} {t : Trace}
    {x y : Nat}
    (work : ∀ u, eligible u → x ≤ demand s.first (ops u) ∧ y ≤ demand s.second (ops u))
    (covers : ∀ u, s.row.cycles (ops u) ≤ price u)
    (run : realizes code t) (ok : eligible t) (hit : price t = s.floor x y) :
    Optimal realizes eligible price code (s.floor x y) :=
  ⟨⟨t, run, ok, hit⟩, fun u h => s.bound (covers u) (work u h).1 (work u h).2⟩

end Accelerando
