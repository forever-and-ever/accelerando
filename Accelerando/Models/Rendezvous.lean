import Accelerando.Models.Footprint

namespace Accelerando.Flow.Profile

/-- Observe each transition without feeding the charges back into the
    schedule. In particular, a charge can see both release and operand ages. -/
def observe (p : Profile) (charge : State → Op → State → Nat) (ops : List Op) :=
  ops.foldl (fun (s : State × Nat) op =>
    let next := p.step s.1 op
    (next, s.2 + charge s.1 op next))
    ({releaseGates := p.releaseGates, startGates := p.startGates}, 0)

theorem observed (p : Profile) (charge : State → Op → State → Nat) (ops : List Op) :
    (p.observe charge ops).1 = p.measure ops := by
  unfold observe measure
  generalize ({releaseGates := p.releaseGates, startGates := p.startGates} : State) = s
  generalize (0 : Nat) = n
  induction ops generalizing s n with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

def imbalance (p : Profile) (s : State) (op : Op) (next : State) : Nat :=
  let last := waitFor s.ready op.data
  let late := op.data.any fun r =>
    last > max next.release ((s.ready.lookup r).getD 0) + 2 * p.timing.load op
  if op.writes > 0 && late then p.timing.execute op else 0

end Accelerando.Flow.Profile

namespace Accelerando.AArch64

structure Schedule extends Footprint where
  narrow : Nat

def short : Insn → Nat
  | .load w .. | .store w .. | .mix w .. => (w == 8).toNat
  | _ => 0

def schedule (path : List Insn) : Option Schedule := do
  return ⟨← footprint path, demand short path⟩

end Accelerando.AArch64

namespace Accelerando.Neoverse
open AArch64 NeoverseV3.HotV1

/-- Reprice issue without changing the core or the mandatory work law. -/
def Locality.withIssue (c : Core) (t : Footprint) (cost : Nat) :=
  profile.blend 3 5 (Locality.rows c) t.ops (max (Locality.rewrite t) cost)

theorem Locality.original (c : Core) (t : Footprint) :
    Locality.price c t = Locality.withIssue c t (Locality.issue c t) := rfl

theorem Locality.covers (c : Core) (t : Footprint) (cost : Nat) :
    (Locality.service c).row.cycles t.ops ≤ Locality.withIssue c t cost :=
  profile.blend_covers 3 5 (List.mem_cons_self ..) t.ops _

namespace Rendezvous

def debt (t : Schedule) := (profile.observe profile.imbalance t.ops).2

def issue (c : Core) (t : Schedule) :=
  let work := 5 * Locality.vectors t.toFootprint - t.narrow
  pressure (3 * work + c.scale * Locality.aliases t.toFootprint) (12 * c.scale) + debt t

def price (c : Core) (t : Schedule) :=
  Locality.withIssue c t.toFootprint (issue c t)

end Rendezvous
end Accelerando.Neoverse
