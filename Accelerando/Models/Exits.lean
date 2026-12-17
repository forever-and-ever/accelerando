import Accelerando.Models.Trace

namespace Accelerando

/-- Recurrent sites can exhaust a trip horizon or a budget of predictable
    exits. The target, not the branch instruction, sets the penalty. -/
structure ExitPolicy where
  horizon : Nat
  penalty : Nat
  allowance : Option Nat := none

structure Visits where
  sites : List (Nat × Nat) := []
  long : Nat := 0

def ExitPolicy.visit (p : ExitPolicy) (v : Visits) (op : Op) : Visits :=
  match op.branchSite with
  | none => v
  | some site =>
    let n := (v.sites.lookup site).getD 0
    ⟨(site, n+1) :: v.sites.eraseP (fun e => e.1 == site),
      if n = p.horizon then v.long + 1 else v.long⟩

def ExitPolicy.delay (p : ExitPolicy) (v : Visits) :=
  p.penalty * match p.allowance with
  | none => v.long
  | some n => max v.long (v.sites.countP (fun e => e.2 > 1) - n)

def ExitPolicy.cost (p : ExitPolicy) (trace : List Op) :=
  p.delay (trace.foldl p.visit {})

end Accelerando
