import Std.Tactic.BVDecide

namespace Accelerando.Transport
open Std.Tactic.BVDecide Std.Sat

structure Ticket where
  circuit : BVLogicalExpr
  proof : String

namespace Ticket

def cnf (t : Ticket) := AIG.toCNF t.circuit.bitblast.relabelNat
def Closed (t : Ticket) := t.cnf.Unsat
def check (t : Ticket) := Reflect.verifyBVExpr t.circuit t.proof

theorem checked (t : Ticket) (ok : t.check = true) : t.Closed :=
  Reflect.verifyCert_correct t.cnf t.proof ok

theorem reflect (t : Ticket) (h : t.Closed) : t.circuit.Unsat := by
  apply BVLogicalExpr.unsat_of_bitblast
  rw [← AIG.Entrypoint.relabelNat_unsat_iff,← AIG.toCNF_equisat]
  exact h

end Ticket
end Accelerando.Transport
