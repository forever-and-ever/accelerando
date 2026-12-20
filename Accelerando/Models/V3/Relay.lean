import Accelerando.Models.V3.Queue
import Accelerando.Models.V3.Scalar
import Accelerando.Schedule.Drain

namespace Accelerando.V3.Relay
open Joint Arbiter Scalar

def offer (ops : V3.Trace) (i : Nat) : Offers V3.Unit :=
  let n := ops[i]?.getD ⟨.ret,[]⟩
  [Queue.dispatchAt n.form i,
   {needs := Queue.parents ops i,choices := Queue.combinations ops [i]}]

def source : Intake Scalar.Trace V3.Unit where
  accepts t := t.path.tail.all (fun n => n.form != .choice) &&
    t.path.getLast?.any (fun n => n.form == .ret) &&
    t.path.dropLast.all (fun n => n.form != .ret)
  arrivals t := feedGroups 3 offer t.path
  keys t :=
    let ids := List.range t.path.length
    ids.map Queue.front ++ ids.map Queue.back

def policy (p : V3.Issue) := audited (engine p) source permits
def accepts (p : V3.Issue) := reaches (engine p) source permits
def clock := policy .ports
def meets := accepts .ports
def placed := result physical source

theorem oracle (p : V3.Issue) : (policy p).Refines (Scalar.clock p) :=
  audited_refines (engine p) source permits

theorem refines : clock.Refines Scalar.model :=
  oracle .ports

theorem prefix_eq {a b : Scalar.Trace} {k : Nat}
    (eq : a.path.take (4*(k+1)) = b.path.take (4*(k+1))) :
    feed (source.arrivals a) k = feed (source.arrivals b) k :=
  feedGroups_prefix (extra := 3) offer eq

end Accelerando.V3.Relay
