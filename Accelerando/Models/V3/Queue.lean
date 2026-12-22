import Accelerando.Models.V3.Packets
import Accelerando.Schedule.Arbiter

namespace Accelerando.V3.Queue
open Joint Arbiter Packets

variable {L : Type}

def front (i : Nat) := 3*i
def back (i : Nat) := 3*i+1
def ticket (i : Nat) := 3*i+2

def keys (tr : Packets.Trace L) :=
  let ids := List.range tr.ops.length
  (tr.groups.map fun g => ticket (g.beats.headD 0)) ++ ids.map front ++ ids.map back

def dispatchAt (f : Form) (i : Nat) : Request V3.Unit :=
  {needs := if i = 0 then [] else [{source := front (i-1),anchor := .start}],
   choices := [[(front i,dispatch f)]]}

def parents (ops : V3.Trace) (i : Nat) : List Edge :=
  let n := ops[i]?.getD ⟨.ret,[]⟩
  {source := front i,anchor := .start} :: n.refs.map fun j =>
    let f := ops[j]?.map Palette.Node.form
    {source := back j,lag := lag (f.getD .ret) n.form}

def combinations (ops : V3.Trace) : List Nat → List (Joint.Issue V3.Unit)
  | [] => [[]]
  | i :: rest =>
    let suffixes := combinations ops rest
    ((ops[i]?.map fun n => routes n.form).getD []).flatMap fun r =>
      suffixes.map fun suffix => (back i,r)::suffix

def execute (color : L → V3.Unit) (tr : Packets.Trace L) (i : Nat) :
    List (Request V3.Unit) :=
  match tr.groups.find? (fun g => i ∈ g.beats) with
  | none => [{needs := parents tr.ops i, choices := combinations tr.ops [i]}]
  | some g =>
    if g.beats.getLast? != some i then []
    else
      let ports := V3.Unit.setup :: g.sectors.map color
      let bill := (ticket (g.beats.headD 0),route 1 ports)
      [{needs := g.beats.flatMap (parents tr.ops),
        choices := (combinations tr.ops g.beats).map (bill :: ·)}]

/-- The offer generator sees predecoded data-independent instructions,
    not their operands, a schedule or the deadline in the query. -/
def block (color : L → V3.Unit) (tr : Packets.Trace L) :=
  tr.ops.zipIdx.flatMap fun (op,i) => dispatchAt op.form i :: execute color tr i

def visible (tr : Packets.Trace L) :=
  tr.ops.length ≤ 16 && tr.ops.all (fun n => n.form != .choice) &&
  tr.ops.getLast?.any (fun n => n.form == .ret) &&
  tr.ops.dropLast.all (fun n => n.form != .ret)

def source (color : L → V3.Unit) : Intake (Packets.Trace L) V3.Unit where
  accepts := visible
  arrivals tr := [block color tr]
  keys := keys

def model (color : L → V3.Unit) := Packets.model .ports color

def clock (color : L → V3.Unit) := Arbiter.clock (model color) (source color)

end Accelerando.V3.Queue
