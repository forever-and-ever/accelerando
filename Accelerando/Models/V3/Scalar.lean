import Accelerando.Schedule.Calendar
import Accelerando.Schedule.Signal
import Accelerando.Models.V3.Issue

namespace Accelerando.V3.Scalar
open Joint Palette Cone

/-- Dynamic instruction and result number. One LDP issues once
    and delivers two independently usable replies. -/
abbrev Port := Nat × Bool
abbrev Hint := Fin 8
abbrev Wire := Tree Port Hint

structure Trace where
  path : V3.Trace
  script : Script Port Hint
  deriving Repr

def width : Form → Bool → Nat
  | .single,false | .pair,_ => 1
  | .wide,false => 2
  | _,_ => 0

def formAt (path : V3.Trace) (i : Nat) :=
  ((path[i]?).map Node.form).getD .integer

def delay : Form → Nat
  | .wide => 8
  | _ => 4

abbrev Plan := Joint.Plan V3.Unit

def due (path : V3.Trace) (issue : Plan) (p : Port) :=
  ((issue[p.1]?).map Slot.start).getD 0 + delay (formAt path p.1)

def locate (path : V3.Trace) (issue : Plan) (want : Form) (i : Nat) : Option Nat := do
  guard (formAt path i = want)
  return (← issue[i]?).start

def backend (t : Trace) (p : Plan) := p.drop t.path.length

def permits (t : Trace) (p : Plan) : Bool :=
  let issue := backend t p
  t.script.check (due t.path issue) (locate t.path issue .choice)
    (locate t.path issue .ret) (elapsed p)

def engine (profile : Issue) := (V3.clock profile).onTrace Trace.path
def clock (profile : Issue) := (engine profile).clock (fun t p => permits t p)
def physical := engine .ports
def model := clock .ports

theorem relax : model.Refines physical.clock :=
  physical.restrict _

abbrev Rows (n : Nat) := Fin 8 → Port → List (Fin n)

def Width {n : Nat} (path : V3.Trace) (seen : Rows n) :=
  ∀ j p, (seen j p).length ≤ width (formAt path p.1) p.2

def account {n : Nat} (t : Trace) (seen : Rows n) : Account Port Hint n 8 :=
  ⟨t.script.roots,seen⟩

theorem behind (profile : Issue) {t : Trace} {p : Plan} {d : Nat}
    (legal : Legal (engine profile).supply .single ((engine profile).lower t) p) (done : Done p d) :
    (V3.backend profile).Run t.path (backend t p) d := by
  have drop : (V3.front.stages t.path).length = t.path.length := by
    simp [V3.front]
  have parts := Front.erase (m := (V3.backend profile).model) (f := V3.front) (t := t.path) legal
  rw [drop] at parts
  exact ⟨parts,fun s hs => done _ (List.mem_of_mem_drop hs)⟩

theorem underlying {t : Trace} {p : Plan} {d : Nat}
    (legal : Legal physical.supply .single (physical.lower t) p) (done : Done p d) :
    (V3.backend .ports).Run t.path (backend t p) d :=
  behind .ports legal done

end Accelerando.V3.Scalar
