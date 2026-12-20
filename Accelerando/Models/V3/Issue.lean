import Accelerando.ISA.AArch64.Forms
import Accelerando.Bounds.Service
import Accelerando.Schedule.Refine

namespace Accelerando.V3
open Joint Palette

export AArch64.Block (Form role alphabet)

inductive Unit where
  | load | address | result | pair | store | data
  | simple | multi | v0 | v1 | v2 | v3 | branch
  | dispatch | loadsIn | branchesIn
  | bank (id : Nat) | setup
  deriving Repr, DecidableEq

inductive Issue where
  | openPipe | pairs | ports
  deriving Repr, DecidableEq

abbrev Trace := Path Form

def rate (profile : Issue) : Unit → Nat
  | .load | .branch => 3
  | .store | .data | .multi => 2
  | .address | .branchesIn | .setup => 4
  | .bank _ => 1
  | .simple | .loadsIn => 6
  | .v0 | .v1 | .v2 | .v3 => 1
  | .dispatch => 10
  | .pair => if profile = .openPipe then 3 else 2
  | .result => if profile = .ports then 4 else 6

def route (time : Nat) (pipes : List Unit) : Route Unit :=
  ⟨time,pipes.map fun u => {unit := u}⟩

def routes : Form → List (Route Unit)
  | .single => [route 4 [.load,.address,.result]]
  | .pair => [route 4 [.load,.address,.pair,.result,.result]]
  | .wide => [route 6 [.load,.address,.result]]
  | .store => [route 1 [.store,.address,.data]]
  | .vectorStore => [route 2 [.store,.address,.v0],route 2 [.store,.address,.v1]]
  | .predicate => [route 1 [.store,.address]]
  | .integer => [route 1 [.simple],route 1 [.multi]]
  | .vector => [route 2 [.v0],route 2 [.v1],route 2 [.v2],route 2 [.v3]]
  | .choice | .ret => [route 1 [.branch]]

def lag : Form → Form → Nat
  | .wide, .integer | .wide, .choice | .wide, .ret => 2
  | .vector, .store => 1
  | _, _ => 0

def backend (profile : Issue) : Fabric Form Unit where
  supply u _ := rate profile u
  routes := routes
  lag := lag

def dispatch (f : Form) : Route Unit := route 1 <|
  match f with
  | .single | .pair | .wide => [.dispatch,.loadsIn]
  | .choice | .ret => [.dispatch,.branchesIn]
  | _ => [.dispatch]

def front : Front Trace Unit where
  stages tr := tr.zipIdx.map fun (n,i) =>
    {routes := [dispatch n.form],
     needs := if i = 0 then [] else [{source := i-1, anchor := .start}]}
  gates _ i := [{source := i, anchor := .start}]

def clock (profile : Issue) := (backend profile).model.prepend front

theorem erase (p : Issue) : (clock p).Refines (backend p).model :=
  front.refines _

theorem pairs_open : (clock .pairs).Refines (clock .openPipe) := by
  apply Model.relax
  · rfl
  intro u t
  change rate .pairs u ≤ rate .openPipe u
  cases u <;> first | exact Nat.le_refl _ | decide

theorem ports_pairs : (clock .ports).Refines (clock .pairs) := by
  apply Model.relax
  · rfl
  intro u t
  change rate .ports u ≤ rate .pairs u
  cases u <;> first | exact Nat.le_refl _ | decide

end Accelerando.V3
