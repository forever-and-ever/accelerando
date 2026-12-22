import Accelerando.Bounds.Locations
import Accelerando.Models.V3.Cuts

namespace Accelerando.V3.Packets
open Palette Joint
open AArch64.Block (Form)

/-- The address charge attached to every old beat is now just the
    redundant limit of three loads plus two stores. Count setups separately. -/
def supply (p : V3.Issue) : V3.Unit → Nat
  | .address => 5
  | u => rate p u

def core (p : V3.Issue) : Fabric Form V3.Unit :=
  {backend p with supply := fun r _ => supply p r}

structure Group (L : Type) where
  beats : List Nat
  sectors : List L
  deriving DecidableEq, Repr

structure Trace (L : Type) where
  ops : V3.Trace
  groups : List (Group L)

variable {L : Type}

def bookings (tr : Trace L) : List (Packet L V3.Unit) :=
  tr.groups.map fun q => ⟨q.beats.map (tr.ops.length + ·),q.sectors,[.setup]⟩

/-- Every normalized memory operation participates once. Rivals may
    group any two vector stores, even if no instruction can do so. -/
def formed (tr : Trace L) : Bool :=
  let billed := tr.groups.flatMap Group.beats
  let traffic := tr.ops.zipIdx.filterMap fun (n,i) =>
    if loads n.form + stores n.form > 0 then some i else none
  let pair := fun (i : Nat) => tr.ops[i]?.any fun n => n.form == .vectorStore
  decide billed.Nodup && billed.all (· ∈ traffic) && traffic.all (· ∈ billed) &&
    tr.groups.all fun q =>
      match q.beats with
      | [_] => true
      | [i,j] => pair i && pair j
      | _ => false

def layer (color : L → V3.Unit) := Packet.calendar color bookings

def base (p : V3.Issue) : Model (Trace L) V3.Unit :=
  ((core p).model.prepend front).onTrace Trace.ops

def model (p : V3.Issue) (color : L → V3.Unit) := (base p).prepend (layer color)

theorem strip (p : V3.Issue) (color : L → V3.Unit) :
    (model p color).Refines ((core p).model.onTrace Trace.ops) :=
  (Front.refines _ _).trans ((Front.refines _ _).onTrace _)

theorem six_bound (p : V3.Issue) : six.Valid alphabet (core p) :=
  (six_valid p).rebudget _

theorem nine_bound (p : V3.Issue) : nine.Valid alphabet (core p) :=
  (nine_valid p).rebudget _

theorem memory {p : V3.Issue} {tr : V3.Trace} {n : Nat} {batch : Train V3.Unit}
    (h : Repeats (core p).supply ((core p).model.lower tr) n batch) :
    batch.length * work loads tr ≤ n * 3 ∧ batch.length * work stores tr ≤ n * 2 ∧
      batch.length * (work loads tr + work pairs tr) ≤ n * rate p .result := by
  have cap (r : V3.Unit) (charge : Form → Nat)
      (pays : ∀ f, ∀ entry ∈ routes f, charge f ≤ meter r ⟨0,entry⟩) :
      batch.length * work charge tr ≤ n * supply p r :=
    Fabric.capacity r _ _ (fun _ => Nat.le_refl _) (fun f s => pays f s.route) h
  refine ⟨?_,?_,?_⟩
  · exact cap .load loads (by intro f; cases f <;> decide +kernel)
  · exact cap .store stores (by intro f; cases f <;> decide +kernel)
  rw [← work_add]
  exact cap .result _ (by intro f; cases f <;> decide +kernel)

end Accelerando.V3.Packets
