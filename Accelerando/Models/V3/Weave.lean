import Accelerando.Bounds.Contacts
import Accelerando.Models.V3.Packets

namespace Accelerando.V3.Weave
open Joint Palette

/-- Names are opaque. In particular a hand-chosen name never grants a
    different price. A packet partner is a second execution occurrence. -/
structure Beat (I : Type) where
  form : Form
  inputs : List I := []
  banks : List Nat := []
  twin : Option (I × Bool) := none
  deriving DecidableEq, Repr

structure Stream (I : Type) where
  order : List I
  beat : I → Beat I

variable {I : Type}

def Beat.well (b : Beat I) (i : I) (s : Stream I) : Prop :=
  ((loads b.form + stores b.form > 0) ↔ b.banks ≠ []) ∧
  (∀ j ∈ b.banks, j < 8) ∧
  ∀ j lead, b.twin = some (j,lead) →
    b.form = .vectorStore ∧ j ∈ s.order ∧ (s.beat j).twin = some (i,!lead)

def Stream.Well (s : Stream I) :=
  s.order.Nodup ∧ ∀ i ∈ s.order, (s.beat i).well i s

def Beat.setup (b : Beat I) :=
  loads b.form + stores b.form > 0 && b.twin.all Prod.snd

def Beat.due (b : Beat I) : List (Draw V3.Unit) :=
  (if b.setup then [{unit := .setup}] else []) ++ b.banks.map fun j => {unit := .bank j}

def Beat.bill (b : Beat I) (r : Route V3.Unit) : Route V3.Unit :=
  {r with uses := r.uses ++ b.due}

def Stream.frame (s : Stream I) : Frame I V3.Unit where
  order := s.order
  front i := V3.dispatch (s.beat i).form
  routes i :=
    let b := s.beat i
    (V3.routes b.form).map b.bill
  links i :=
    let b := s.beat i
    (b.inputs.map fun j => {fromJob := j, lag := lag (s.beat j).form b.form}) ++
      b.twin.toList.map fun (j,_) => {fromJob := j,anchor := .start}

def Stream.width (s : Stream I) (i : I) := (role (s.beat i).form).bytesIn

def supply (r : V3.Unit) (_ : Nat) := Packets.supply .ports r

def model (I : Type) [DecidableEq I] : Model (Stream I) V3.Unit :=
  ⟨supply,fun s => s.frame.jobs⟩

theorem read (s : Stream I) (i : I) (_ : i ∈ s.frame.order) (r : Route V3.Unit)
    (h : r ∈ s.frame.routes i) :
    s.width i ≤ 16 * meter .load ⟨0,r⟩ := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  have price (f : Form) :
      ∀ u ∈ V3.routes f, (role f).bytesIn ≤ 16 * meter .load ⟨0,u⟩ := by
    cases f <;> decide +kernel
  refine Nat.le_trans (price _ v hv) (Nat.mul_le_mul_left 16 ?_)
  simp [meter,Beat.bill,demand]

end Accelerando.V3.Weave
