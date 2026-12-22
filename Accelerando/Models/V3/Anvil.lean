import Accelerando.ISA.AArch64.Lower
import Accelerando.Models.V3.Spur

namespace Accelerando.V3.Anvil
open AArch64.Anvil

/-- Producers and consumers share the scalar time reference. -/
def ready : Form → Nat
  | .vector => 2
  | _ => 0

def latency : Form → Nat
  | .single | .pair => 4
  | .wide => 8
  | .vector => 4
  | _ => 1

theorem interface_time (f : Form)
    (live : f ∈ [.single,.pair,.wide,.integer,.vector,.choice,.ret]) :
    ∀ r ∈ routes f, latency f = r.duration +
      (if f = .wide ∨ f = .vector then 2 else 0) := by
  cases f <;> first | decide +kernel | simp at live

abbrev Op (n : Nat) := Event n 8

structure Table (n : Nat) where
  events : List (Op n)
  slots : Scalar.Plan

variable {n : Nat}
namespace Table

def path (t : Table n) : Trace := t.events.map fun e => ⟨e.form,[]⟩

def issued (t : Table n) (i : Nat) := (t.slots[i]?.map Joint.Slot.start).getD 0

def reply (t : Table n) := Scalar.due t.path t.slots

def served (t : Table n) : Spur.Replies n 8 Ports :=
  fun p j =>
    let rows := (t.events[p.1]?.map fun e => e.rows p.2 j).getD []
    rows.take (Scalar.width (Scalar.formAt t.path p.1) p.2)

theorem fits (t : Table n) : Scalar.Width t.path (fun j p => t.served p j) := by
  intro j p
  simp only [served,List.length_take]
  omega

def advance (t : Table n) (i : Nat) (e : Op n) (s : File Nat) : File Nat :=
  fun r => if r ∈ e.dst then t.issued i + latency e.form else s r

def need (t : Table n) (i d : Nat) (e : Op n) :=
  if e.form = .ret then d else t.issued i + ready e.form

def allows (t : Table n) (d : Nat) : Nat → File Nat → List (Op n) → Prop
  | _,_,[] => True
  | i,s,e::es => (∀ r ∈ e.args, s r ≤ t.need i d e) ∧
    t.allows d (i+1) (t.advance i e s) es

end Table

/-- Check resource use and read-after-write ordering on the same
    events and slots. Each call starts with all registers ready. -/
def meets (m : Issue) (events : List (Op n)) (d : Nat) :=
  ∃ plan, let t : Table n := ⟨events,plan⟩
          (backend m).Run t.path plan d ∧ t.allows d 0 (fun _ => 0) events

theorem Table.later {t : Table n} {i d b : Nat} {f : File Nat} {es : List (Op n)}
    (h : t.allows d i f es) (le : d ≤ b) : t.allows b i f es := by
  induction es generalizing f i with
  | nil => trivial
  | cons e es ih =>
    refine ⟨fun r hr => Nat.le_trans (h.1 r hr) ?_, ih h.2⟩
    unfold need; split <;> omega

theorem later {m : Issue} {d b : Nat} {es : List (Op n)}
    (h : meets m es d) (le : d ≤ b) : meets m es b := by
  obtain ⟨slots,run,valid⟩ := h
  exact ⟨slots,⟨run.legal,fun s mem => Nat.le_trans (run.done s mem) le⟩, Table.later valid le⟩

end Accelerando.V3.Anvil
