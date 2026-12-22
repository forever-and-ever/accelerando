import Accelerando.Models.Zen2.Weir
import Accelerando.Schedule.Collapse

namespace Accelerando.Zen2.Weir
open Joint Joint.Scoreboard X86.Vex

def latency (op : Op) (split : Bool) := match op with
  | .memory .. | .subtract .. => (read split).duration
  | _ => (execute split op).duration

def caption (b : Nat) (e : Event) : Caption Nat :=
  ⟨observe b e.touch,latency e.op (splitAt e.touch)⟩

def synopsis (xs : Tape) :=
  (xs.filter (Caption.charged .front)).map fun s =>
    Caption.mk s.probe s.op.execute.duration

/-- The auxiliary operation of a split instruction does not buy
    another reorder entry or another authorization. -/
theorem pieces (op : Op) (s : Bool) (p : Probe Nat) :
    Caption.faithful .front (decode op s p) ∧
    synopsis (decode op s p) = [⟨p,latency op s⟩] := by
  cases op <;> refine ⟨?_,rfl⟩
  all_goals
    intro a mem extra
    simp only [decode,List.mem_cons,List.not_mem_nil,or_false] at mem
    first
    | subst a; contradiction
    | rcases mem with rfl|rfl
      · contradiction
      · rfl

theorem synopsisOf (b : Nat) (xs : List Event) :
    Caption.faithful .front (tape b xs) ∧ xs.map (caption b) = synopsis (tape b xs) := by
  induction xs with
  | nil => exact ⟨by intro s mem; contradiction,rfl⟩
  | cons e xs ih =>
    have h := pieces e.op (splitAt e.touch) (observe b e.touch)
    rw [show tape b (e::xs) = decode e.op (splitAt e.touch) (observe b e.touch) ++
      tape b xs from List.flatMap_cons]
    constructor
    · intro s mem
      rcases List.mem_append.mp mem with first|later
      · exact h.1 s first
      exact ih.1 s later
    rw [List.map_cons,ih.2]
    have fold (x y : Tape) : synopsis (x++y) = synopsis x ++ synopsis y := by
      simp only [synopsis,List.filter_append,List.map_append]
    rw [fold,h.2]
    rfl

end Accelerando.Zen2.Weir
