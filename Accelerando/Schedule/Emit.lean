import Accelerando.Schedule.Dispatch
import Accelerando.Schedule.Governor

namespace Accelerando.Joint.Dispatch
open Controller Scoreboard
variable {G R : Type}

def issue (d : Option (Dispatch G R)) : Issue R :=
  match d with
  | none => []
  | some h => if h.live then decisions (plan h.renamed) (h.progress-1) else []

def sends (d : Option (Dispatch G R)) (j : Nat) : Prop :=
  match d with
  | none => False
  | some h => h.send j

private theorem future [DecidableEq G] {z : Tile G R} {s u : Scoreboard.File G Nat}
    (run : Run s u z) (t : Nat) :
    ∃ rest, plan z = plan (z.filter (fun b => decide (b.enter < t+1))) ++ rest ∧
      Service.From (t+1) rest := by
  induction z generalizing s with
  | nil => exact ⟨[],rfl,fun _ m => nomatch m⟩
  | cons b z ih =>
    by_cases h : b.enter < t+1
    · obtain ⟨tail,eq,late⟩ := ih run.2
      refine ⟨tail,?_,late⟩
      rw [List.filter_cons_of_pos (by simpa using h)]
      change [b.front,b.back] ++ plan z = ([b.front,b.back] ++ _) ++ _
      rw [eq,List.append_assoc]
      rfl
    have rest := run.2.opening
    have low (x : Slot R) (m : x ∈ plan z) : t+1 ≤ x.start :=
      Nat.le_trans (show t+1 ≤ b.enter by omega) (rest x m)
    have no : (b::z).filter (fun x => decide (x.enter < t+1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      rcases List.mem_cons.mp ha with rfl|inTail
      · simp [h]
      have member : a.front ∈ plan z := List.mem_flatMap.mpr ⟨a,inTail,List.mem_cons_self⟩
      have le : t+1 ≤ a.enter := low a.front member
      simp; omega
    refine ⟨plan (b::z),by rw [no]; rfl,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with left|right
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at left
      have le := run.1.2.2.2.1
      rcases left with rfl|rfl
      · change _ ≤ b.enter; omega
      change _ ≤ b.issue; omega
    exact low x right

theorem localIssue [DecidableEq G] {s : Score G R}
    (ok : Run (empty 0) (empty s.span) s.tile) (xs : Station.Tape Nat G R) (g n t : Nat) :
    decisions ((plan s.tile).map s.clock.warp) t = issue (some (record s xs g n t)) := by
  rw [s.clock.choose]
  unfold issue record
  dsimp only
  split
  · next h =>
      obtain ⟨tail,eq,late⟩ := future ok (s.clock.count t)
      rw [eq,Service.Stage.future late,s.clock.unit,h]
      simp
  rfl

theorem shift {c u w : Cadence} {a : Nat} (eq : ∀ i, w.atTick i = c.atTick (a+u.atTick i))
    (p : Plan R) (t : Nat) :
    decisions (p.map w.warp) t =
      if c.live t then
        if a ≤ c.count t then decisions (p.map u.warp) (c.count t-a) else []
      else [] := by
  unfold decisions
  suffices ∀ n, ((p.map w.warp).zipIdx n).filterMap (fun (s,i) =>
        if s.start = t then some (i,s.route) else none) =
      if c.live t then if a ≤ c.count t then
        ((p.map u.warp).zipIdx n).filterMap (fun (s,i) =>
          if s.start = c.count t-a then some (i,s.route) else none) else []
      else [] from this _
  intro n
  induction p generalizing n with
  | nil => simp
  | cons s p ih =>
    have atTick : w.atTick s.start = t ↔ c.live t ∧ a ≤ c.count t ∧
        u.atTick s.start = c.count t-a := by
          rw [eq,c.atLive]
          apply and_congr_right
          intro; omega
    simp only [List.map_cons,List.zipIdx_cons,List.filterMap_cons,ih,Cadence.warp,atTick]
    cases h : c.live t <;> by_cases k : a ≤ c.count t <;> simp [k]

end Accelerando.Joint.Dispatch
