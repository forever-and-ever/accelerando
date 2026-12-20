import Accelerando.Schedule.Scoreboard

namespace Accelerando.Joint.Scoreboard
variable {K R : Type}

def Beat.stretch (front back : Nat) (b : Beat K R) : Beat K R :=
  {b with enter := front+b.enter, issue := back+b.issue}

def stretch (f g : Nat) (z : Tile K R) := z.map (Beat.stretch f g)
def advance (f g : Nat) (t : File K Nat) : File K Nat :=
  ⟨f+t.door,fun k => g+t.atName k⟩

theorem path_stretch (f g : Nat) (z : Tile K R) :
    path (stretch f g z) = path z := by simp [path,stretch,Function.comp_def,Beat.stretch]

/-- Dispatch and issue are translated independently over an inclusive
    range of skews. Negative skew (a front end running ahead) is free. -/
def Gap (z : Tile K R) (k : Nat) :=
  ∀ b ∈ z, k+b.enter ≤ b.issue

instance (z : Tile K R) (k : Nat) : Decidable (Gap z k) := by unfold Gap; infer_instance
instance (r : Route R) : Decidable (clear r) := by unfold clear; infer_instance
instance (s : File K Nat) (b : Beat K R) : Decidable (Ready s b) := by unfold Ready; infer_instance

variable [DecidableEq K] {s t : File K Nat} {z : Tile K R} {k f g d : Nat}

theorem Run.stretch (ok : Run s t z) (gap : Gap z k) (skew : f ≤ g+k) :
    Run (advance f g s) (advance f g t) (stretch f g z) := by
  induction z generalizing s with
  | nil => exact ⟨Nat.add_le_add_left ok.1 _,fun i => Nat.add_le_add_left (ok.2 i) _⟩
  | cons b z ih =>
    obtain ⟨⟨a,c,u,_,r⟩,next⟩ := ok
    rw [Gap,List.forall_mem_cons] at gap
    have synced : (advance f g s).next (b.stretch f g).op
        (b.stretch f g).enter (b.stretch f g).back.finish =
        advance f g (s.next b.op b.enter b.back.finish) := by
      simp only [File.next,advance,Beat.stretch,Beat.back,Slot.finish,Nat.add_assoc]
      congr 1
      funext i
      split <;> rfl
    rw [Scoreboard.stretch,List.map_cons,Run,synced]
    refine ⟨⟨a,c,Nat.add_le_add_left u _,?_,fun i hi => Nat.add_le_add_left (r i hi) _⟩,
      ih next gap.2⟩
    change f + b.enter ≤ g + b.issue
    omega

omit [DecidableEq K] in
theorem stretch_done (ok : Done (plan z) d) (h : f ≤ g+k) :
    Done (plan (stretch f g z)) (g+k+d) := by
  intro slot mem
  obtain ⟨b,hb,atB⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,inQ,rfl⟩ := List.mem_map.mp hb
  rcases List.mem_cons.mp atB with rfl | rest
  · have bound := ok _ (List.mem_flatMap.mpr ⟨q,inQ,List.Mem.head _⟩)
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) (Nat.add_le_add h bound)
  obtain rfl := List.mem_singleton.mp rest
  have bound := ok _ (List.mem_flatMap.mpr ⟨q,inQ,List.Mem.tail _ (List.Mem.head _)⟩)
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) (Nat.add_le_add (Nat.le_add_right ..) bound)

/-- Enumerate the full register file, using conservative bounds where a
    value no longer matters. -/
def check (names : List K) (s t : File K Nat) : Tile K R → Bool
  | [] => decide (s.door ≤ t.door) && names.all (fun i => s.atName i ≤ t.atName i)
  | b::rest => decide (Ready s b) && check names (s.next b.op b.enter b.back.finish) t rest

theorem checked {names : List K} (all : ∀ k, k ∈ names) :
    check names s t z = true ↔ Run s t z := by
  induction z generalizing s with
  | nil => simp [check,Run,File.LE,all]
  | cons b z ih => simp [check,Run,ih]

end Accelerando.Joint.Scoreboard
