import Accelerando.Schedule.Dwell

namespace Accelerando.Joint
open Rail

variable {R : Type}

/-- A balance is itself a calendar. The last block can leave slots
    unspent; no block can manufacture them. -/
def Voucher [DecidableEq R] (row : Rail R) (a n : Nat) (before after work : Plan R) :=
  Under (work ++ after) (before ++ row.segment a n)

namespace Voucher
variable [DecidableEq R] {row : Rail R} {a n m q p : Nat} {r s t x y : Plan R}

instance : Decidable (Voucher row a n r s x) := by unfold Voucher Under; infer_instance

theorem join (u : Voucher row a n r s x) (v : Voucher row (a+n) m s t y) :
    Voucher row a (n+m) r t (x++y) := by
  intro unit tick
  specialize u unit tick
  specialize v unit tick
  simp only [Rail.split,footprint,List.flatMap_append,load_append] at u v ⊢
  omega

/-- Borrow unused capacity from a later block. A negative balance
    at a seam has to be funded before the final calendar can close. -/
theorem borrow (u : Voucher row a n s r x) (v : Voucher row (a+n) m t s y) :
    Voucher row a (n+m) t r (x++y) := by
  intro unit tick
  specialize u unit tick
  specialize v unit tick
  simp only [Rail.split,footprint,List.flatMap_append,load_append] at u v ⊢
  omega

theorem cash (u : Voucher row a n [] s x) : Under x (row.segment a n) :=
  (Under.thin (List.sublist_append_left _ _)).trans u

theorem move (cycle : row.Cyclic q p) (k : Nat) (u : Voucher row a n r s x) :
    Voucher row (k*q+a) n (r.map (Slot.delay (k*p))) (s.map (Slot.delay (k*p)))
      (x.map (Slot.delay (k*p))) := by
  have h := Under.delay u (k*p)
  simpa only [Voucher,List.map_append,segment,List.map_flatMap,Nat.add_assoc,cycle.shift]
    using h

end Voucher

namespace Scoreboard
variable {K : Type} {z : Tile K R}

theorem translatedPlan (f : Nat) (z : Tile K R) :
    plan (stretch f f z) = (plan z).map (Slot.delay f) := by
  simp [plan,stretch,List.map_flatMap,List.flatMap_map,Beat.front,Beat.back,Beat.stretch,Slot.delay]

theorem future (f : Nat) (z : Tile K R) : Service.From f (plan (stretch f f z)) := by
  rw [translatedPlan]
  intro slot mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.le_add_right ..

theorem located (f d : Nat) (h : Done (plan z) d) : Done (plan (stretch f f z)) (f+d) := by
  rw [translatedPlan]
  intro slot mem
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc ..)) (Nat.add_le_add_left (h b hb) _)

theorem plan_append (a b : Tile K R) : plan (a ++ b) = plan a ++ plan b :=
  List.flatMap_append

variable [DecidableEq K]
theorem Run.delay {s t : File K Nat} (ok : Run s t z) (f : Nat) :
    Run (advance f f s) (advance f f t) (Scoreboard.stretch f f z) := by
  have gap : Gap z 0 := by
    induction z generalizing s with
    | nil => exact fun _ h => nomatch h
    | cons b z ih =>
      rw [Gap,List.forall_mem_cons]
      exact ⟨by simpa using ok.1.2.2.2.1,ih ok.2⟩
  exact ok.stretch gap (Nat.le_refl _)

end Scoreboard
end Accelerando.Joint
