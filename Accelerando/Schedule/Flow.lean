import Accelerando.Schedule.Pace

namespace Accelerando.Joint
variable {R T S : Type} {runs : List (Delivery R)}

def elapsed (p : Plan R) := p.foldr (fun s t => max s.finish t) 0

theorem elapsed_le {p : Plan R} {d : Nat} : elapsed p ≤ d ↔ Done p d := by
  induction p with
  | nil => simp [elapsed,Done]
  | cons s p ih => simp [elapsed,Done,Nat.max_le] at ih ⊢; exact fun _ => ih

theorem ends (p : Plan R) : Done p (elapsed p) := elapsed_le.mp (Nat.le_refl _)

/-- Flow time is the sum of response times, not the time of the last completion. -/
def flow (rs : List (Delivery R)) := demand (fun r => elapsed r.plan) rs

theorem flow_trim (rs : List (Delivery R)) (n : Nat) :
    flow (rs.map (Delivery.trim n)) ≤ flow rs := by
  simp only [flow,demand,List.map_map,Function.comp_def]
  apply demand_mono
  intro r _
  exact elapsed_le.mpr fun _ hs => ends _ _ (List.mem_of_mem_drop hs)

variable [DecidableEq R] {cap : Supply R} {jobs : List (Job R)} {period limit : Nat}

theorem Pace.flow_bound (h : Pace cap jobs period limit runs) : flow runs ≤ runs.length * limit := by
  have bound := demand_mono (f := fun r : Delivery R => elapsed r.plan)
    (g := fun _ => limit) (xs := runs) fun r hr => elapsed_le.mpr (h.response _ hr).2
  simpa [flow,demand,List.map_const'] using bound

/-- One line supports several attainable rate/response pairs. The lower
    bound quantifies over every schedule, not just the advertised deadline. -/
structure Support (m : Model T R) (c : Contract S) (eligible : Behavior S T → Prop)
    (witness : Behavior S T) (goal : Point) (a b price : Nat) : Prop where
  correct : Implements witness c
  allowed : eligible witness
  attain : ∀ t, witness.Run c t → ∃ rs, rs.length = goal.calls ∧
    Pace m.supply (m.lower t) goal.ticks goal.latency rs ∧
    a * goal.ticks + b * flow rs = price * goal.calls
  exclude : ∀ q, eligible q → Implements q c → ∃ t, q.Run c t ∧
    ∀ p d rs, Pace m.supply (m.lower t) p d rs → price * rs.length ≤ a * p + b * flow rs

end Accelerando.Joint
