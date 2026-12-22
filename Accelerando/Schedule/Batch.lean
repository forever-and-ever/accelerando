import Accelerando.Schedule.Deadline
import Accelerando.Schedule.Pace
import Accelerando.Schedule.Rail

namespace Accelerando.Joint
variable {R X : Type} [DecidableEq R]

/-- Independent invocations, one absolute time axis. No assumption
    that they have the same jobs, periods, or amounts of work. -/
structure Batch (cap : Supply R) (jobs : X → List (Job R)) (plan : X → Plan R)
    (xs : List X) (d : Nat) : Prop where
  localFit : ∀ i ∈ xs, Legal cap .single (jobs i) (plan i)
  pooled : Fits cap (footprint .single (xs.flatMap plan))
  done : Done (xs.flatMap plan) d

variable {cap : Supply R} {jobs : X → List (Job R)} {plan : X → Plan R}
    {xs : List X} {d : Nat}

theorem Batch.cut (ok : Batch cap jobs plan xs d)
    (unit : R) (rate lag : Nat) (charge : X → Nat) (supply : ∀ t, cap unit t ≤ rate)
    (trails : ∀ i ∈ xs, ∀ j ∈ jobs i, Trails unit lag j)
    (hard : ∀ i ∈ xs, Legal cap .single (jobs i) (plan i) →
      charge i ≤ demand (meter unit) (plan i)) :
    demand charge xs ≤ (d-lag)*rate := by
  have all : Clearance unit lag (xs.flatMap plan) := by
    intro s hs
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hs
    exact (ok.localFit x hx).clearance (trails x hx) s mem
  refine Nat.le_trans ?_ (all.volume supply ok.pooled ok.done)
  rw [demand_bind]
  exact demand_mono fun i hi => hard i hi (ok.localFit i hi)

namespace Rail
variable (enroll : X → Ticket R)

/-- Assign each call the offset of its first tile. -/
def number (a : Nat) : List X → List (Nat × X)
  | [] => []
  | x::xs => (a,x) :: number (a+(enroll x).count) xs

def placedAt (x : Nat × X) := (enroll x.2).place x.1

omit [DecidableEq R] in
theorem ordered (a : Nat) (xs : List X) :
    (number enroll a xs).flatMap (placedAt enroll) = stream a (xs.map enroll) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,number,stream,List.flatMap_cons,ih,placedAt]

omit [DecidableEq R] in
theorem end_index (a : Nat) (xs : List X) {q : Nat × X} (mem : q ∈ number enroll a xs) :
    q.1 + (enroll q.2).count ≤ a + volume (xs.map enroll) := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x xs ih =>
    simp only [number,List.mem_cons] at mem
    change _ ≤ a + ((enroll x).count + volume (xs.map enroll))
    rcases mem with rfl | rest
    · exact Nat.add_le_add_left (Nat.le_add_right ..) _
    rw [← Nat.add_assoc]
    exact ih _ rest

theorem Valid.batch {row : Rail R} {q p : Nat} (rail : row.Valid cap q p) (lo : 0 < q)
    (paid : ∀ x, row.Honored (enroll x))
    (checked : ∀ x a, placed .single (jobs x) ((enroll x).place a))
    (done : ∀ x a, a + (enroll x).count ≤ volume (xs.map enroll) →
      Done ((enroll x).place a) d) :
    Batch cap (jobs ∘ Prod.snd) (placedAt enroll) (number enroll 0 xs) d := by
  have pool : Fits cap (footprint .single ((number enroll 0 xs).flatMap (placedAt enroll))) := by
    rw [ordered]
    apply rail.online lo
    intro i mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    exact paid x
  refine ⟨?_,pool,?_⟩
  · intro i hi
    refine ⟨by decide,checked _ _,pool.thin (footprint_sublist ?_ _)⟩
    rw [List.flatMap_def]
    exact List.sublist_flatten_of_mem (List.mem_map_of_mem hi)
  intro s hs
  obtain ⟨i,hi,slot⟩ := List.mem_flatMap.mp hs
  exact done i.2 i.1 (by simpa using end_index enroll 0 xs hi) _ slot

end Rail
end Accelerando.Joint
