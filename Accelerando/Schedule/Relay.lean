import Accelerando.Schedule.Overhang
import Accelerando.Schedule.Retirement

namespace Accelerando.Joint.Scoreboard
open Overhang

variable {G R S : Type} [DecidableEq R] {unit : R} {cap : R → Nat}
    {g : Graph S R} {bank : Table S R} {x y z : S} {age a b d n width : Nat}
    {u v : Tile G R} {f h : File G Nat}

/-- A paid stream of rename groups. It can continue one context
    or cross a call boundary to a fresh register file. -/
structure Belt (unit : R) (cap : R → Nat) (bank : Table S R)
    (age a b : Nat) (x y : S) (u : Tile G R) : Prop where
  grows : a ≤ b
  bill : Pays (ceiling cap (bank x) a) (ceiling cap (bank y) b) (plan u)
  queue : u.Pairwise (fun i j => i.enter ≤ j.enter)
  openAt : ∀ i ∈ u, a ≤ i.enter
  closes : Bounded unit age (b+age) u
  delay : Dwell age u

namespace Belt

theorem empty : Belt unit cap bank age a a x x ([] : Tile G R) :=
  ⟨Nat.le_refl _,Pays.empty,by simp,by simp,⟨rfl,by simp⟩,by simp [Dwell]⟩

theorem append (left : Belt unit cap bank age a b x y u)
    (right : Belt unit cap bank age b d y z v) :
    Belt unit cap bank age a d x z (u++v) := by
  refine ⟨Nat.le_trans left.grows right.grows,?_,?_,?_,
    left.closes.append right.closes (Nat.add_le_add_right right.grows _),
    left.delay.append right.delay⟩
  · rw [plan_append]; exact left.bill.append right.bill
  · refine List.pairwise_append.mpr ⟨left.queue,right.queue,?_⟩
    intro i hi j hj
    have := left.closes.last i hi
    have := right.openAt j hj
    omega
  exact fun i hi => (List.mem_append.mp hi).elim (left.openAt i)
    (fun hj => Nat.le_trans left.grows (right.openAt i hj))

theorem start [DecidableEq G] (safe : Potential g cap bank)
    (arc : g x y n (Pays.invoice (plan u))) (ok : Run f h u)
    (groups : Bounded unit age (n+age) u) (fast : Dwell age u) (a : Nat) :
    Belt unit cap bank age a (a+n) x y (stretch a a u) := by
  refine ⟨Nat.le_add_right ..,?_,(ok.delay a).retirement 0,?_,?_,
    fast.move (Nat.le_refl _) (Nat.le_refl _)⟩
  · rw [translatedPlan]
    exact safe.cover arc a
  · intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact Nat.le_add_right ..
  rw [Nat.add_assoc]; exact groups.delay a

theorem drained (ok : Belt unit cap bank age a b x y u) :
    Done (plan u) (b+age) := by
  intro slot mem
  obtain ⟨i,hi,whereAt⟩ := List.mem_flatMap.mp mem
  have last := ok.closes.last i hi
  have fast := ok.delay i hi
  rcases List.mem_cons.mp whereAt with rfl|more
  · exact Nat.le_trans fast.1 (Nat.le_of_lt last)
  obtain rfl := List.mem_singleton.mp more
  exact Nat.le_trans fast.2 (Nat.le_of_lt last)

end Belt

def straight : Cadence := ⟨id,fun _ => Nat.lt_succ_self _⟩

variable {I : Type} {xs : List I} {tiles : I → Tile G R} {jobs : I → List (Job R)}

/-- A seam invariant for finitely many named calls, with no drain
    between them. Count retirement on their common time axis. -/
theorem Belt.batch (safe : Potential g cap bank)
    (ok : Belt unit cap bank age a b x y (xs.flatMap tiles))
    (placed : ∀ i ∈ xs, placed .single (jobs i) (plan (tiles i)))
    (rate : cap unit ≤ width) :
    Batch (fun r _ => cap r) jobs (fun i => plan (tiles i)) xs (b+age) ∧
      Retires straight unit age (b+age) width (xs.flatMap tiles) := by
  have paid := safe.settled ok.bill
  refine ⟨?_,reclaimBundles ok.delay _ ok.queue ok.closes (fun _ => rate) paid⟩
  have eq : plan (xs.flatMap tiles) = xs.flatMap (fun i => plan (tiles i)) := by
    simp [plan,List.flatMap_assoc]
  rw [eq] at paid
  refine ⟨?_,paid,eq ▸ ok.drained⟩
  intro i hi
  refine ⟨by decide,placed i hi,paid.thin (footprint_sublist ?_ _)⟩
  rw [List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem hi)

end Accelerando.Joint.Scoreboard
