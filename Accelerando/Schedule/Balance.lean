import Accelerando.Schedule.Batch
import Accelerando.Schedule.Elastic

namespace Accelerando.Joint
variable {R X : Type} [DecidableEq R]

/-- A cumulative reservation envelope. A segment buys precisely the
    increase, not another copy of the whole budget. -/
def Pays (a b : Supply R) (p : Plan R) :=
  ∀ r t, a r t + load (footprint .single p) r t ≤ b r t

namespace Pays
variable {a b c : Supply R} {p q : Plan R}

theorem append (x : Pays a b p) (y : Pays b c q) : Pays a c (p ++ q) := by
  intro r t
  simp only [footprint,List.flatMap_append,load_append,← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_right (x r t) _) (y r t)

theorem empty : Pays a a [] := fun _ _ => Nat.le_refl _

theorem pay (ok : Pays a b p) (le : ∀ r t, b r t ≤ c r t) :
    Pays a c p := fun r t => Nat.le_trans (ok r t) (le r t)

def invoice (p : Plan R) : Supply R := load (footprint .single p)

theorem accounted {row : Rail R} {fund : Nat → Supply R}
    (law : ∀ i r t, fund i r t + invoice (row i) r t = fund (i+1) r t)
    {i n : Nat} (ok : Pays (fund i) (fund (i+n)) p) :
    Under p (row.segment i n) := by
  intro r t
  have full (m : Nat) :
      fund i r t + invoice (row.segment i m) r t = fund (i+m) r t := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Rail.split]
      have single : row.segment (i+m) 1 = row (i+m) := by simp [Rail.segment]
      rw [single]
      unfold invoice footprint at *
      rw [List.flatMap_append,load_append,← Nat.add_assoc,ih,law,Nat.add_assoc]
  exact Nat.le_of_add_le_add_left (Nat.le_trans (ok r t) (Nat.le_of_eq (full n).symm))

def shift (n : Nat) (a : Supply R) : Supply R :=
  fun r t => if n ≤ t then a r (t-n) else 0

theorem translate (n : Nat) (p : Plan R) (r : R) (t : Nat) :
    invoice (p.map (Slot.delay n)) r t = shift n (invoice p) r t := by
  have move (u : Draw R) (s : Slot R) :
      u.unit = r ∧ n+s.start+u.tick = t ↔
      n ≤ t ∧ u.unit = r ∧ s.start+u.tick = t-n := by
    by_cases h : u.unit = r <;> simp only [h,true_and,false_and,and_false] <;> omega
  induction p with
  | nil => simp [invoice,shift,footprint,load,demand]
  | cons s p ih =>
    unfold invoice footprint at *
    simp only [List.map_cons,List.flatMap_cons,load_append] at *
    rw [ih]
    unfold shift
    simp only [load,demand,List.map_map,Function.comp_def,Slot.draws,Slot.delay,Workload.phase,move]
    by_cases h : n ≤ t <;> simp [h,List.map_const',Function.comp_def]

theorem shift_fits (n : Nat) (ok : Fits a (footprint .single p)) :
    Fits (shift n a) (footprint .single (p.map (Slot.delay n))) := by
  intro r t
  change invoice _ _ _ ≤ _
  rw [translate]
  unfold shift
  split
  · exact ok _ _
  exact Nat.le_refl _

end Pays

namespace Scoreboard
variable {K : Type}

def deliver (z : Tile K R) := z.map Beat.front
def execute (z : Tile K R) := z.map Beat.back

theorem parts (z : Tile K R) (r : R) (t : Nat) :
    Pays.invoice (plan z) r t =
      Pays.invoice (deliver z) r t + Pays.invoice (execute z) r t := by
  induction z with
  | nil => rfl
  | cons b z ih =>
    simp only [Pays.invoice,plan,deliver,execute,List.map_cons,List.flatMap_cons,footprint,
      List.flatMap_append,List.flatMap_nil,List.append_nil,load_append] at *
    omega

/-- A local check in two time coordinates. No enumeration of the
    potentially unbounded difference between those coordinates. -/
theorem cover {z : Tile K R} {a b front back : Supply R} {f g : Nat}
    (first : Fits front (footprint .single (deliver z)))
    (second : Fits back (footprint .single (execute z)))
    (paid : ∀ r t, a r t + (Pays.shift f front r t + Pays.shift g back r t) ≤ b r t) :
    Pays a b (plan (stretch f g z)) := by
  intro r t
  have x := Pays.shift_fits f first r t
  have y := Pays.shift_fits g second r t
  have left : deliver (stretch f g z) = (deliver z).map (Slot.delay f) := by
    simp [deliver,stretch,Function.comp_def,Beat.front,Beat.stretch,Slot.delay]
  have right : execute (stretch f g z) = (execute z).map (Slot.delay g) := by
    simp [execute,stretch,Function.comp_def,Beat.back,Beat.stretch,Slot.delay]
  change _ + Pays.invoice _ _ _ ≤ _
  rw [parts,left,right]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add x y) _) (paid r t)

end Scoreboard

namespace Rail
variable {cap : Supply R} {X : Type} (enroll : X → Ticket R)

theorem Valid.repeat {row : Rail R} {q p : Nat} (rail : row.Valid cap q p)
    {x : X} {jobs : List (Job R)} {n k : Nat}
    (more : 0 < n) (busy : 0 < k)
    (paid : row.Honored (enroll x))
    (checked : ∀ a, placed .single jobs ((enroll x).place a))
    (volume : n * (enroll x).count ≤ k*q) :
    Repeats cap jobs (k*p) ((number enroll 0 (List.replicate n x)).map (placedAt enroll)) := by
  have all : ∀ i ∈ (List.replicate n x).map enroll, row.Honored i := by
    simp [List.mem_replicate]
    exact fun _ => paid
  have done : Rail.volume ((List.replicate n x).map enroll) ≤ k*q := by
    simpa [Rail.volume,demand,List.sum_replicate_nat] using volume
  have pool := rail.mixed all done
  rw [← ordered] at pool
  have len (m a : Nat) : (number enroll a (List.replicate m x)).length = m := by
    induction m generalizing a with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,number,ih]
  refine ⟨Nat.mul_pos busy rail.positive,by simpa only [List.length_map,len] using more,
    ?_,by simpa only [List.flatMap_def] using pool⟩
  intro z hz
  obtain ⟨⟨a,y⟩,mem,rfl⟩ := List.mem_map.mp hz
  have same (m a b : Nat) : (a,y) ∈ number enroll b (List.replicate m x) → y = x := by
    induction m generalizing b with
    | zero => simp [number]
    | succ m ih =>
      rw [List.replicate_succ,number,List.mem_cons]
      exact fun h => h.elim (fun e => congrArg Prod.snd e) (ih _)
  have eq := same n a 0 mem
  subst y
  refine ⟨by decide,checked a,?_⟩
  apply (Fits.unfold (Nat.mul_pos busy rail.positive) rail.fixed pool).thin
  apply footprint_sublist
  rw [List.flatMap_def]
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem mem)

end Rail
end Accelerando.Joint
