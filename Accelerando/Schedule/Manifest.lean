import Accelerando.Schedule.Convoy

namespace Accelerando.Joint

/-- Release history. A future request and a missing request look the same. -/
abbrev Notice := Nat → Option (Nat × Nat)

def notice (r w : Nat → Nat) (n t : Nat) : Notice :=
  fun i => if i < n ∧ r i ≤ t then some (r i,w i) else none

abbrev Orders (p : Pool) (R : Type) := Issue R × List (Nat × Fin p.channels)

abbrev Marshal (p : Pool) (R : Type) := Nat → Notice → Nat → Orders p R

variable {R G : Type} {p : Pool}

def orders (t : Nat) (z : Plan R) (q : Nat) (f : Nat → p.Fill) : Orders p R :=
  (Controller.decisions z t,(List.range q).filterMap fun j =>
    if (f j).start = t then some (j,(f j).lane) else none)

def Directs (m : Marshal p R) (r w : Nat → Nat) (n : Nat) (plans : Nat → Plan R)
    (fills : Pool.Key → p.Fill) :=
  ∀ t i, m t (notice r w n t) i =
    if i < n then orders t (plans i) (w i) (fun j => fills (i,j)) else ([],[])

namespace Convoy
variable (v : Convoy p) (score : Nat → Score G R) (r w : Nat → Nat)

def marshal (slot : Nat → Nat → Nat := fun _ j => j) : Marshal p R := fun t view i =>
  match view i with
  | none => ([],[])
  | some (_,q) =>
    let a := fun k => ((view k).getD (0,0)).1
    let b := fun k => ((view k).getD (0,0)).2
    orders t (v.placement a b i (score q)) q (fun j => v.fill a b (i,slot q j))

/-- Register-free control: the length is the sole program input to
    the timing policy. The plan must still execute the real dataflow. -/
theorem follows (n : Nat) (sorted : ∀ i j, i ≤ j → r i ≤ r j)
    (slot : Nat → Nat → Nat := fun _ j => j) :
    Directs (v.marshal score slot) r w n (fun i => v.placement r w i (score (w i)))
      (fun k => v.fill r w (k.1,slot (w k.1) k.2)) := by
  intro t i
  by_cases seen : i < n ∧ r i ≤ t
  · let view := notice r w n t
    let a := fun k => ((view k).getD (0,0)).1
    let b := fun k => ((view k).getD (0,0)).2
    have same (k : Nat) (le : k ≤ i) : a k = r k ∧ b k = w k := by
      have rel := Nat.le_trans (sorted _ _ le) seen.2
      simp [a,b,view,notice,rel,show k < n from Nat.lt_of_le_of_lt le seen.1]
    have next : v.fromLine a b i = v.fromLine r w i := by
      unfold fromLine Pool.Booking.start Pool.Booking.resume
      rw [(same i (Nat.le_refl _)).1,
        Pool.Booking.causal p v.drain a b r w (fun j h => same j (by omega))]
    have published : notice r w n t i = some (r i,w i) := if_pos seen
    rw [marshal,published,if_pos seen.1]
    change orders t (v.placement a b i (score (w i))) _ (fun j => v.fill a b (i,slot (w i) j)) = _
    simp only [placement,time,origin,fill,index,next]
  have missing : notice r w n t i = none := if_neg seen
  rw [marshal,missing]
  by_cases existsCall : i < n
  · rw [if_pos existsCall]
    have late : t < r i := by omega
    apply Prod.ext
    · symm
      apply List.filterMap_eq_nil_iff.mpr
      rintro ⟨s,j⟩ mem
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx mem)
      have early : t < (v.time r w i (score (w i))).atTick x.start :=
        Nat.lt_of_lt_of_le late (Nat.le_trans (v.ready r w i) (v.scale.mono (Nat.le_add_right ..)))
      exact if_neg (Nat.ne_of_gt early)
    symm
    apply List.filterMap_eq_nil_iff.mpr
    intro j _
    have early : t < (v.fill r w (i,slot (w i) j)).start := by
      rw [v.opens]
      exact Nat.lt_of_lt_of_le late (Nat.le_trans (v.ready r w i)
        (v.scale.mono (Nat.le_add_right ..)))
    exact if_neg (Nat.ne_of_gt early)
  rw [if_neg existsCall]

/-- By the time the second successor can start, every instruction
    and fill of this call has drained. -/
theorem contexts {i j : Nat} (later : i+1 < j) (room : v.drain ≤ w (i+1)) :
    v.deadline r w (i+1) ≤ v.scale.time (v.origin r w j) := by
  apply v.scale.mono
  have next := v.ordered r w later
  have wait := Nat.le_trans v.clear (Nat.mul_le_mul_right v.stride room)
  have first := (Pool.Booking.entrance p v.drain r w (i+1)).2
  unfold boundary
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ first) wait) next

end Convoy
end Accelerando.Joint
