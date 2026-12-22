import Accelerando.Models.V3.Rack

namespace Accelerando.V3.Anvil
open AArch64.Anvil Spur Joint

namespace Table

variable {t : Table 16} {d k i : Nat}

/-- All loads must have been able to return two rows in the full column. -/
theorem tight (t : Table 16) (j : Fin 8) (xs : List Nat) (mem : i ∈ xs)
    (packed : 2*xs.length ≤ (xs.flatMap (t.rows j)).length) :
    t.form i ≠ .single := by
  intro one
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mem
  have size := Nat.add_le_add (t.size j (i,false)) (t.size j (i,true))
  simp only [one,Scalar.width] at size
  have u := t.cargo j a
  have v := t.cargo j b
  rw [List.length_append,List.length_cons,List.flatMap_append,List.flatMap_cons,
    List.length_append,List.length_append,rows,List.length_append] at packed
  omega

def singleFree (t : Table 16) (n : Nat) := ∀ i, i < n → t.form i ≠ .single

theorem eight {S : Type} {p : Contender 16 S} {r : File S} {x : Record} {m : Nat}
    (jobs : Issued t d k) (path : t.events = (run x p r).path)
    (early : ((compile p r).output x).ready t.reply ≤ 10)
    (late : ∀ i slot, t.slots[i]? = some slot → m ≤ i → 10 ≤ slot.start)
    (full : ¬Puncture.Free (((compile p r).output x).fence x t.served 0))
    (few : (Anvil.first p r x m).loads.length = 8) : t.singleFree m := by
  obtain ⟨j,count⟩ := payload_size jobs early late full
  intro i before one
  have existsAt : ∃ e, (run x p r).path[i]? = some e ∧ e.form = .single := by
    simp only [form,Scalar.formAt,Table.path,path,List.getElem?_map] at one
    cases h : (run x p r).path[i]? with
    | none => simp [h] at one
    | some e => exact ⟨e,rfl,by simpa [h] using one⟩
  obtain ⟨_,hit,small⟩ := existsAt
  have name := singles (s := Expr.lit ∘ r) (i := 0) (k := m)
    p (fun _ => rfl) hit small (by omega)
  rw [Nat.zero_add] at name
  exact t.tight j _ name (by rw [few]; exact count) one

def tandem (t : Table 16) (tick i : Nat) (s : Slot V3.Unit) :=
  if s.start = tick ∧ t.form i = .pair then [i] else []

def pool (t : Table 16) (tick : Nat) := collect t.slots (t.tandem tick)

/-- Price at individual ticks before rounding. Four trios of
    result slots can serve four pairs, not six. -/
theorem one (run : Issued t d 3) (tick : Nat) : (t.pool tick).length ≤ 1 := by
  let q : Quote V3.Unit := ⟨.result,1⟩
  have total : Joint.cost [q.stamp tick] (supply 3) = 3 := by rfl
  have twice : (t.pool tick).length + (t.pool tick).length ≤ 3 := by
    rw [← total]
    apply run.legal.split_le
    intro i s hit
    rw [tandem]
    split
    · next active =>
      have inc : q.stamp (Workload.single.phase (0+s.start)) ∈ [q.stamp tick] :=
        by simp [Workload.phase,active.1]
      have due : q.fee s ≤ bill .single [q.stamp tick] s := by
        simpa only [Slot.delay,Nat.zero_add] using! q.covered .single s 0 inc
      obtain ⟨e,entry⟩ := run.jobs.named hit
      have form : e.form = .pair := by simpa [Table.form,Scalar.formAt,entry] using active.2
      have route : s.route ∈ routes e.form := (run.jobs.valid entry hit).1
      rw [form] at route
      have fee : q.fee s = 2 := by
        simp only [routes,List.mem_singleton] at route
        simp [q,Quote.fee,route,V3.route,demand]
      exact Nat.le_trans (Nat.le_of_eq fee.symm) due
    exact Nat.zero_le _
  omega

def twins (t : Table 16) (j : Fin 8) :=
  ((List.range 4).flatMap t.pool).flatMap (t.rows j)

theorem thin (run : Issued t d 3) (j) : (t.twins j).length ≤ 8 := by
  have size (ticks : List Nat) : (ticks.flatMap t.pool).length ≤ ticks.length := by
    induction ticks with
    | nil => exact Nat.le_refl _
    | cons tick xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := one run tick
      omega
  have := size (List.range 4)
  rw [List.length_range] at this
  exact Nat.le_trans (t.cargo j _) (Nat.mul_le_mul_left _ this)

theorem paired {j : Fin 8} {p : Scalar.Port} (run : Issued t d 3)
    (notOne : t.form p.1 ≠ .single)
    (onTime : t.reply p ≤ 7) : t.visible j p ⊆ t.twins j := by
  intro r hit
  obtain ⟨s,paid,price⟩ := slot run hit
  have nonempty := Nat.lt_of_lt_of_le (List.length_pos_of_mem hit) (t.size j p)
  have pair : t.form p.1 = .pair := by
    generalize t.form p.1 = f at *
    cases f <;> cases h : p.2 <;> simp [h,Scalar.width,Scalar.delay] at nonempty price notOne <;>
      first | rfl | contradiction | omega
  simp only [pair,Scalar.delay] at price
  apply List.mem_flatMap.mpr
  refine ⟨p.1,List.mem_flatMap.mpr ⟨s.start,List.mem_range.mpr (by omega),?_⟩,?_⟩
  · exact mem_collect (f := t.tandem s.start) paid (by simp [tandem,pair])
  cases p with
  | mk a z =>
    cases z
    · exact List.mem_append_left _ hit
    exact List.mem_append_right _ hit

end Table

end Accelerando.V3.Anvil
