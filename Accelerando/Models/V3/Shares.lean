import Accelerando.Models.V3.Triad
import Accelerando.Schedule.SplitCharge

namespace Accelerando.V3.Anvil
open Joint
variable {n d k : Nat} {t : Table n}

def supply (k : Nat) : Supply V3.Unit :=
  fun u _ => if u = .result then k else V3.rate .ports u

theorem Issued.legal (h : Issued t d k) :
    Legal (supply k) .single ((backend .ports).model.lower t.path) t.slots := by
  refine ⟨h.jobs.legal.valid,h.jobs.legal.covers,?_⟩
  intro u time
  unfold supply
  split
  · next eq => subst u; exact h.results _
  exact h.jobs.legal.resources _ _

private def q : Quote V3.Unit := ⟨.result,1⟩

private theorem row_budget (f : Form) (s : Slot V3.Unit) (live : s.route ∈ routes f)
    (isScalar : f ≠ .wide) :
    Scalar.width f false + Scalar.width f true ≤ q.fee s := by
  have facts : ∀ f, ∀ r ∈ routes f, f ≠ .wide →
      Scalar.width f false + Scalar.width f true ≤ q.fee ⟨0,r⟩ := by
    intro f; cases f <;> decide +kernel
  exact facts f _ live isScalar

theorem Issued.bound (h : Issued t d k) (j : Fin 8) {ticks : Nat} (positive : 0 < ticks) :
    (t.first j ticks).length + t.early.length ≤ ticks*k := by
  let prices := (List.range ticks).map q.stamp
  have card : cost prices (supply k) = ticks*k := by
    simp [prices,q,cost,supply,demand,Function.comp_def,Quote.stamp,List.map_const']
  rw [← card]
  refine h.legal.split_le _ _ _ ?_
  intro i s hit
  obtain ⟨e,entry⟩ := h.jobs.named hit
  have f : t.form i = e.form := by simp [Table.form,Scalar.formAt,entry]
  have slot (early : s.start < ticks) : q.fee s ≤ bill .single prices s := by
    have inc : q.stamp (Workload.single.phase (0+s.start)) ∈ prices :=
      List.mem_map_of_mem (List.mem_range.mpr (by simpa [Workload.phase] using early))
    simpa only [Slot.delay,Nat.zero_add] using! q.covered .single s 0 inc
  have route := (h.jobs.valid entry hit).1
  rw [Table.scalar,Table.vector]
  by_cases wide : t.form i = .wide
  · rw [if_neg (by simp [wide])]
    split
    · next yes =>
      have price : q.fee s = 1 := by
        rw [← f,wide] at route
        simp only [backend,routes,List.mem_singleton] at route
        simp [q,Quote.fee,route,V3.route,demand]
      exact Nat.le_trans (Nat.le_of_eq price.symm) (slot (by omega))
    exact Nat.zero_le _
  rw [if_neg (show ¬(s.start = 0 ∧ t.form i = .wide) from fun c => wide c.2), List.length_nil, Nat.add_zero]
  split
  · next on =>
    rw [List.length_append]
    have sizes := Nat.add_le_add (t.size j (i,false)) (t.size j (i,true))
    simp only [f] at sizes
    exact Nat.le_trans sizes (Nat.le_trans (row_budget _ _ route (by rwa [← f])) (slot on.1))
  exact Nat.zero_le _

end Accelerando.V3.Anvil
