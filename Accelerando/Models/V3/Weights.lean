import Accelerando.Bounds.Variety
import Accelerando.Models.V3.Recovery

namespace Accelerando.V3.Scalar
open Cone Mass

variable {n d : Nat} {m : Issue} {path : V3.Trace} {issue : Scalar.Plan} {seen : Rows n}

/-- A lower price for an observation at the scalar interface.
    Enough to distinguish three hypotheses without pricing the
    delivery bandwidth of vector instructions. -/
def demand (m : Issue) (n : Nat) := 16*(n + (n-slots m) + 2*(n-2*slots m) + (n-3*slots m))

def price (path : V3.Trace) (issue : Scalar.Plan) (seen : Rows n) (j : Fin 8) : Weight n :=
  fun i => 16 + (16 * missing (count path issue seen j 4) i +
    (32 * missing (count path issue seen j 5) i +
    16 * missing (count path issue seen j 6) i))

theorem threshold (h : (V3.backend m).Run path issue d) (ok : Width path seen) (j : Fin 8) :
    demand m n ≤ total (price path issue seen j) := by
  have one := throughput h ok j (t := 4) (by decide)
  have two := throughput h ok j (t := 5) (by decide)
  have three := throughput h ok j (t := 6) (by decide)
  have last := missing_bound (count path issue seen j 6)
  have before := missing_bound (count path issue seen j 4)
  have after := missing_bound (count path issue seen j 5)
  unfold price demand
  rw [add,add,add,const,scale,scale,scale]
  omega

private theorem max_price (i : Fin n) (j : Fin 8) :
    price path issue seen j i ≤ 80 := by
  unfold price missing
  repeat' first | omega | split

private theorem limit (h : (V3.backend m).Run path issue d) (ok : Width path seen)
    (j : Fin 8) (p : Port) (i : Fin n) (mem : i ∈ seen j p) :
    price path issue seen j i ≤ 2^(due path issue p) := by
  by_cases high : 7 ≤ due path issue p
  · exact Nat.le_trans (max_price i j) (Nat.le_trans (by decide : 80 ≤ 2^7)
      (Nat.pow_le_pow_right (by decide : 0 < 2) high))
  have six := received h ok j (t := 6) p (by omega) mem
  by_cases last : due path issue p = 6
  · rw [last]
    simp only [price,missing,if_pos six]
    repeat' first | split | decide
  have min : 4 ≤ due path issue p := by
    unfold due; cases formAt path p.1 <;> simp [delay]
  have second := received h ok j (t := 5) p (by omega) mem
  by_cases low : due path issue p = 4
  · simp [price,missing,six,second,received h ok j p (Nat.le_of_eq low) mem,low]
  rw [show due path issue p = 5 by omega]
  simp only [price,missing,if_pos six,if_pos second]
  split <;> decide

private theorem reply (h : (V3.backend m).Run path issue d) (ok : Width path seen)
    (j : Fin 8) (t : Nat) (p : Port) (arrived : due path issue p ≤ t) :
    bill (price path issue seen j) (view (seen j) [p]) ≤ min (2^t) 160 := by
  have contains (i) (used : view (seen j) [p] i) : i ∈ seen j p := by
    simpa [view] using used
  have size := ok j p
  have small : (seen j p).length ≤ 2 := by
    refine Nat.le_trans size ?_
    cases formAt path p.1 <;> cases p.2 <;> decide
  have paid := list_bound (w := price path issue seen j) _ contains (fun i _ => max_price i j)
  by_cases wide : 8 ≤ t
  · have e := Nat.pow_le_pow_right (by decide : 0 < 2) wide
    omega
  have one : (seen j p).length ≤ 1 := by
    refine Nat.le_trans size ?_
    unfold due at arrived
    cases eq : formAt path p.1 <;> cases p.2 <;> try decide
    all_goals rw [eq] at arrived; simp only [delay] at arrived; omega
  have capped := list_bound (w := price path issue seen j) _ contains
    (fun i uses => Nat.le_trans (limit h ok j p i (contains i uses))
      (Nat.pow_le_pow_right (by decide : 0 < 2) arrived))
  have := Nat.mul_le_mul_right (2^t) one
  omega

private def batch (due : Port → Nat) (seen : List Port) (rows : Port → List (Fin n))
    (t : Nat) : Area n := fun i => ∃ p ∈ seen, i ∈ rows p ∧ due p ≤ t

private theorem steer (h : (V3.backend m).Run path issue d) (ok : Width path seen)
    (j : Fin 8) (u : Nat) (ps : List Port) (lo : 4 ≤ u) (hi : u ≤ 6) :
    bill (price path issue seen j) (batch (due path issue) ps (seen j) u) ≤
      (u-4)*6*(2^(u-1)) + 6*2^u := by
  have cap := in_window (first := u-4) h ok j (t := u) (by omega)
  have six : slots m ≤ 6 := by cases m <;> decide
  let recent : Area n := fun i => ∃ p ∈ ps, i ∈ seen j p ∧ due path issue p = u
  let prior := batch (due path issue) ps (seen j) (u-1)
  apply Nat.le_trans (larger _ (v := fun i => prior i ∨ recent i) ?_)
  · apply Nat.le_trans (union _ _ _)
    apply Nat.add_le_add
    · have past := throughput h ok j (t := u-1) (by omega)
      have len : (count path issue seen j (u-1)).length ≤ (u-4)*6 :=
        Nat.le_trans past (Nat.mul_le_mul_left _ six)
      refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ len)
      refine list_bound _ ?_ ?_
      · rintro i ⟨p,_,on,time⟩
        exact received h ok j p time on
      rintro i ⟨p,_,on,time⟩
      exact Nat.le_trans (limit h ok j p i on) (Nat.pow_le_pow_right (by decide : 0 < 2) time)
    have len : (window path issue seen j (u-4) u).length ≤ 6 := by
      rw [show u-3-(u-4) = 1 by omega,Nat.one_mul] at cap
      exact Nat.le_trans cap six
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ len)
    refine list_bound _ ?_ ?_
    · rintro i ⟨p,_,on,time⟩
      have four : delay (formAt path p.1) = 4 := by
        unfold due at time
        cases e : formAt path p.1 <;> try rfl
        rw [e] at time; simp [delay] at time; omega
      exact delivered h ok j p (Nat.le_of_eq time) (by rw [four]; omega) on
    rintro i ⟨p,_,on,time⟩
    rw [← time]; exact limit h ok j p i on
  rintro i ⟨p,mem,on,time⟩
  by_cases e : due path issue p = u
  · exact .inr ⟨p,mem,on,e⟩
  exact .inl ⟨p,mem,on,by omega⟩

theorem tariff_valid (size : n ≤ 16) (h : (V3.backend m).Run path issue d)
    (ok : Width path seen) (j : Fin 8) :
    Tariff (due path issue) (seen j) (price path issue seen j) := by
  refine ⟨limit h ok j,?_⟩
  intro t p ps arrived early
  by_cases late : 11 ≤ t
  · have cost := list_bound (w := price path issue seen j) (u := view (seen j) (p::ps))
      (List.finRange n) (fun i _ => List.mem_finRange i) (fun i _ => max_price i j)
    rw [List.length_finRange] at cost
    have := Nat.pow_le_pow_right (by decide : 0 < 2) late
    omega
  have charge := reply h ok j t p arrived
  rw [show p::ps = [p]++ps by rfl,view_append]
  by_cases lo : 8 ≤ t
  · apply Nat.le_trans (union _ _ _)
    have delay := steer h ok j (t-4) ps (by omega) (by omega)
    have sub : ∀ i, view (seen j) ps i → batch (due path issue) ps (seen j) (t-4) i := by
      rintro i ⟨q,m,on⟩
      exact ⟨q,m,on,by have := early q m; omega⟩
    have cost := Nat.le_trans (larger _ sub) delay
    rcases (show t = 8 ∨ t = 9 ∨ t = 10 by omega) with rfl|rfl|rfl <;> omega
  have empty : ps = [] := by
    cases ps with
    | nil => rfl
    | cons q qs =>
      have wait := early q List.mem_cons_self
      unfold due at wait
      cases eq : formAt path q.1 <;> rw [eq] at wait <;> simp [delay] at wait <;> omega
  rw [empty,← view_append,List.append_nil]
  exact Nat.le_trans charge (Nat.min_le_left _ _)

end Accelerando.V3.Scalar
