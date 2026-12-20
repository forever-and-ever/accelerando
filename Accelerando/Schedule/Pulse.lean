import Accelerando.Schedule.Arbiter

namespace Accelerando.Joint.Arbiter

variable {R A : Type}

/-- Present a growing prefix to an offer function. It may post requests
    for earlier instructions, even after the input has stopped growing.
    Allow a trace-dependent drain length only after revealing the end. -/
def pulse (extra : Nat) (offers : List A → Nat → Offers R) (endAt : List A → Nat) (xs : List A) :=
  let w := extra+1
  (List.range (max ((xs.length+extra)/w) (endAt xs))).map fun k =>
    offers (xs.take (w*(k+1))) k

theorem pulse_prefix {xs ys : List A} {extra k : Nat}
    (offers : List A → Nat → Offers R) (endAt : List A → Nat)
    (eq : xs.take ((extra+1)*(k+1)) = ys.take ((extra+1)*(k+1))) :
    feed (pulse extra offers endAt xs) k = feed (pulse extra offers endAt ys) k := by
  have seen (as : List A) (long : (extra+1)*(k+1) ≤ as.length) :
      k < max ((as.length+extra)/(extra+1)) (endAt as) := by
    apply Nat.lt_of_lt_of_le _ (Nat.le_max_left _ _)
    rw [← Nat.succ_le_iff,Nat.le_div_iff_mul_le (by omega),Nat.mul_comm]
    exact Nat.le_trans long (Nat.le_add_right _ _)
  have bound := congrArg List.length eq
  rw [List.length_take,List.length_take] at bound
  by_cases full : (extra+1)*(k+1) ≤ xs.length
  · unfold feed pulse
    rw [List.getElem?_eq_getElem (by simpa using seen xs full),
      List.getElem?_eq_getElem (by simpa using seen ys (by omega))]
    simp only [List.getElem_map,List.getElem_range,eq]
  rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)] at eq
  rw [eq]

end Accelerando.Joint.Arbiter
