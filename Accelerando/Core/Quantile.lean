import Accelerando.Core.Margin

namespace Accelerando
variable {K I : Type}

/-- A rankwise lower bound. Only the existence of an order matters;
    the order does not need to be the same for different strategies. -/
def Quantile (keys : List K) (cost : K → Nat) (curve : Nat → Nat) :=
  ∃ xs : List K, xs.Perm keys ∧ ∀ i (h : i < xs.length), curve i ≤ cost xs[i]

namespace Quantile
variable {keys : List K} {cost mass : K → Nat} {curve : Nat → Nat} {cap k : Nat}

theorem uniform (h : Quantile keys cost curve) :
    demand curve (List.range keys.length) ≤ demand cost keys := by
  obtain ⟨xs,perm,bound⟩ := h
  have step (n : Nat) (le : n ≤ xs.length) :
      demand curve (List.range n) ≤ demand cost (xs.take n) := by
    induction n with
    | zero => simp [demand]
    | succ i ih =>
      rw [List.take_succ_eq_append_getElem le,List.range_succ,demand_append,demand_append]
      exact Nat.add_le_add (ih (by omega)) (Nat.add_le_add_right (bound i le) 0)
  rw [← perm.length_eq,show demand cost keys = demand cost xs from (perm.map cost).sum_nat.symm]
  simpa only [List.take_length] using step xs.length (Nat.le_refl _)

/-- Price the first k positions at full mass and the residual at
    curve k. The witness can price one position at a time without
    sorting weights or identifying the order used by its rival. -/
theorem capped (h : Quantile keys cost curve)
    (grows : ∀ i j, i ≤ j → curve i ≤ curve j)
    (limit : ∀ x ∈ keys, mass x ≤ cap) (enough : k ≤ keys.length)
    (reserve : k*cap ≤ demand mass keys) :
    cap*demand curve (List.range k) + (demand mass keys - k*cap)*curve k ≤
      total keys mass cost := by
  obtain ⟨xs,perm,bound⟩ := h
  have step (n : Nat) (le : n ≤ xs.length) :
      cap*demand curve (List.range (min n k)) + demand mass (xs.take n)*curve k ≤
      total (xs.take n) mass cost + min n k*cap*curve k := by
    induction n with
    | zero => simp [total,demand]
    | succ i ih =>
      specialize ih (by omega)
      have payment := Nat.mul_le_mul_left (mass xs[i]) (bound i le)
      have head := limit _ (perm.subset (List.getElem_mem le))
      rw [List.take_succ_eq_append_getElem le,demand_append,total,demand_append,Nat.add_mul]
      change _ + (_ + mass xs[i]*curve k) ≤
        total (xs.take i) mass cost + mass xs[i]*cost xs[i] + _
      by_cases early : i < k
      · have gap := Nat.mul_le_mul_right (curve k - curve i) head
        have full := Nat.mul_le_mul_left cap (grows i k (by omega))
        have same := Nat.mul_le_mul_left (mass xs[i]) (grows i k (by omega))
        rw [Nat.mul_sub,Nat.mul_sub] at gap
        rw [Nat.min_eq_left (by omega)] at ih
        rw [Nat.min_eq_left early,List.range_succ,demand_append,Nat.mul_add,
          Nat.succ_mul,Nat.add_mul]
        change cap*demand curve (List.range i) + cap*curve i + _ ≤ _
        omega
      have same := Nat.mul_le_mul_left (mass xs[i]) (grows k i (by omega))
      rw [Nat.min_eq_right (by omega)] at ih
      rw [Nat.min_eq_right (by omega)]
      omega
  have result := step xs.length (Nat.le_refl _)
  rw [Nat.min_eq_right (by rw [perm.length_eq]; exact enough),List.take_length,
    show demand mass xs = demand mass keys from (perm.map mass).sum_nat,
    show total xs mass cost = total keys mass cost from (perm.map _).sum_nat] at result
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right (curve k) reserve
  omega

/-- Random coins are independent of the test input. Each choice
    may use a different order. Clear denominators once. -/
theorem mixture (xs : List I) (weight : I → Nat) (bill : I → K → Nat) {floor : Nat}
    (each : ∀ i ∈ xs, floor ≤ total keys mass (bill i)) :
    demand weight xs * floor ≤ total keys mass (fun x => total xs weight (fun i => bill i x)) := by
  have lower : demand weight xs * floor ≤ total xs weight
      (fun i => total keys mass (bill i)) := by
    rw [Nat.mul_comm,← demand_mul]
    exact demand_mono fun i hi => by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (each i hi)
  refine Nat.le_trans lower (Nat.le_of_eq ?_)
  unfold total
  refine Eq.trans ?_ (Eq.trans (demand_swap xs (fun i x => weight i*(mass x*bill i x)) keys) ?_)
  · exact congrArg (fun f => demand f xs) (funext fun i => (demand_mul _ _ keys).symm)
  apply congrArg (fun f => demand f keys)
  funext x
  rw [← demand_mul]
  exact congrArg (fun f => demand f xs) (funext fun i => Nat.mul_left_comm ..)

end Quantile
end Accelerando
