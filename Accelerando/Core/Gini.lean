import Accelerando.Core.PairTax

namespace Accelerando
variable {K : Type} {xs : List K}

/-- Numerator of the Gini coefficient, over unordered pairs. -/
def disparity (m : K → Nat) : List K → Nat
  | [] => 0
  | i::is => demand (fun j => (m i-m j)+(m j-m i)) is + disparity m is

namespace PairTax
variable (m : K → Nat)

private theorem row (a : Nat) (ys : List K) :
    2*demand (fun j => min a (m j)) ys + demand (fun j => (a-m j)+(m j-a)) ys =
      ys.length*a + demand m ys := by
  induction ys with
  | nil => simp [demand]
  | cons k ks ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem gini (xs : List K) :
    2*pairTax m xs + disparity m xs = (xs.length+1)*demand m xs := by
  induction xs with
  | nil => simp [pairTax,disparity,demand]
  | cons i is ih =>
    have h := row m (m i) is
    rw [pairTax,disparity,List.length_cons]
    change _ = (is.length+1+1)*(m i+demand m is)
    rw [Nat.add_mul (is.length+1),Nat.mul_add (is.length+1),Nat.add_mul is.length 1 (m i),
      Nat.one_mul,Nat.one_mul]
    omega

private theorem mirror (xs : List K) :
    ranks m xs + ranks m xs.reverse = (xs.length+1)*demand m xs := by
  have add (i : K) (ys : List K) :
      ranks m (ys++[i]) = ranks m ys + (ys.length+1)*m i := by
    induction ys with
    | nil => simp [ranks,demand]
    | cons k ks ih =>
      rw [List.cons_append,ranks,ranks,ih,demand_append,List.length_cons,Nat.add_mul (ks.length+1),Nat.one_mul]
      simp only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
  induction xs with
  | nil => simp [ranks,demand]
  | cons i is ih =>
    rw [ranks,List.reverse_cons,add,List.length_reverse,List.length_cons]
    change _ = (is.length+1+1)*(m i+demand m is)
    rw [Nat.succ_mul (is.length+1),Nat.mul_add (is.length+1)]
    omega

theorem sharp (xs : List K) :
    ∃ ys, ys.Perm xs ∧ ranks m ys = pairTax m xs ∧
      ranks m ys.reverse = pairTax m xs + disparity m xs := by
  obtain ⟨ys,perm,h⟩ := minimum m xs
  have l := mirror m ys
  rw [perm.length_eq,show demand m ys = demand m xs from (perm.map m).sum_nat] at l
  exact ⟨ys,perm,h,by have := gini m xs; omega⟩

theorem distinct {f : K → Nat} (unique : xs.Nodup)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) :
    Quantile xs f id := by
  let le := fun i j => decide (f i ≤ f j)
  let ys := xs.mergeSort le
  have perm : ys.Perm xs := List.mergeSort_perm ..
  have order : ys.Pairwise (fun i j => le i j = true) :=
    List.pairwise_mergeSort (by simp [le]; intros; omega) (by simp [le]; intros; omega) xs
  have ne := List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp (perm.nodup_iff.mpr unique))
  refine ⟨ys,perm,?_⟩
  intro i
  induction i with
  | zero => exact fun _ => Nat.zero_le _
  | succ i ih =>
    intro hi
    have prev : i < ys.length := by omega
    have lower := ih prev
    have upper := of_decide_eq_true (List.pairwise_iff_getElem.mp order i (i+1) prev hi (by omega))
    have diff : f ys[i] ≠ f ys[i+1] := fun eq =>
      ne i (i+1) prev hi (by omega) (inj _ (perm.mem_iff.mp (List.getElem_mem prev))
        _ (perm.mem_iff.mp (List.getElem_mem hi)) eq)
    simp only [id_eq] at lower ⊢
    omega

theorem regret {f : K → Nat} (unique : xs.Nodup)
    (small : ∀ i ∈ xs, f i < xs.length)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) :
    total xs m (fun i => f i+1) ≤ pairTax m xs + disparity m xs := by
  have invert : Quantile xs (fun i => xs.length-f i) (fun i => (i+1)*1) := by
    obtain ⟨ys,perm,le⟩ := distinct (f:=fun i => xs.length-1-f i) unique
      (fun i hi j hj eq => inj i hi j hj (by have := small i hi; have := small j hj; omega))
    refine ⟨ys,perm,?_⟩
    intro i hi
    have := le i hi
    have := small _ (perm.mem_iff.mp (List.getElem_mem hi))
    simp only [id_eq,Nat.mul_one] at *
    omega
  have lower := price invert m
  rw [Nat.mul_one] at lower
  have whole : total xs m (fun i => f i+1) + total xs m (fun i => xs.length-f i) =
      (xs.length+1)*demand m xs := by
    rw [← total_add,← demand_mul]
    exact congrArg List.sum (List.map_congr_left fun i hi => by
      have := small i hi
      dsimp only
      rw [show f i+1+(xs.length-f i) = xs.length+1 by omega,Nat.mul_comm])
  have := gini m xs
  omega

end PairTax
end Accelerando
