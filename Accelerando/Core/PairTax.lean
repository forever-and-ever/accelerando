import Accelerando.Core.Quantile

namespace Accelerando
variable {K : Type}

/-- One payment per item plus the smaller mass of every unordered
    pair. The second item of each pair must pay for observing the first. -/
def pairTax (m : K → Nat) : List K → Nat
  | [] => 0
  | k::ks => m k + demand (fun j => min (m k) (m j)) ks + pairTax m ks

namespace PairTax
variable {xs ys : List K} {m f : K → Nat}

theorem invariant (m : K → Nat) (eq : xs.Perm ys) : pairTax m xs = pairTax m ys := by
  induction eq with
  | nil => rfl
  | cons k perm ih =>
    rw [pairTax,pairTax,ih,show demand (fun j => min (m k) (m j)) _ = _
      from (perm.map (fun j => min (m k) (m j))).sum_nat]
    rfl
  | swap i j ls =>
    simp only [pairTax,demand,List.map_cons,List.sum_cons,Nat.min_comm (m j) (m i)]
    omega
  | trans _ _ a b => exact a.trans b

def ranks (m : K → Nat) : List K → Nat
  | [] => 0
  | k::ks => m k + demand m ks + ranks m ks

theorem cheapest (ks : List K) : pairTax m ks ≤ ranks m ks := by
  induction ks with
  | nil => exact Nat.zero_le _
  | cons k ks ih =>
    rw [pairTax,ranks]
    exact Nat.add_le_add (Nat.add_le_add_left (demand_mono (fun _ _ => Nat.min_le_right _ _)) _) ih

theorem sorted (order : xs.Pairwise (fun i j => m j ≤ m i)) :
    pairTax m xs = ranks m xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    have cut : demand (fun j => min (m i) (m j)) xs = demand m xs := by
      exact congrArg List.sum (List.map_congr_left (fun j hj => Nat.min_eq_right (first j hj)))
    rw [pairTax,ranks,cut,ih tail]

theorem minimum (m : K → Nat) (xs : List K) :
    ∃ ys, ys.Perm xs ∧ ranks m ys = pairTax m xs := by
  let le := fun i j => decide (m j ≤ m i)
  have perm := List.mergeSort_perm xs le
  have order : (xs.mergeSort le).Pairwise (fun i j => le i j = true) :=
    List.pairwise_mergeSort (by simp [le]; intros; omega) (by simp [le]; intros; omega) xs
  refine ⟨_,perm,(sorted ?_).symm.trans (invariant m perm)⟩
  simpa only [le,decide_eq_true_eq] using order

private theorem lower {d p : Nat} (rate : ∀ i (hi : i < xs.length), (d+i+1)*p ≤ f xs[i]) :
    (d*demand m xs + ranks m xs)*p ≤ total xs m f := by
  induction xs generalizing d with
  | nil => simp [ranks,total,demand]
  | cons j xs ih =>
    have one := Nat.mul_le_mul_left (m j) (rate 0 (by simp))
    have rest := ih (d:=d+1) (fun i hi => by
      rw [show d+1+i = d+(i+1) by omega]
      exact rate (i+1) (by simpa))
    rw [ranks]
    change (d*(m j+demand m xs)+_)*p ≤ m j*f j+total xs m f
    change m j*((d+1)*p) ≤ m j*f j at one
    rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.mul_comm (m j) d] at one
    rw [Nat.add_mul d,Nat.one_mul] at rest
    rw [Nat.mul_add,show d*m j+d*demand m xs+(m j+demand m xs+ranks m xs) =
      (d*m j+m j)+(d*demand m xs+demand m xs+ranks m xs) by omega,Nat.add_mul]
    exact Nat.add_le_add one rest

theorem price {p : Nat} (rank : Quantile xs f (fun i => (i+1)*p)) (m : K → Nat) :
    pairTax m xs * p ≤ total xs m f := by
  obtain ⟨ys,perm,hi⟩ := rank
  have le := lower (m:=m) (d:=0) (f:=f) (xs:=ys) (p:=p) (by simpa only [Nat.zero_add] using hi)
  rw [Nat.zero_mul,Nat.zero_add] at le
  rw [← invariant m perm,show total xs m f = total ys m f from (perm.map _).sum_nat.symm]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (cheapest _)) le

end PairTax
end Accelerando
