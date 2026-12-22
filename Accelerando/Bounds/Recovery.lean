import Accelerando.Bounds.Pump
import Accelerando.Models.Afterglow

namespace Accelerando.Afterglow
variable {H s m L p q d B : Nat} {a : Accountant Bool (Fin m)} {start : Fin m}

private theorem peak (H s : Nat) (xs : List Bool) :
    (meter H).cost s xs ≤ 2*xs.length := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons b xs ih =>
    specialize ih (next H s b)
    rw [Accountant.cost,List.length_cons]
    change tick s b + (meter H).cost (next H s b) _ ≤ _
    unfold tick;split <;> omega

private theorem tailCap (upper : ∀ xs, a.cost start xs*q ≤ price H xs*(p*d)+B)
    (xs : List Bool) :
    ∃ c, ∀ n, a.cost start (xs ++ List.replicate n false)*q ≤ n*(p*d)+c := by
  refine ⟨(2*xs.length+H)*(p*d)+B,?_⟩
  intro n
  apply Nat.le_trans (upper _)
  let w := xs ++ List.replicate n false
  have bound : price H w ≤ 2*xs.length + H + n := by
    have b := ceiling xs (Afterglow.bound H w)
    have := peak H (lag H w) xs
    unfold w at *
    rw [price,Accountant.cost_append,(singles ..).1]
    omega
  have := Nat.mul_le_mul_right (p*d) bound
  rw [Nat.add_mul (2*xs.length+H)] at this
  change price H w * (p*d) + _ ≤ _
  omega

/-- For one run at the knee of the cost curve, every accountant
    wastes at most m−1 steps before starting to cycle. Prune all
    such runs in a long stream. Boundary error is paid only once. -/
private theorem prune (upper : ∀ xs, a.cost start xs*q ≤ price H xs*(p*d)+B)
    (n : Nat) (s : Fin m) (reach : a.Reach start s) :
    ∃ w k, (∀ t, (meter H).cost t w + k ≤ n*(H+m)) ∧
      a.cost s (List.replicate n (pulse H)).flatten*q ≤ a.cost s w*q + k*(p*d) := by
  induction n generalizing s with
  | zero => exact ⟨[],0,by simp [Accountant.cost],by simp [Accountant.cost]⟩
  | succ n ih =>
    let b := a.next s true
    have init : a.Reach start b := a.more reach [true]
    obtain ⟨l,small,le,fix,cap⟩ := a.prune false (tailCap upper) init H
    obtain ⟨ys,k,bound,fee⟩ := ih _ (a.more init (List.replicate l false))
    rw [fix] at fee
    refine ⟨pulse l ++ ys,H-l+k,?_,?_⟩
    · intro t
      rw [gap,Nat.succ_mul]
      have := bound (H-l)
      omega
    rw [List.replicate_succ,List.flatten_cons]
    change (a.fee s true + a.cost b (List.replicate H false ++ _))*q ≤
      (a.fee s true + a.cost b (List.replicate l false ++ ys))*q + _
    rw [a.cost_append,a.cost_append,fix]
    simp only [Nat.add_mul]
    omega

private theorem limit {k t c : Nat} (h : ∀ n, n*k ≤ n*t+c) : k ≤ t := by
  have := h (c+1)
  exact Nat.le_of_not_gt fun l => by
    have d := Nat.mul_le_mul_left (c+1) l
    rw [Nat.mul_succ] at d;omega

theorem states (f : a.Accurate (price H) start p q) :
    (2*H+1)*(q*q) ≤ (H+m)*(p*p) := by
  obtain ⟨d,B,pos,paid⟩ := f
  apply Nat.le_of_mul_le_mul_right (c:=d) _ pos
  apply limit (c:=B*p+B*q)
  intro n
  obtain ⟨w,k,bound,small⟩ := prune (fun xs => (paid xs).1) n start (a.reach _)
  have low := (paid (List.replicate n (pulse H)).flatten).2
  rw [ring] at low
  have high := (paid w).1
  have cut : price H w + k ≤ n*(H+m) := bound _
  have due := Nat.mul_le_mul_right (p*d) cut
  rw [Nat.add_mul] at due
  have top : a.cost start (List.replicate n (pulse H)).flatten*q ≤ n*(H+m)*(p*d)+B := by omega
  have x := Nat.mul_le_mul_right p top
  have y := Nat.mul_le_mul_right q low
  rw [Nat.add_mul,Nat.mul_right_comm _ q p] at x
  rw [Nat.add_mul] at y
  simp only [Nat.mul_assoc] at x y ⊢
  rw [Nat.mul_comm d p] at x
  rw [Nat.mul_comm d q] at y
  omega

end Accelerando.Afterglow
