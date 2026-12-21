import Accelerando.Core.Demand

namespace Accelerando.Bands
variable {V : Type} (n : V → Nat) (vs : List V)

/-- A group of n claims may be met separately or bought once.
    Read its demand diagram up to a horizontal cut h. -/
def area (h : Nat) := demand (fun v => min h (n v)) vs
def width (h : Nat) := demand (fun v => if h < n v then 1 else 0) vs

theorem step (h : Nat) : area n vs (h+1) = area n vs h + width n vs h := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [width,area,demand,List.map_cons,List.sum_cons] at ih ⊢
    split <;> omega

/-- Two diagrams over unrelated names carry exactly the same information
    as all integral prices. The intercept counts mandatory work. -/
theorem separates {U : Type} (k : U → Nat) (xs : List U) (c d : Nat) :
    (∀ h, c + area n vs h = d + area k xs h) ↔
    c = d ∧ ∀ h, width n vs h = width k xs h := by
  have zero {A : Type} (t : A → Nat) (us) : area t us 0 = 0 := by
    simp [area,demand,List.map_const']
  constructor
  · intro e
    refine ⟨by simpa only [zero,Nat.add_zero] using e 0,?_⟩
    intro h
    have := e h
    have eq := e (h+1)
    rw [step,step] at eq
    omega
  rintro ⟨rfl,w⟩ h
  induction h with
  | zero => rw [zero,zero]
  | succ h ih => rw [step,step,w]; omega

variable [DecidableEq V]

def due (paid : List V) := demand (fun v => if v ∈ paid then 0 else n v) vs

/-- A single purchase can eliminate arbitrarily many claims. -/
def buy (h : Nat) := vs.filter fun v => decide (h < n v)

theorem matchPrice (h : Nat) : due n vs (buy n vs h) + (buy n vs h).length*h = area n vs h := by
  have cost (ws : List V) (s : ws ⊆ vs) :
      due n ws (buy n vs h) + (buy n ws h).length*h = area n ws h := by
    induction ws with
    | nil => simp [due,area,buy,demand]
    | cons v ws ih =>
      have rest := ih (List.cons_subset.mp s).2
      have mem := (List.cons_subset.mp s).1
      change (if v ∈ buy n vs h then 0 else n v) + due n ws (buy n vs h) +
        (buy n (v::ws) h).length*h = min h (n v) + area n ws h
      simp only [buy,List.filter_cons,List.mem_filter,mem,true_and,decide_eq_true_eq] at rest ⊢
      split <;> (try simp only [List.length_cons,Nat.succ_mul]) <;> omega
  exact cost _ (fun _ a => a)

omit [DecidableEq V] in
private theorem reorder (f : V → Nat) {us ws : List V} (p : us.Perm ws) :
    demand f us = demand f ws := by
  unfold demand
  rw [List.sum_eq_foldr,List.sum_eq_foldr,(p.map _).foldr_eq' (by intros;omega)]

theorem price (uniq : vs.Nodup) (paid : List V) (h : Nat) :
    area n vs h ≤ due n vs paid + paid.length*h := by
  induction vs generalizing paid with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    obtain ⟨notIn,distinct⟩ := List.nodup_cons.mp uniq
    change min h (n v) + area n vs h ≤
      (if v ∈ paid then 0 else n v) + due n vs paid + paid.length*h
    split
    · next mem =>
      obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
      have pay := ih distinct (a++b)
      have sub : due n vs (a++b) ≤ due n vs (a++v::b) := by
        refine demand_mono ?_
        intro w hw
        have ne : w ≠ v := by rintro rfl; contradiction
        simp [ne]
      simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.succ_mul] at pay ⊢
      omega
    have := ih distinct paid; omega

/-- Integer duality. Buying the largest group first preserves every
    remaining cut, including prices not yet chosen. -/
theorem cover {M E : Nat} (bounds : ∀ h, area n vs h ≤ E + M*h) :
    ∃ paid : List V, paid.length ≤ M ∧ due n vs paid ≤ E := by
  induction M generalizing vs with
  | zero =>
    refine ⟨[],Nat.le_refl _,?_⟩
    have eq : due n vs [] ≤ area n vs (demand n vs) := by
      refine demand_mono ?_
      intro v hv
      obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hv
      simp [demand]; omega
    simpa using Nat.le_trans eq (bounds _)
  | succ m ih =>
    by_cases empty : vs = []
    · subst vs; exact ⟨[],Nat.zero_le _,Nat.zero_le _⟩
    let v := vs.maxOn n empty
    let tail := vs.erase v
    have p : vs.Perm (v::tail) := List.perm_cons_erase List.maxOn_mem
    have highest (x) (hx : x ∈ tail) : n x ≤ n v :=
      List.le_apply_maxOn_of_mem (p.symm.subset (List.mem_cons_of_mem v hx))
    have limit (h) (le : h ≤ n v) : area n tail h ≤ E + m*h := by
      have u := bounds h
      rw [area,reorder _ p,Nat.succ_mul] at u
      change min h (n v) + area n tail h ≤ _ at u
      omega
    have smaller (h) : area n tail h ≤ E + m*h := by
      by_cases ok : h ≤ n v
      · exact limit h ok
      refine Nat.le_trans ?_ (Nat.le_trans (limit _ (Nat.le_refl _))
        (Nat.add_le_add_left (Nat.mul_le_mul_left m (Nat.le_of_not_ge ok)) _))
      exact demand_mono fun x hx => by have := highest x hx; omega
    obtain ⟨paid,cap,cost⟩ := ih tail smaller
    refine ⟨v::paid,Nat.succ_le_succ cap,?_⟩
    rw [due,reorder _ p]
    change (if v ∈ v::paid then 0 else n v) + due n tail (v::paid) ≤ E
    rw [if_pos List.mem_cons_self,Nat.zero_add]
    refine Nat.le_trans (demand_mono ?_) cost
    intro x _
    split
    · exact Nat.zero_le _
    next miss => rw [if_neg (fun h => miss (List.mem_cons_of_mem _ h))]; exact Nat.le_refl _

end Accelerando.Bands
