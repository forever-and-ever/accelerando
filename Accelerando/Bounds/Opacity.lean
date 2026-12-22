import Accelerando.Bounds.Silhouette

namespace Accelerando.Bands
open Census
variable {X : Type} {m b q a : Nat}

namespace Fork

/-- Each row has its own label. The list stores just the multiplicities. -/
def rows (x : Fin m → Fin 2) := (List.finRange m).flatMap fun i =>
  [i.val+2-(x i).val, i.val+2+(x i).val]

theorem size (x : Fin m → Fin 2) :
    (rows x).length = 2*m ∧ demand id (rows x) = m*(m+3) ∧ ∀ n ∈ rows x, 0 < n := by
  induction m with
  | zero => simp [rows,demand]
  | succ m ih =>
    let y := fun i : Fin m => x i.castSucc
    have cut : rows x = rows y ++ [m+2-(x (Fin.last m)).val,m+2+(x (Fin.last m)).val] := by
      rw [rows,List.finRange_succ_last,List.flatMap_append,List.flatMap_map]
      rfl
    obtain ⟨n,fee,pos⟩ := ih y
    rw [cut,List.length_append,n,demand_append,fee]
    have := (x (Fin.last m)).isLt
    refine ⟨by simp;omega,?_,List.forall_mem_append.mpr ⟨pos,?_⟩⟩
    · simp only [demand,id_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Nat.succ_mul,Nat.mul_succ]
      omega
    simp;omega

theorem lookup (x : Fin m → Fin 2) (t : Fin m) :
    area id (rows x) (t.val+2) + (x t).val =
    demand (fun i : Fin m => 2*min (t.val+2) (i.val+2)) (List.finRange m) := by
  let cost := fun u => min (t.val+2) u
  have all (is : List (Fin m)) :
      demand cost (is.flatMap fun i => [i.val+2-(x i).val,i.val+2+(x i).val]) +
        is.count t*(x t).val =
        demand (fun i => 2*min (t.val+2) (i.val+2)) is := by
    induction is with
    | nil => simp [demand]
    | cons i is ih =>
      have := (x i).isLt
      rw [List.count_cons,Nat.add_mul]
      simp only [cost,demand,List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,
        List.sum_append,List.sum_cons,List.sum_nil] at ih ⊢
      by_cases eq : i = t
      · subst i; simp only [beq_self_eq_true,if_true,Nat.one_mul];omega
      simp only [beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, if_false,Nat.zero_mul]
      omega
  simpa only [area,rows,id_eq,cost,(List.nodup_finRange _).count,List.mem_finRange,if_true,Nat.one_mul]
    using all (List.finRange m)

theorem static (alphabet : Code X b) (send : List Nat → X)
    (exactPrices : ∀ xs ys, xs.length = 2*m → ys.length = 2*m →
      demand id xs = m*(m+3) → demand id ys = m*(m+3) →
      (∀ k ∈ xs, 0 < k) → (∀ k ∈ ys, 0 < k) →
      send xs = send ys → ∀ h, area id xs h = area id ys h) : 2^m ≤ b := by
  refine Code.count ((Code.index 2).array m) alphabet (fun x => send (rows x)) ?_
  intro x y eq
  obtain ⟨a,c,e⟩ := size x
  obtain ⟨u,v,w⟩ := size y
  funext t
  apply Fin.ext
  have := lookup x t
  have := lookup y t
  have := exactPrices _ _ a u c v e w eq (t.val+2)
  omega

end Fork

namespace Probe

private theorem single {V : Type} [DecidableEq V] (xs : List V) (v : V) :
    demand (fun i => if i = v then 1 else 0) xs = xs.count v := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    rw [List.count_cons]
    change (if y = v then 1 else 0) + demand _ xs = _
    by_cases eq : y = v <;> simp [ih,eq,Nat.add_comm]

private theorem plus {V : Type} (f g : V → Nat) (xs : List V) :
    demand (fun x => f x + g x) xs = demand f xs + demand g xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [demand,List.map_cons,List.sum_cons] at *
    omega

def bill (x : Fin q → Fin a) (t : Fin q) (v : Fin a) :=
  demand (fun i => demand (fun j => min 1
    ((if j = x i then 1 else 0) + (if i = t ∧ j = v then 1 else 0))) (List.finRange a))
    (List.finRange q)

theorem reveals (x : Fin q → Fin a) (t : Fin q) (v : Fin a) :
    bill x t v = q + (if v = x t then 0 else 1) := by
  have count {b : Nat} (u : Fin b) :
      demand (fun i => if i = u then 1 else 0) (List.finRange b) = 1 := by
    rw [single,(List.nodup_finRange b).count,if_pos (List.mem_finRange _)]
  have row (i) : (fun j => min 1
      ((if j = x i then 1 else 0) + (if i = t ∧ j = v then 1 else 0))) =
      (fun j => (if j = x i then 1 else 0) +
        (if j = v then if i = t ∧ v ≠ x t then 1 else 0 else 0)) := by
    funext j
    by_cases a : i = t <;> by_cases b : j = v <;> simp [a,b] <;> grind
  unfold bill
  simp only [row,plus,count]
  by_cases same : v = x t
  · simp [same,demand,List.map_const']
  have column (i : Fin q) :
      demand (fun j => if j = v then if i = t ∧ v ≠ x t then 1 else 0 else 0)
        (List.finRange a) = if i = t then 1 else 0 := by
    by_cases eq : i = t
    · simpa only [eq,true_and,ne_eq,same,not_false_eq_true,if_true] using count v
    simp [eq,demand,List.map_const']
  simp only [column,count,if_neg same]
  simp [demand,List.map_const']

/-- Only one more arrival and only price one. No assumption on how
    much work the summary took, or on how the next update is computed. -/
theorem streaming (alphabet : Code X b) (send : (Fin q → Fin a) → X)
    (answer : ∀ x y, send x = send y → ∀ t v, bill x t v = bill y t v) : a^q ≤ b := by
  refine Code.count ((Code.index a).array q) alphabet send ?_
  intro x y eq
  funext t
  have := answer _ _ eq t (x t)
  rw [reveals,reveals,if_pos rfl] at this
  split at this
  · assumption
  omega

end Probe
end Accelerando.Bands
