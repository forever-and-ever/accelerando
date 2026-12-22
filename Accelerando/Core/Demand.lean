import Accelerando.Core.Capacity

namespace Accelerando
variable {I J : Type}

theorem demand_append (f : I → Nat) (a b : List I) :
    demand f (a ++ b) = demand f a + demand f b := by simp [demand]

theorem demand_repeat (f : I → Nat) (n : Nat) (xs : List I) :
    demand f (List.replicate n xs).flatten = n*demand f xs := by
  induction n with
  | zero => simp [demand]
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,demand_append,ih,Nat.succ_mul,Nat.add_comm]

theorem demand_bind (f : J → Nat) (xs : List I) (g : I → List J) :
    demand f (xs.flatMap g) = demand (fun x => demand f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,demand_append,ih]
    rfl

theorem demand_mono {xs : List I} {f g : I → Nat} (le : ∀ i ∈ xs, f i ≤ g i) :
    demand f xs ≤ demand g xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at le
    exact Nat.add_le_add le.1 (ih le.2)

/-- Only occurrences with a nonzero bill need distinct tickets. -/
theorem demand_embed {xs : List I} {ys : List J} {f : I → Nat} {g : J → Nat}
    (tag : I → J) (unique : xs.Nodup)
    (paid : ∀ i ∈ xs, 0 < f i → tag i ∈ ys ∧ f i ≤ g (tag i))
    (inj : ∀ i ∈ xs, 0 < f i → ∀ j ∈ xs, 0 < f j → tag i = tag j → i = j) :
    demand f xs ≤ demand g ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [List.nodup_cons] at unique
    rw [List.forall_mem_cons] at paid inj
    have step {zs : List J} (ok : ∀ j ∈ is, 0 < f j → tag j ∈ zs ∧ f j ≤ g (tag j)) :=
      ih unique.2 ok (fun j hj z k hk w =>
      inj.2 _ hj z _ (List.mem_cons_of_mem _ hk) w)
    change f i + demand f is ≤ _
    by_cases pos : 0 < f i
    · obtain ⟨mem,le⟩ := paid.1 pos
      obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
      have rest : demand f is ≤ demand g (a ++ b) := by
        apply step
        intro j hj w
        obtain ⟨other,small⟩ := paid.2 j hj w
        refine ⟨?_,small⟩
        rw [List.mem_append,List.mem_cons] at other
        rcases other with l | eq | r
        · exact List.mem_append_left _ l
        · exact False.elim (unique.1 ((inj.1 pos _ (List.mem_cons_of_mem _ hj) w eq.symm).symm ▸ hj))
        exact List.mem_append_right _ r
      rw [demand_append] at rest ⊢
      change _ ≤ demand g a + (g (tag i) + demand g b)
      omega
    rw [Nat.eq_zero_of_not_pos pos,Nat.zero_add]
    exact step paid.2

theorem demand_swap (xs : List I) (levy : I → J → Nat) (ys : List J) :
    demand (fun i => demand (levy i) ys) xs =
      demand (fun j => demand (fun i => levy i j) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons _ _ ih =>
      simp only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.zero_add] at ih ⊢
      exact ih
  | cons x xs ih =>
    rw [show demand (fun i => demand (levy i) ys) (x::xs) =
      demand (levy x) ys + demand (fun i => demand (levy i) ys) xs from rfl,ih]
    clear ih
    induction ys with
    | nil => rfl
    | cons y ys aux =>
      simp only [demand,List.map_cons,List.sum_cons] at aux ⊢
      omega

theorem demand_mul (k : Nat) (f : I → Nat) (xs : List I) :
    demand (fun x => k * f x) xs = k * demand f xs := by
  induction xs with
  | nil => simp [demand]
  | cons x xs ih =>
    simp only [demand,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    rw [ih]

end Accelerando
