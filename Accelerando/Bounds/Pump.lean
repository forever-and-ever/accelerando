import Accelerando.Core.Accountant

namespace Accelerando.Accountant
variable {X : Type} {m u d : Nat} (a : Accountant X (Fin m)) {s t : Fin m} (e : X)

/-- Any finite-state estimator bounded above on long constant tails
    pays at most the sustained rate on *every* reachable cycle of that letter. -/
theorem cycle (ceiling : ∀ xs, ∃ B, ∀ n, a.cost s (xs ++ List.replicate n e)*d ≤ n*u + B)
    (reach : a.Reach s t) (k : Nat) (fix : a.run t (List.replicate k e) = t) :
    a.cost t (List.replicate k e)*d ≤ k*u := by
  obtain ⟨xs,rfl⟩ := reach
  obtain ⟨B,h⟩ := ceiling xs
  have copies (n : Nat) :
      List.replicate (n*k) e = (List.replicate n (List.replicate k e)).flatten := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,Nat.add_comm,← List.replicate_append_replicate,ih,List.replicate_succ (n:=n),
        List.flatten_cons]
  specialize h ((B+1)*k)
  rw [cost_append,copies,a.beats fix,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at h
  apply Nat.le_of_not_gt
  intro bad
  have := Nat.mul_le_mul_left (B+1) bad
  rw [Nat.mul_succ] at this
  omega

private theorem collide (f : Nat → Fin m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  apply Classical.byContradiction
  intro none
  have inj : ((List.range (m+1)).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro i j hi hj ne eq
    rw [List.mem_range] at hi hj
    by_cases lt : i < j
    · exact none ⟨i,j,lt,by omega,eq⟩
    exact none ⟨j,i,by omega,by omega,eq.symm⟩
  have := inj.length_le_of_subset (l₂ := List.finRange m) fun i _ => List.mem_finRange i
  simp at this;omega

/-- Shorten any run of one letter to fewer than m steps, keeping
    the end state and charging each deleted step at the asymptotic
    ceiling. The shortened run need not be a prefix of the chosen
    cut in the proof. -/
theorem prune (ceiling : ∀ xs, ∃ B, ∀ n, a.cost s (xs ++ List.replicate n e)*d ≤ n*u + B)
    (reach : a.Reach s t) (n : Nat) :
    ∃ l, l < m ∧ l ≤ n ∧ a.run t (List.replicate l e) = a.run t (List.replicate n e) ∧
      a.cost t (List.replicate n e)*d ≤ a.cost t (List.replicate l e)*d + (n-l)*u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases short : n < m
    · exact ⟨n,short,Nat.le_refl _,rfl,by simp⟩
    obtain ⟨i,j,lt,le,eq⟩ := collide fun i => a.run t (List.replicate i e)
    let b := a.run t (List.replicate i e)
    have next : a.run b (List.replicate (j-i) e) = b := by
      simpa only [b,run,← List.replicate_append_replicate,List.foldl_append] using
        (show a.run t (List.replicate (i+(j-i)) e) = b by rw [show i+(j-i)=j by omega]; exact eq.symm)
    have pay := a.cycle e ceiling (a.more reach _) _ next
    obtain ⟨l,h,sm,ok,fee⟩ := ih (i+(n-j)) (by omega)
    have cut := show n = i+((j-i)+(n-j)) by omega
    have same : (i+(n-j)-l) + (j-i) = n-l := by omega
    refine ⟨l,h,by omega,?_,?_⟩
    · rw [ok]
      conv => rhs;rw [cut]
      unfold b at next
      simp only [← List.replicate_append_replicate,run,List.foldl_append] at next ⊢
      rw [next]
    have reduce : a.cost t (List.replicate n e) =
        a.cost t (List.replicate (i+(n-j)) e) + a.cost b (List.replicate (j-i) e) := by
      conv => lhs; rw [cut,← List.replicate_append_replicate,← List.replicate_append_replicate,cost_append,cost_append]
      rw [← List.replicate_append_replicate,cost_append]
      dsimp only [b] at next ⊢
      rw [next]
      omega
    rw [reduce,Nat.add_mul,← same,Nat.add_mul]
    unfold b
    omega

end Accelerando.Accountant
