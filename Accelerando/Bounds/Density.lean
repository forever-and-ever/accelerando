import Accelerando.Bounds.Census

namespace Accelerando.Census

/-- A counting bound on every injection of a finite family into an event.
    No decision procedure for membership or enumeration of X is required. -/
def Density {X : Type} (P : X → Prop) (size pay total : Nat) :=
  ∀ ⦃m : Nat⦄ (read : Fin m → X), (∀ i j, read i = read j → i = j) →
    (∀ i, P (read i)) → m * total ≤ size * pay

namespace Density
variable {X : Type} {P Q : X → Prop} {u a b d : Nat}

theorem narrow (h : Density P u a d) (le : ∀ x, Q x → P x) : Density Q u a d :=
  fun {_} f unique inside => h f unique (fun i => le _ (inside i))

private theorem partition {Y : Type} (xs : List Y) (p : Y → Bool) :
    xs.length = (xs.filter p).length + (xs.filter (fun i => !p i)).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases h : p i <;> simp [List.filter,h] <;> omega

private theorem part {m : Nat} (h : Density P u a d) (f : Fin m → X)
    (unique : ∀ i j, f i = f j → i = j)
    (p : Fin m → Bool) (inside : ∀ i, p i → P (f i)) :
    ((List.finRange m).filter p).length * d ≤ u * a := by
  let xs := (List.finRange m).filter p
  refine h (fun i => f (xs.get i)) ?_ (fun i =>
    inside _ (List.mem_filter.mp (xs.get_mem i)).2)
  intro i j eq
  have same : xs[i.val] = xs[j.val] := unique _ _ eq
  have distinct := List.pairwise_iff_getElem.mp
    (List.Pairwise.filter p (List.nodup_finRange m))
  apply Fin.ext
  rcases Nat.lt_or_ge i.val j.val with l|r
  · exact False.elim (distinct _ _ i.isLt j.isLt l same)
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun t => distinct _ _ j.isLt i.isLt t same.symm)) r

theorem union (hp : Density P u a d) (hq : Density Q u b d) :
    Density (fun x => P x ∨ Q x) u (a+b) d := by
  classical
  intro m f unique inside
  let p := fun i => decide (P (f i))
  have cut := partition (List.finRange m) p
  rw [List.length_finRange] at cut
  have one := part hp f unique p (fun _ h => of_decide_eq_true h)
  have two := part hq f unique (fun i => !p i) (fun i h =>
    (inside i).resolve_left (fun t => by simp [p,t] at h))
  rw [cut,Nat.add_mul,Nat.mul_add]
  exact Nat.add_le_add one two

theorem escape (h : Density P u a d) (space : Code X u) (pos : 0 < u) (small : a < d) :
    ∃ x, ¬ P x := by
  apply Classical.byContradiction
  intro no
  exact Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left small pos)
    (h space.read (fun i j eq => by simpa only [space.right] using congrArg space.rank eq)
      (fun i => Classical.byContradiction (fun n => no ⟨space.read i,n⟩)))

end Density
end Accelerando.Census
