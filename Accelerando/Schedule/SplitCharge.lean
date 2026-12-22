import Accelerando.Schedule.Cut

namespace Accelerando.Joint
variable {R A B : Type} [DecidableEq R] {cap : Supply R} {w : Workload}
    {jobs : List (Job R)} {plan : Plan R}

/-- A vector load does not buy a scalar result. It still consumes
    the same resource. Bill the two lists against one set of prices. -/
theorem Legal.split_le (h : Legal cap w jobs plan) (f : Nat → Slot R → List A)
    (g : Nat → Slot R → List B) (prices : List (Price R))
    (paid : ∀ i s, plan[i]? = some s → (f i s).length + (g i s).length ≤ bill w prices s) :
    (collect plan f).length + (collect plan g).length ≤ cost prices cap := by
  let both := fun i s => (f i s).map (Sum.inl (β := B)) ++ (g i s).map .inr
  have amount : ∀ xs : List (Slot R × Nat),
      (xs.flatMap fun (s,i) => both i s).length =
      (xs.flatMap fun (s,i) => f i s).length + (xs.flatMap fun (s,i) => g i s).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.flatMap_cons,List.length_append,ih]
      simp only [both,List.length_append,List.length_map]
      omega
  unfold collect
  rw [← amount]
  exact h.collect_le both prices fun i s hit => by simpa [both] using paid i s hit

end Accelerando.Joint
