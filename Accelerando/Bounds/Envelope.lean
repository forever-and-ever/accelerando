import Std

namespace Accelerando

/-- Many operands can share a pool. Each of the others covers at
    most one item. Charge the pool only once and only if used. -/
theorem envelope {T : Type} {base : List T} {args : List (List T)}
    (shape : ∀ x ∈ args, x ⊆ base ∨ x.length ≤ 1) :
    ∃ cover, args.flatten ⊆ cover ∧
      (cover.length ≤ args.length ∨ (base ⊆ cover ∧ cover.length < base.length + args.length)) := by
  have put {a b c d : List T} (l : a ⊆ b) (r : c ⊆ d) : a ++ c ⊆ b ++ d :=
    List.append_subset.mpr ⟨List.Subset.trans l (List.subset_append_left _ _),
      List.Subset.trans r (List.subset_append_right _ _)⟩
  induction args with
  | nil => exact ⟨[],List.Subset.refl _,.inl (Nat.le_refl _)⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at shape
    obtain ⟨ys,sub,cheap⟩ := ih shape.2
    rw [List.flatten_cons,List.length_cons]
    have append : x ++ xs.flatten ⊆ x ++ ys := put (List.Subset.refl _) sub
    rcases shape.1 with inside|one
    · rcases cheap with small|⟨all,cost⟩
      · exact ⟨base ++ ys,put inside sub,
          .inr ⟨List.subset_append_left _ _,by rw [List.length_append]; omega⟩⟩
      exact ⟨ys,List.append_subset.mpr ⟨List.Subset.trans inside all,sub⟩,
        .inr ⟨all,by omega⟩⟩
    refine ⟨x ++ ys,append,?_⟩
    rw [List.length_append]
    rcases cheap with small|⟨all,cost⟩
    · exact .inl (by omega)
    exact .inr ⟨List.Subset.trans all (List.subset_append_right _ _),by omega⟩

end Accelerando
