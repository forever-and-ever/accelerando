import Accelerando.Bounds.Fallback

namespace Accelerando.Palette

variable {C V B J : Type} {a : Alphabet C V}
    {answer : (B × J → V) → J → V} {x : B × J → V}

/-- Simultaneous sensitivity: with one operand varied, every answer
    missing that operand can escape its own palette, all at once. -/
def Volley (a : Alphabet C V) (answer : (B × J → V) → J → V) (x : B × J → V)
    (colors : Nat) :=
  ∀ (seen : List (B × J)) (stock : J → List V), (∀ j, (stock j).length ≤ colors) →
    ∀ b, ∃ y, (∀ k ∈ seen, x k = y k) ∧ ∀ j, (b,j) ∉ seen →
      answer y j ∉ stock j ∧ ¬Literal a y (answer y j)

theorem Residue.force {seen : List (B × J)} {colors exceptions : Nat}
    (r : Residue a answer x seen colors exceptions) (attack : Volley a answer x colors)
    (operands : List B) (distinct : operands.Nodup) (cells : List J) (unique : cells.Nodup) :
    operands.length * cells.length ≤ seen.length + operands.length * exceptions := by
  obtain ⟨stock,bounded,cover⟩ := r
  have one (b : B) : ∃ late : List J, late.length ≤ exceptions ∧
      ∀ j, (b,j) ∉ seen → j ∈ late := by
    obtain ⟨y,agree,escape⟩ := attack seen stock bounded b
    obtain ⟨late,small,h⟩ := cover y agree
    refine ⟨late,small,fun j miss => ?_⟩
    exact (h j).resolve_right fun z => z.elim (escape j miss).1 (escape j miss).2
  let due := fun b => Classical.choose (one b)
  have pay (b : B) : (due b).length ≤ exceptions ∧ ∀ j, (b,j) ∉ seen → j ∈ due b :=
    Classical.choose_spec (one b)
  let all := operands.flatMap fun b => cells.map (b,·)
  let rare := operands.flatMap fun b => (due b).map (b,·)
  have separated : all.Nodup := by
    rw [List.Nodup,List.pairwise_flatMap]
    refine ⟨fun _ _ => List.pairwise_map.mpr (unique.imp ?_),distinct.imp ?_⟩
    · intro i j ne eq
      exact ne (congrArg Prod.snd eq)
    intro b c ne i hi j hj eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hj
    exact ne (congrArg Prod.fst eq)
  have count : all.length ≤ (seen ++ rare).length := by
    apply separated.length_le_of_subset
    intro k hk
    obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    by_cases yes : (b,j) ∈ seen
    · exact List.mem_append_left _ yes
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨b,hb,List.mem_map.mpr ⟨j,(pay b).2 _ yes,rfl⟩⟩)
  rw [List.length_append] at count
  have size : ∀ bs : List B, (bs.flatMap fun b => cells.map (b,·)).length =
      bs.length * cells.length ∧ (bs.flatMap fun b => (due b).map (b,·)).length ≤
        bs.length * exceptions := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have := (pay b).1
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
      omega
  exact (size operands).1 ▸ (Nat.le_trans count (Nat.add_le_add_left (size operands).2 _))

end Accelerando.Palette
