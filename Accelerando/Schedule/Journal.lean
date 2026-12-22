import Accelerando.Schedule.Probe

namespace Accelerando.Joint.Station

variable {K : Type}

def journal (time : Nat → Nat) (row : Nat → Record K) (i : Nat) : Nat → Record K
  | 0 => []
  | m+1 => shift (time i) (row i) ++ journal time row (i+1) m

theorem event {time : Nat → Nat} {row : Nat → Record K} {v : Probe K × Nat} {i m : Nat} :
    v ∈ journal time row i m ↔
    ∃ j, i ≤ j ∧ j < i+m ∧ v ∈ shift (time j) (row j) := by
  induction m generalizing i with
  | zero => simp [journal]; intro j _ _; omega
  | succ m ih =>
    rw [journal,List.mem_append,ih]
    constructor
    · rintro (here|⟨j,lo,hi,mem⟩)
      · exact ⟨i,Nat.le_refl _,by omega,here⟩
      exact ⟨j,by omega,by omega,mem⟩
    rintro ⟨j,lo,hi,mem⟩
    by_cases eq : i = j
    · subst j; exact Or.inl mem
    exact Or.inr ⟨j,by omega,by omega,mem⟩

theorem invariant {time : Nat → Nat} {row : Nat → Record K} {i m : Nat}
    {f : Probe K → Probe K}
    (same : ∀ j, i ≤ j → j < i+m → (row j).map (Prod.map f id) = row j) :
    (journal time row i m).map (Prod.map f id) = journal time row i m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [journal,List.map_append,ih (fun j lo hi => same j (by omega) (by omega))]
    congr 1
    have eq := congrArg (shift (time i)) (same i (Nat.le_refl _) (by omega))
    unfold shift at eq ⊢
    rw [List.map_map] at eq ⊢
    exact eq

end Accelerando.Joint.Station
