import Accelerando.Bounds.Mute

namespace Accelerando.Cone.Tree
open Mass

variable {n d k : Nat} {P A : Type} {x : Tree P A}

/-- The largest depth whose joins fit the notice. -/
def radius (x : Tree P A) (n : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => if x.joins (d+1) ≤ n-2 then d+1 else x.radius n d

theorem radius_spec (x : Tree P A) (n d : Nat) :
    x.radius n d ≤ d ∧ x.joins (x.radius n d) ≤ n-2 ∧
    (x.radius n d < d → n ≤ x.joins (x.radius n d+1)+1) := by
  induction d with
  | zero => cases x <;> simp [radius,joins]
  | succ d ih =>
    rw [radius]
    split
    · exact ⟨Nat.le_refl _,by assumption,fun h => by omega⟩
    refine ⟨by omega,ih.2.1,fun _ => ?_⟩
    by_cases lt : x.radius n d < d
    · exact ih.2.2 lt
    rw [show x.radius n d = d by omega]
    omega

theorem positions (x : Tree P A) (k : Nat) : x.joins k + 1 ≤ 2^k := by
  induction k generalizing x with
  | zero => cases x <;> exact Nat.le_refl _
  | succ k ih =>
    cases x with
    | join l r a g =>
      have := Nat.add_le_add (ih l) (ih r)
      rw [joins,Nat.pow_succ]
      omega
    | _ => exact Nat.pow_pos (by decide)

theorem radius_low (x : Tree P A) (height : k ≤ d) (room : 2^k < n) :
    k ≤ x.radius n d := by
  apply Nat.le_of_not_gt
  intro short
  have := (x.radius_spec n d).2.2 (Nat.lt_of_lt_of_le short height)
  have cap := Nat.le_trans (x.positions _) (Nat.pow_le_pow_right (by decide) short)
  exact Nat.not_le_of_gt room (Nat.le_trans this cap)

theorem frame_radius (x : Tree P A) (n d : Nat) :
    x.frame.radius n d = x.radius n d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [radius,frame_joins,ih]

def held (x : Tree P A) (n d : Nat) := x.taps ++ x.mute (x.radius n d)

theorem silent {seen : P → List (Fin n)} {w : Weight n}
    {p : P} {i : Fin n} (h : x.Paid seen w d) (mem : p ∈ x.mute k) (hit : i ∈ seen p) :
    k < d ∧ w i ≤ 2^(d-(k+1)) := by
  induction x generalizing d k with
  | fixed | tap => cases k <;> contradiction
  | join l r _ ps left right =>
    obtain ⟨t,lt,a,b,aux⟩ := h
    cases k with
    | zero =>
      rcases List.mem_append.mp mem with now|other
      · exact ⟨by omega,Nat.le_trans (aux _ now _ hit)
          (Nat.pow_le_pow_right (by decide) (by omega))⟩
      have rest : p ∈ l.mute 0 ++ r.mute 0 := other
      rcases List.mem_append.mp rest with here|there
      · exact ⟨by omega,Nat.le_trans (left a here).2 (Nat.pow_le_pow_right (by decide) (by omega))⟩
      exact ⟨by omega,Nat.le_trans (right b there).2 (Nat.pow_le_pow_right (by decide) (by omega))⟩
    | succ k =>
      rcases List.mem_append.mp mem with here|there
      · obtain ⟨e,le⟩ := left a here
        exact ⟨by omega,Nat.le_trans le (Nat.pow_le_pow_right (by decide) (by omega))⟩
      obtain ⟨e,le⟩ := right b there
      exact ⟨by omega,Nat.le_trans le (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem hidden {seen : P → List (Fin n)} {w : Weight n}
    (h : x.Paid seen w d) (short : 2^d < total w) :
    ∃ i, ¬view seen (x.held n d) i := by
  apply Classical.byContradiction
  intro no
  have covered : ∀ i, view seen (x.held n d) i := fun i =>
    Classical.byContradiction (fun ne => no ⟨i,ne⟩)
  simp only [held,view_append] at covered
  obtain ⟨le,_,saturated⟩ := radius_spec x n d
  by_cases full : x.radius n d = d
  · have range : ∀ i, view seen x.taps i ∨ w i ≤ 0 := by
      intro i
      rcases covered i with tap|⟨port,mem,hit⟩
      · exact .inl tap
      have := (silent h mem hit).1; omega
    have paid := covers range
    have b := taps_bound h
    rw [show excess w 0 = w by funext i; exact Nat.sub_zero _,Nat.mul_zero,Nat.zero_add] at paid
    omega
  let b := x.radius n d+1
  let start := d-b
  have span : start+b = d := by unfold start b; omega
  have range : ∀ i, view seen x.taps i ∨ w i ≤ 2^start := by
    intro i
    rcases covered i with tap|⟨port,mem,on⟩
    · exact .inl tap
    exact .inr (silent h mem on).2
  have cap := kraft (b := b) (d := start) (show x.Paid seen w (start+b) from span.symm ▸ h)
  rw [span] at cap
  have each : n ≤ x.joins b+1 := saturated (by omega)
  have count := Nat.mul_le_mul_left (2^start) each
  rw [Nat.mul_comm _ n] at count
  have paid := covers range
  omega

variable [Inhabited A]

def broadcast (x : Tree P A) (n d : Nat) : Fin (n-2) → A :=
  fun i => (x.tape (x.radius n d))[i.val]?.getD default

theorem received {y : Tree P A} (same : x.frame = y.frame)
    (msg : x.broadcast n d = y.broadcast n d) :
    x.tape (x.radius n d) = y.tape (x.radius n d) := by
  have width : x.radius n d = y.radius n d := by rw [← frame_radius,same,frame_radius]
  have equal : x.joins (x.radius n d) = y.joins (x.radius n d) := by
    rw [← frame_joins,same,frame_joins]
  apply List.ext_getElem
  · rw [tape_length,tape_length,equal]
  intro i hi hj
  have ok : i < n-2 := Nat.lt_of_lt_of_le (by rwa [← tape_length]) (radius_spec x n d).2.1
  have m := congrFun msg ⟨i,ok⟩
  simpa only [broadcast,← width,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] using m

end Accelerando.Cone.Tree
