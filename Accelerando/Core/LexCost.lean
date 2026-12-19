import Accelerando.Core.Certificate

namespace Accelerando

/-- Minimize the primary price without trading any of it for a better
    secondary cost. The latter can itself have a secondary objective. -/
structure LexCost (Cost : Type) where
  primary : Nat
  secondary : Cost

variable {Code Trace Cost : Type} [LE Cost]

instance : LE (LexCost Cost) :=
  ⟨fun a b => a.primary ≤ b.primary ∧
    (a.primary = b.primary → a.secondary ≤ b.secondary)⟩

instance [DecidableLE Cost] : DecidableLE (LexCost Cost) :=
  fun a b => inferInstanceAs (Decidable (a.primary ≤ b.primary ∧
    (a.primary = b.primary → a.secondary ≤ b.secondary)))

instance [Std.IsLinearPreorder Cost] : Std.IsLinearPreorder (LexCost Cost) where
  le_refl _ := ⟨Nat.le_refl _, fun _ => Std.le_refl _⟩
  le_trans _ _ _ ab bc := by
    obtain ⟨h, f⟩ := ab
    obtain ⟨k, g⟩ := bc
    exact ⟨Nat.le_trans h k, fun eq => Std.le_trans (f (by omega)) (g (by omega))⟩
  le_total a b := by
    rcases Nat.lt_trichotomy a.primary b.primary with h | h | h
    · exact .inl ⟨Nat.le_of_lt h, fun eq => absurd eq (Nat.ne_of_lt h)⟩
    · rcases Std.le_total (a := a.secondary) (b := b.secondary) with le | le
      · exact .inl ⟨Nat.le_of_eq h, fun _ => le⟩
      · exact .inr ⟨Nat.le_of_eq h.symm, fun _ => le⟩
    · exact .inr ⟨Nat.le_of_lt h, fun eq => absurd eq (Nat.ne_of_lt h)⟩

def prioritize (price : Trace → Nat) (cost : Trace → Cost) (t : Trace) :=
  LexCost.mk (price t) (cost t)

/-- Only the primary ties need the secondary lower bound. Its upper
    bound must be realized by a primary-optimal trace of the same code. -/
theorem Certified.lex_iff {realizes : Code → Trace → Prop}
    {eligible : Trace → Prop} {price : Trace → Nat} {cost : Trace → Cost}
    {code : Code} {c : Nat} {lo hi : Cost} :
    Certified realizes eligible (prioritize price cost) code ⟨c, lo⟩ ⟨c, hi⟩ ↔
      Optimal realizes eligible price code c ∧
      Certified realizes (fun t => eligible t ∧ price t = c) cost code lo hi := by
  constructor
  · intro proof
    obtain ⟨t, run, ok, paid⟩ := proof.witness
    have hit : price t = c := congrArg LexCost.primary paid
    exact ⟨⟨⟨t, run, ok, hit⟩, fun u h => (proof.bound u h).1⟩,
      ⟨⟨t, run, ⟨ok, hit⟩, congrArg LexCost.secondary paid⟩,
        fun u h => (proof.bound u h.1).2 h.2.symm⟩⟩
  · rintro ⟨first, second⟩
    obtain ⟨t, run, ⟨ok, hit⟩, paid⟩ := second.witness
    exact ⟨⟨t, run, ok, by rw [prioritize, hit, paid]⟩,
      fun u h => ⟨first.bound u h, fun eq => second.bound u ⟨h, eq.symm⟩⟩⟩

variable [DecidableLE Cost] [Std.IsLinearPreorder Cost]

/-- Keep every tied minimum, in input order. -/
def minima (price : Trace → Cost) (xs : List Trace) : List Trace :=
  match xs.minOn? price with
  | none => []
  | some best => xs.filter fun x => decide (price x ≤ price best)

theorem mem_minima {x : Trace} {xs : List Trace} {price : Trace → Cost} :
    x ∈ minima price xs ↔ x ∈ xs ∧ ∀ y ∈ xs, price x ≤ price y := by
  by_cases h : xs = []
  · subst xs; simp [minima, List.minOn?]
  · unfold minima
    rw [List.minOn?_eq_some_minOn h]
    simp only [List.mem_filter, decide_eq_true_eq, List.le_apply_minOn_iff]

/-- Filtering by the primary objective and then the secondary one
    retains exactly the minimizers of the joint price. -/
theorem mem_prioritize {x : Trace} {xs : List Trace} {price : Trace → Nat}
    {cost : Trace → Cost} :
    x ∈ minima (prioritize price cost) xs ↔ x ∈ minima cost (minima price xs) := by
  simp only [mem_minima]
  constructor
  · rintro ⟨mem, least⟩
    have primary : ∀ y ∈ xs, price x ≤ price y := fun y hy => (least y hy).1
    refine ⟨⟨mem, primary⟩, ?_⟩
    rintro y ⟨hy, best⟩
    exact (least y hy).2 (Nat.le_antisymm (primary y hy) (best x mem))
  · rintro ⟨⟨mem, primary⟩, tied⟩
    refine ⟨mem, fun y hy => ⟨primary y hy, ?_⟩⟩
    intro eq
    have same : price x = price y := eq
    exact tied y ⟨hy, fun z hz => same ▸ primary z hz⟩

end Accelerando
