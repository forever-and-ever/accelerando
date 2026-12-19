import Accelerando.Core.Contract
import Accelerando.Core.LexCost

namespace Accelerando

variable {S T C : Type} {c : Contract S} {p : Behavior S T}
    {admit : Behavior S T → Prop}

def Behavior.Run (p : Behavior S T) (c : Contract S) (tr : T) :=
  ∃ s t, c.pre s ∧ p.returns s t tr

def Ceiling [LE C] (c : Contract S) (p : Behavior S T) (price : T → C) (hi : C) :=
  ∀ tr, p.Run c tr → price tr ≤ hi

/-- One expensive run per rival. No maximum, determinism or uniform
    trace is required. The implementation is itself a competitor. -/
structure WorstCertified [LE C] (c : Contract S) (admit : Behavior S T → Prop)
    (price : T → C) (p : Behavior S T) (lo hi : C) : Prop where
  correct : Implements p c
  admitted : admit p
  ceiling : Ceiling c p price hi
  floor : ∀ q, admit q → Implements q c → ∃ tr, q.Run c tr ∧ lo ≤ price tr

abbrev WorstOptimal [LE C] (c : Contract S) (admit : Behavior S T → Prop)
    (price : T → C) (p : Behavior S T) (cost : C) :=
  WorstCertified c admit price p cost cost

theorem WorstCertified.excludes [LE C] [Std.IsPreorder C] {price : T → C}
    {lo hi rival : C} (claim : WorstCertified c admit price p lo hi)
    {q : Behavior S T} (allowed : admit q) (ok : Implements q c)
    (upper : Ceiling c q price rival) : lo ≤ rival := by
  obtain ⟨tr,ran,hit⟩ := claim.floor q allowed ok
  exact Std.le_trans hit (upper tr ran)

theorem WorstCertified.strengthen [LE C] [Std.IsPreorder C] {price next : T → C}
    {lo hi : C} (claim : WorstCertified c admit price p lo hi)
    (dominates : ∀ q, admit q → Implements q c → ∀ t, q.Run c t → price t ≤ next t)
    (preserves : Ceiling c p next hi) : WorstCertified c admit next p lo hi := by
  refine ⟨claim.correct, claim.admitted, preserves, ?_⟩
  intro q allowed ok
  obtain ⟨tr,ran,hit⟩ := claim.floor q allowed ok
  exact ⟨tr,ran,Std.le_trans hit (dominates q allowed ok tr ran)⟩

/-- The secondary maximum ranges only over paths at the primary optimum,
    not over a rival's cheapest path or a separately maximized count. -/
theorem WorstCertified.lex_iff [LE C] {price : T → Nat} {cost : T → C}
    {bound : Nat} {lo hi : C} :
    WorstCertified c admit (prioritize price cost) p ⟨bound,lo⟩ ⟨bound,hi⟩ ↔
      WorstOptimal c admit price p bound ∧
      (∀ t, p.Run c t → price t = bound → cost t ≤ hi) ∧
      ∀ q, admit q → Implements q c → Ceiling c q price bound →
        ∃ t, q.Run c t ∧ price t = bound ∧ lo ≤ cost t := by
  constructor
  · intro h
    refine ⟨⟨h.correct,h.admitted,fun t ran => (h.ceiling t ran).1,?_⟩,
      fun t ran eq => (h.ceiling t ran).2 eq, ?_⟩
    · intro q a ok
      obtain ⟨t,r,b⟩ := h.floor q a ok
      exact ⟨t,r,b.1⟩
    intro q a ok cap
    obtain ⟨t,r,b⟩ := h.floor q a ok
    have eq := Nat.le_antisymm (cap t r) b.1
    exact ⟨t,r,eq,b.2 eq.symm⟩
  rintro ⟨h,upper,lower⟩
  refine ⟨h.correct,h.admitted,fun t r => ⟨h.ceiling t r,upper t r⟩,?_⟩
  intro q a ok
  by_cases cap : Ceiling c q price bound
  · obtain ⟨t,r,eq,hit⟩ := lower q a ok cap
    exact ⟨t,r,Nat.le_of_eq eq.symm,fun _ => hit⟩
  apply Classical.byContradiction
  intro lost
  apply cap
  intro t r
  exact Nat.le_of_not_lt fun gt => lost ⟨t,r,Nat.le_of_lt gt,fun eq => absurd eq (Nat.ne_of_lt gt)⟩

/-- Condition the cost, never correctness. Each feasible class has its
    own worst case. Rivals must still implement the entire contract. -/
structure ProfileOptimal {I : Type} [LE C] (c : Contract S)
    (admit : Behavior S T → Prop) (price : T → C) (p : Behavior S T)
    (index : S → I) (cost : I → C) : Prop where
  correct : Implements p c
  admitted : admit p
  ceiling : ∀ {s t tr}, c.pre s → p.returns s t tr → price tr ≤ cost (index s)
  floor : ∀ q, admit q → Implements q c → ∀ s, c.pre s →
    ∃ u t tr, c.pre u ∧ index u = index s ∧ q.returns u t tr ∧ cost (index s) ≤ price tr

theorem ProfileOptimal.excludes {I : Type} [LE C] [Std.IsPreorder C]
    {price : T → C} {index : S → I} {cost : I → C}
    (claim : ProfileOptimal c admit price p index cost)
    {q : Behavior S T} (allowed : admit q) (ok : Implements q c)
    {s : S} (h : c.pre s) {rival : C}
    (cap : ∀ u t tr, c.pre u → index u = index s → q.returns u t tr → price tr ≤ rival) :
    cost (index s) ≤ rival := by
  obtain ⟨u,t,tr,pre,eq,ran,bound⟩ := claim.floor q allowed ok s h
  exact Std.le_trans bound (cap u t tr pre eq ran)

end Accelerando
