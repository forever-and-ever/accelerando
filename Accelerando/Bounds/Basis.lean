import Accelerando.Bounds.Observation

namespace Accelerando

/-- A least determining set at one input, not merely a minimal one. -/
structure Basis {X K V A : Type} (observe : X → K → V) (answer : X → A) (x : X) where
  keys : List K
  distinct : keys.Nodup
  essential : ∀ k ∈ keys, EssentialAt observe answer x k
  sufficient : DeterminesAt observe answer x keys

namespace Basis

variable {X K V A Y J W B : Type} {o : X → K → V} {a : X → A} {x : X}
    {p : Y → J → W} {b : Y → B} {y : Y}

theorem budget (d : Basis o a x) (n : Nat) :
    (∃ seen, DeterminesAt o a x seen ∧ seen.length ≤ n) ↔ d.keys.length ≤ n := by
  constructor
  · rintro ⟨_, det, le⟩
    exact Nat.le_trans (det.count d.distinct d.essential) le
  · exact fun le => ⟨d.keys, d.sufficient, le⟩

def joint (o : X → K → V) (p : Y → J → W) (z : X × Y) : K ⊕ J → V ⊕ W
  | .inl k => .inl (o z.1 k)
  | .inr j => .inr (p z.2 j)

/-- Combine independent demands only when both results are observable
    on the same call and the observation alphabets are disjoint. -/
def pair (l : Basis o a x) (r : Basis p b y) :
    Basis (joint o p) (Prod.map a b) (x, y) where
  keys := l.keys.map Sum.inl ++ r.keys.map Sum.inr
  distinct := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (l.distinct.imp ?_),
      List.pairwise_map.mpr (r.distinct.imp ?_), ?_⟩
    · exact fun ne eq => ne (Sum.inl.inj eq)
    · exact fun ne eq => ne (Sum.inr.inj eq)
    · simp
  essential := by
    intro k hk
    rcases List.mem_append.mp hk with left | right
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp left
      obtain ⟨u, same, diff⟩ := l.essential i hi
      refine ⟨(u,y), ?_, fun eq => diff (congrArg Prod.fst eq)⟩
      rintro (k|k) h
      · exact congrArg Sum.inl (same k (fun e => h (congrArg Sum.inl e)))
      · rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp right
      obtain ⟨v, same, diff⟩ := r.essential i hi
      refine ⟨(x,v), ?_, fun eq => diff (congrArg Prod.snd eq)⟩
      rintro (k|k) h
      · rfl
      · exact congrArg Sum.inr (same k (fun e => h (congrArg Sum.inr e)))
  sufficient := by
    rintro ⟨u,v⟩ eq
    apply Prod.ext
    · exact l.sufficient u fun k h => Sum.inl.inj
        (eq (.inl k) (List.mem_append_left _ (List.mem_map.mpr ⟨k,h,rfl⟩)))
    · exact r.sufficient v fun k h => Sum.inr.inj
        (eq (.inr k) (List.mem_append_right _ (List.mem_map.mpr ⟨k,h,rfl⟩)))

theorem pair_length (l : Basis o a x) (r : Basis p b y) :
    (l.pair r).keys.length = l.keys.length + r.keys.length := by simp [pair]

end Basis
end Accelerando
