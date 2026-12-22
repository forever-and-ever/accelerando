import Accelerando.Core.Contract

namespace Accelerando.Behavior
variable {S K T U V : Type}

/-- A deterministic partial dispatcher, followed by a possibly
    nondeterministic callee. Failure includes an absent landing. -/
def switch (enter : S → Option (K × S × T)) (arm : K → Behavior S U)
    (join : T → U → V) : Behavior S V where
  returns s t v := ∃ k m a b,
    enter s = some (k,m,a) ∧ (arm k).returns m t b ∧ v = join a b
  fails s := ¬∃ k m a, enter s = some (k,m,a) ∧ (arm k).Total m

theorem dispatch {enter : S → Option (K × S × T)} {arm : K → Behavior S U}
    {join : T → U → V} {goal : Contract S} (localGoal : K → Contract S)
    (safe : ∀ s, goal.pre s → ∃ k m a, enter s = some (k,m,a) ∧
      Implements (arm k) (localGoal k) ∧ (localGoal k).pre m ∧
      ∀ t, (localGoal k).post m t → goal.post s t) :
    Implements (switch enter arm join) goal := by
  constructor
  · intro s pre
    obtain ⟨k,m,a,hit,ok,valid,_⟩ := safe s pre
    have total := ok.total m valid
    obtain ⟨t,b,r⟩ := total.2
    exact ⟨fun bad => bad ⟨_,_,_,hit,total⟩,t,join a b,k,m,a,b,hit,r,rfl⟩
  rintro s t _ pre ⟨k,m,a,b,found,ret,_⟩
  obtain ⟨_,_,_,hit,ok,valid,last⟩ := safe s pre
  rw [hit] at found
  cases found
  exact last _ (ok.result valid ret)

end Accelerando.Behavior
