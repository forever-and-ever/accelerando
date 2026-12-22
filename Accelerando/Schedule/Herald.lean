import Accelerando.Bounds.Census

namespace Accelerando.Joint

/-- An unrestricted adviser and a causal listener. There is no
    restriction on what a signal encodes, only when it arrives. -/
structure Herald (X E : Type) (advice rate : Nat) where
  guess : X → Fin (2^advice)
  signal : X → Nat → Fin (2^rate)
  predict : Fin (2^advice) → List (Fin (2^rate)) → E

namespace Herald
variable {X E : Type} {a r : Nat}

def fixed (a r : Nat) (e : E) : Herald X E a r :=
  ⟨fun _ => ⟨0,Nat.pow_pos (by decide)⟩,fun _ _ => ⟨0,Nat.pow_pos (by decide)⟩,fun _ _ => e⟩

def hear (p : Herald X E a r) (x : X) (ticks : Nat) :=
  p.predict (p.guess x) (List.ofFn fun i : Fin ticks => p.signal x i.val)

theorem causal {p : Herald X E a r} {x y : X} {ticks : Nat} (entry : p.guess x = p.guess y)
    (past : ∀ t < ticks, p.signal x t = p.signal y t) :
    p.hear x ticks = p.hear y ticks := by
  have same : (fun i : Fin ticks => p.signal x i.val) = fun i => p.signal y i.val :=
    funext fun i => past i.val i.isLt
  unfold hear
  rw [entry,same]

theorem capacity (p : Herald X E a r) (ticks : Nat) :
    ∃ label : X → Fin (2^(a+r*ticks)), ∀ x y, label x = label y →
      p.hear x ticks = p.hear y ticks := by
  rw [Nat.pow_add,Nat.pow_mul]
  let key := (Census.Code.index (2^a)).pair ((Census.Code.index (2^r)).array ticks)
  refine ⟨fun x => key.rank (p.guess x,fun i => p.signal x i.val),?_⟩
  intro x y eq
  have same := congrArg key.read eq
  simp only [key.left] at same
  obtain ⟨initial,all⟩ := Prod.mk.inj same
  exact causal initial fun t ht => congrFun all ⟨t,ht⟩

end Herald
end Accelerando.Joint
