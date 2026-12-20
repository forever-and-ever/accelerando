import Accelerando.Bounds.Spare

namespace Accelerando.Puncture
open Census

variable {n c b a : Nat} {V A Y : Type} {x y : Board n c V}

def Overlap (u v : Fence n c) (x y : Board n c V) :=
  ∀ j i, u j i → v j i → x j i = y j i

def stuff (h : Holes n c) (x : Board n c V) (z : Fin c → V) : Board n c V :=
  fun j i => if i = h j then z j else x j i

/-- The free positions may depend on the input. Charge nothing for
    their locations when compatible cylinders fix the same fence. -/
theorem cylinder (digits : Code V b) (channel : Code A a)
    {answer : Board n c V → Y} (useful : Recovers answer) (base : 0 < b)
    (note : Board n c V → A) (held : Board n c V → Fence n c)
    (vacant : ∀ z, Free (held z))
    (lock : ∀ x y, note x = note y → Overlap (held x) (held y) x y →
      held x = held y ∧ answer x = answer y) :
    b^c ≤ a := by
  let hole := fun x => pivot (vacant x)
  let cells := (digits.array n).array c
  let send := fun z : Board n c V × (Fin c → V) => (stuff (hole z.1) z.1 z.2,note z.1)
  refine Nat.le_of_mul_le_mul_left
    (Code.count (cells.pair (digits.array c)) (cells.pair channel) send ?_)
    (Nat.pow_pos (Nat.pow_pos base))
  rintro ⟨x,z⟩ ⟨y,w⟩ eq
  obtain ⟨body,key⟩ := Prod.mk.inj eq
  change stuff (hole x) x z = stuff (hole y) y w at body
  obtain ⟨fixed,same⟩ := lock x y key (by
    intro j i h k
    have ne (v) (hit : held v j i) : i ≠ hole v j :=
      fun e => outside (vacant v) j ((congrArg (held v j) e).mp hit)
    simpa only [stuff,if_neg (ne x h),if_neg (ne y k)] using congrFun (congrFun body j) i)
  have positions : hole x = hole y := pivot_eq (vacant x) (vacant y) fixed
  rw [← positions] at body
  have clear : Outside (hole x) x y := by
    intro j i away
    simpa only [stuff,if_neg away] using congrFun (congrFun body j) i
  apply Prod.ext (useful _ _ _ clear same)
  exact funext fun j => by simpa only [stuff,if_true] using congrFun (congrFun body j) (hole x j)

end Accelerando.Puncture
