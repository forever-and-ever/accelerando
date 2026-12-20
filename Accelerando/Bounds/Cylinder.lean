import Accelerando.Bounds.Spare

namespace Accelerando.Puncture
open Census

variable {n c b a : Nat} {V A Y : Type} {x y : Board n c V}

def Overlap (u v : Fence n c) (x y : Board n c V) :=
  ∀ j i, u j i → v j i → x j i = y j i

def stuff (h : Holes n c) (x : Board n c V) (z : Fin c → V) : Board n c V :=
  fun j i => if i = h j then z j else x j i

/-- The injection need only work on the subset being counted.
    Its images may occupy the full board space. -/
theorem volume {X : Type} {u : Nat} (source : Code X u) (digits : Code V b) (channel : Code A a)
    {answer : Board n c V → Y} (useful : Recovers answer)
    (read : X → Board n c V) (unique : ∀ x y, read x = read y → x = y)
    (note : X → A) (held : X → Fence n c)
    (vacant : ∀ z, Free (held z))
    (lock : ∀ x y, note x = note y → Overlap (held x) (held y) (read x) (read y) →
      held x = held y ∧ answer (read x) = answer (read y)) :
    u*b^c ≤ (b^n)^c*a := by
  let hole := fun x => pivot (vacant x)
  let cells := (digits.array n).array c
  let send := fun z : X × (Fin c → V) => (stuff (hole z.1) (read z.1) z.2,note z.1)
  refine Code.count (source.pair (digits.array c)) (cells.pair channel) send ?_
  rintro ⟨x,z⟩ ⟨y,w⟩ eq
  obtain ⟨body,key⟩ := Prod.mk.inj eq
  change stuff (hole x) (read x) z = stuff (hole y) (read y) w at body
  obtain ⟨fixed,same⟩ := lock x y key (by
    intro j i h k
    have ne (v) (hit : held v j i) : i ≠ hole v j :=
      fun e => outside (vacant v) j ((congrArg (held v j) e).mp hit)
    simpa only [stuff,if_neg (ne x h),if_neg (ne y k)] using congrFun (congrFun body j) i)
  have positions : hole x = hole y := pivot_eq (vacant x) (vacant y) fixed
  rw [← positions] at body
  have clear : Outside (hole x) (read x) (read y) := by
    intro j i away
    simpa only [stuff,if_neg away] using congrFun (congrFun body j) i
  apply Prod.ext (unique _ _ (useful _ _ _ clear same))
  exact funext fun j => by simpa only [stuff,if_true] using congrFun (congrFun body j) (hole x j)

/-- The free positions may depend on the input. Charge nothing for
    their locations when compatible cylinders fix the same fence. -/
theorem cylinder (digits : Code V b) (channel : Code A a)
    {answer : Board n c V → Y} (useful : Recovers answer) (base : 0 < b)
    (note : Board n c V → A) (held : Board n c V → Fence n c)
    (vacant : ∀ z, Free (held z))
    (lock : ∀ x y, note x = note y → Overlap (held x) (held y) x y →
      held x = held y ∧ answer x = answer y) :
    b^c ≤ a := by
  exact Nat.le_of_mul_le_mul_left
    (volume ((digits.array n).array c) digits channel useful id
      (fun _ _ h => h) note held vacant lock)
    (Nat.pow_pos (Nat.pow_pos base))

end Accelerando.Puncture
