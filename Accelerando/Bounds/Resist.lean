import Accelerando.Bounds.Spur

namespace Accelerando
open Mass

theorem Mass.stretch {n : Nat} (w : Weight n) (u : Area n) (k : Nat) :
    bill (fun i => k*w i) u = k*bill w u := by
  unfold bill
  rw [← scale]
  apply congrArg total
  funext i
  split <;> simp

theorem Cone.Tree.Paid.shift {P A : Type} {n d : Nat} {e : Cone.Tree P A}
    {seen : P → List (Fin n)} {w : Weight n} (ok : e.Paid seen w d) (r : Nat) :
    e.Paid seen (fun i => 2^r*w i) (r+d) := by
  induction e generalizing d with
  | fixed => trivial
  | tap p ps =>
    rw [Paid,stretch,Nat.pow_add]
    exact Nat.mul_le_mul_left _ ok
  | join _ _ _ _ left right =>
    obtain ⟨t,lt,l,h,extra⟩ := ok
    refine ⟨r+t,by omega,left l,right h,fun p mem i hit => ?_⟩
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_left _ (extra p mem i hit)

namespace Census.Code
variable {X : Type} {n : Nat}

theorem dominates (code : Code X n) (f : X → Nat) :
    ∃ bound, ∀ x, f x ≤ bound := by
  refine ⟨((List.finRange n).map (f ∘ code.read)).sum,fun x => ?_⟩
  have hit : f x ∈ (List.finRange n).map (f ∘ code.read) :=
    List.mem_map.mpr ⟨code.rank x,List.mem_finRange _,by simp [code.left]⟩
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp hit
  rw [eq,List.sum_append,List.sum_cons]
  omega

end Census.Code

namespace Spur.Program
open Census
variable {n c d k b f a : Nat} {P V S A B Y : Type} {q : Program n c V S P A B}
    {x : Input n c V} {u : Replies n c P}

theorem Deficit.pad {t m : Nat} (h : q.Deficit x d k u) (delay : d ≤ t) (len : k ≤ m) :
    q.Deficit x t m u := by
  refine ⟨h.1,Nat.le_trans h.2.1 len,fun j => ?_⟩
  obtain ⟨w,paid,short⟩ := h.2.2 j
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le delay
  rw [e,Nat.add_comm]
  refine ⟨_,paid.shift r,?_⟩
  rw [scale,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left short (Nat.pow_pos (by decide))

/-- One challenge for every schedule and every horizon. Do not
    transmit the clock, the weights or which argument found them. -/
theorem resist [Inhabited A] [Inhabited B]
    (data : Code V b) (hint : Code A a) (branch : Code B f)
    (pos : 0 < b) (answer : S → Y)
    (useful : Puncture.Recovers (fun x => answer (q.run x)))
    (gap : f^k*a^(n-2) < b^c) :
    ∃ x, ∀ d u, ¬ q.Deficit x d k u := by
  apply Classical.byContradiction
  intro no
  have cheap (x) : ∃ d, ∃ u, q.Deficit x d k u := by
    apply Classical.byContradiction
    exact fun h => no ⟨x,fun d u yes => h ⟨d,u,yes⟩⟩
  obtain ⟨deadline,cap⟩ := ((data.array n).array c).dominates (fun x => Classical.choose (cheap x))
  refine Nat.not_le_of_gt gap (converse (d := deadline) data hint branch pos answer useful ?_)
  intro x
  obtain ⟨rows,fits⟩ := Classical.choose_spec (cheap x)
  exact ⟨rows,fits.pad (cap x) (Nat.le_refl _)⟩

end Spur.Program
end Accelerando
