import Accelerando.Bounds.Cylinder
import Accelerando.Bounds.Unfold

namespace Accelerando.Spur
open Cone Census

variable {n c a b f d k : Nat} {P V S A B Y : Type} {q : Program n c V S P A B}
    {x y : Input n c V} {u v : Replies n c P}

namespace Expr

def fence (e : Expr n c V S P A) (x : Input n c V) (u : Replies n c P) (d : Nat) :
    Puncture.Fence n c :=
  fun j => view (fun p => u p j) ((e.wire x).held n d)

private theorem reach (e : Expr n c V S P A) (x : Input n c V) (u : Replies n c P) (d j i) :
    e.fence x u d j i ↔ ∃ p ∈ e.exposed ((e.wire x).radius n d), i ∈ u p j := by
  simp only [fence,view,Tree.held,List.mem_append,scope _ x]

theorem identify [Inhabited A] {e : Expr n c V S P A}
    (one : e.served x u) (two : e.served y v)
    (agree : Puncture.Overlap (e.fence x u d) (e.fence y v d) x y)
    (hints : (e.wire x).broadcast n d = (e.wire y).broadcast n d) :
    e.fence x u d = e.fence y v d ∧ e.eval x = e.eval y := by
  have same := skeleton e x y
  have len : (e.wire y).radius n d = (e.wire x).radius n d := by
    rw [← Tree.frame_radius,← same,Tree.frame_radius]
  have key := Tree.received same hints
  unfold Puncture.Overlap at agree
  simp only [reach,len] at agree
  obtain ⟨hits,value⟩ := lock one two (by
    intro p mem j i l r
    exact agree j i ⟨p,mem,l⟩ ⟨p,mem,r⟩) key
  refine ⟨?_,value⟩
  funext j i
  apply propext
  simp only [reach,len]
  exact exists_congr fun p => and_congr_right fun mem => by rw [hits _ mem]

end Expr

namespace Program

/-- What remains of a back end after elimination of all resources
    except the tariff on the actual replies. -/
def Deficit (q : Program n c V S P A B) (x : Input n c V) (d k : Nat)
    (u : Replies n c P) :=
  q.served x u ∧ (q.path x).length ≤ k ∧
    ∃ due, (q.output x).ready due ≤ d ∧ ∀ j,
    ∃ w, Tariff due (fun p => u p j) w ∧ 2^d < Mass.total w

theorem converse [Inhabited A] [Inhabited B]
    (data : Code V b) (hint : Code A a) (branch : Code B f)
    (pos : 0 < b) (answer : S → Y)
    (useful : Puncture.Recovers (fun x => answer (q.run x)))
    (early : ∀ x, ∃ rows, q.Deficit x d k rows) :
    b^c ≤ f^k * a^(n-2) := by
  let rows x := Classical.choose (early x)
  have ready : ∀ x, q.Deficit x d k (rows x) := fun x => Classical.choose_spec (early x)
  let note := fun x => (q.key x k, ((q.output x).wire x).broadcast n d)
  let held := fun x => (q.output x).fence x (rows x) d
  refine Puncture.cylinder data ((branch.array _).pair (hint.array _))
    useful pos note held ?_ ?_
  · intro x j
    obtain ⟨_,_,due,done,prices⟩ := ready x
    obtain ⟨w,paid,short⟩ := prices j
    exact Tree.hidden paid (((q.output x).available x due).weaken done) short
  intro x y same agree
  obtain ⟨route,hints⟩ := Prod.mk.inj same
  obtain ⟨ok,count,_⟩ := ready x
  have eq := selected count route
  have second := reads (ready y).1
  change ((q.output x).wire x).broadcast n d = ((q.output y).wire y).broadcast n d at hints
  dsimp only [held,run] at agree ⊢
  rw [← eq] at hints second agree ⊢
  obtain ⟨fixed,value⟩ := Expr.identify (reads ok) second agree hints
  exact ⟨fixed,congrArg answer value⟩

end Program
end Accelerando.Spur
