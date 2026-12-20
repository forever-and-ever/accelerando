import Accelerando.Bounds.Cylinder
import Accelerando.Bounds.Unfold

namespace Accelerando.Spur
open Cone Census

variable {n c a b f d k : Nat} {P V S A B Y : Type} {q : Program n c V S P A B}
    {x y : Input n c V} {u v : Replies n c P}

namespace Expr

def screen (e : Expr n c V S P A) (x : Input n c V) (u : Replies n c P) (z d : Nat) :
    Puncture.Fence n c :=
  fun j => view (fun p => u p j) ((e.wire x).held z d)

theorem reach (e : Expr n c V S P A) (x : Input n c V) (u : Replies n c P) (z d j i) :
    e.screen x u z d j i ↔ ∃ p ∈ e.exposed ((e.wire x).radius z d), i ∈ u p j := by
  simp only [screen,view,Tree.held,List.mem_append,scope _ x]

theorem pin [Inhabited A] {z : Nat} {e : Expr n c V S P A}
    (one : e.served x u) (two : e.served y v)
    (agree : Puncture.Overlap (e.screen x u z d) (e.screen y v z d) x y)
    (hints : (e.wire x).broadcast z d = (e.wire y).broadcast z d) :
    e.screen x u z d = e.screen y v z d ∧ e.eval x = e.eval y := by
  have same := skeleton e x y
  have len : (e.wire y).radius z d = (e.wire x).radius z d := by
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

abbrev fence (e : Expr n c V S P A) (x : Input n c V) (u : Replies n c P) (d : Nat) :=
  e.screen x u n d

theorem identify [Inhabited A] {e : Expr n c V S P A}
    (one : e.served x u) (two : e.served y v)
    (agree : Puncture.Overlap (e.fence x u d) (e.fence y v d) x y)
    (hints : (e.wire x).broadcast n d = (e.wire y).broadcast n d) :
    e.fence x u d = e.fence y v d ∧ e.eval x = e.eval y :=
  pin one two agree hints

end Expr

namespace Program

/-- What remains of a back end after elimination of all resources
    except the tariff on the actual replies. -/
def Deficit (q : Program n c V S P A B) (x : Input n c V) (d k : Nat)
    (u : Replies n c P) :=
  q.served x u ∧ (q.path x).length ≤ k ∧
    ∀ j, ∃ w, ((q.output x).wire x).Paid (fun p => u p j) w d ∧ 2^d < Mass.total w

/-- A report must determine just the expression and the annotations
    above its speaking radius. No agreement on read addresses is assumed. -/
def SameKey [Inhabited A] (q : Program n c V S P A B) (d : Nat) (x y : Input n c V) :=
  q.output x = q.output y ∧
    ((q.output x).wire x).broadcast n d = ((q.output y).wire y).broadcast n d

theorem volume [Inhabited A] {X Z : Type} {g m : Nat}
    (source : Code X g) (data : Code V b) (channel : Code Z m) (answer : S → Y)
    {target : Input n c V → Y} (useful : Puncture.Recovers target)
    (read : X → Input n c V) (unique : ∀ i j, read i = read j → i = j)
    (correct : ∀ i, answer (q.run (read i)) = target (read i))
    (rows : X → Replies n c P)
    (early : ∀ i, ∃ len, q.Deficit (read i) d len (rows i))
    (note : X → Z) (exactKey : ∀ i j, note i = note j → q.SameKey d (read i) (read j)) :
    g*b^c ≤ (b^n)^c*m := by
  let held := fun i => (q.output (read i)).fence (read i) (rows i) d
  refine Puncture.volume source data channel useful read unique note held ?_ ?_
  · intro i j
    obtain ⟨_,_,_,prices⟩ := early i
    obtain ⟨w,paid,short⟩ := prices j
    exact Tree.hidden paid short
  intro i j same agree
  obtain ⟨route,hints⟩ := exactKey i j same
  obtain ⟨_,one⟩ := early i
  obtain ⟨_,two⟩ := early j
  have second := reads two.1
  rw [← correct,← correct]
  dsimp only [held,run] at agree ⊢
  rw [← route] at hints second agree ⊢
  obtain ⟨fixed,value⟩ := Expr.identify (reads one.1) second agree hints
  exact ⟨fixed,congrArg answer value⟩

theorem subset [Inhabited A] [Inhabited B] {X : Type} {g : Nat}
    (source : Code X g) (data : Code V b) (hint : Code A a) (branch : Code B f)
    (answer : S → Y) {target : Input n c V → Y} (useful : Puncture.Recovers target)
    (read : X → Input n c V) (unique : ∀ i j, read i = read j → i = j)
    (correct : ∀ i, answer (q.run (read i)) = target (read i))
    (early : ∀ i, ∃ rows, q.Deficit (read i) d k rows) :
    g*b^c ≤ (b^n)^c * (f^k * a^(n-2)) := by
  let note := fun x => (q.key x k, ((q.output x).wire x).broadcast n d)
  refine volume source data ((branch.array k).pair (hint.array (n-2)))
    (q := q) (d := d) answer useful read unique correct (fun i => Classical.choose (early i))
    (fun i => ⟨k,Classical.choose_spec (early i)⟩) (note ∘ read) ?_
  intro i j same
  obtain ⟨route,hints⟩ := Prod.mk.inj same
  exact ⟨selected (Classical.choose_spec (early i)).2.1 route,hints⟩

theorem converse [Inhabited A] [Inhabited B]
    (data : Code V b) (hint : Code A a) (branch : Code B f)
    (pos : 0 < b) (answer : S → Y)
    (useful : Puncture.Recovers (fun x => answer (q.run x)))
    (early : ∀ x, ∃ rows, q.Deficit x d k rows) :
    b^c ≤ f^k * a^(n-2) := by
  exact Nat.le_of_mul_le_mul_left
    (subset ((data.array n).array c) data hint branch (q := q)
      answer useful id (fun _ _ h => h) (fun _ => rfl) early)
    (Nat.pow_pos (Nat.pow_pos pos))

end Program
end Accelerando.Spur
