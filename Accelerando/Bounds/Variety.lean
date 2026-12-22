import Accelerando.Bounds.Speech
import Accelerando.Bounds.Spare
import Accelerando.Bounds.Fan

namespace Accelerando.Cone.Account
open Census Mass Puncture

variable {n c a b p d : Nat} {P A K V Y : Type}
    {x y : Board n c V} {u v : Account P A n c}

def anchors (u : Account P A n c) : Fence n c :=
  fun j => view (u.rows j) u.roots.answer.steering

def field (u : Account P A n c) (d : Nat) : Fence n c :=
  fun j => view (u.rows j) (u.roots.answer.held n d)

theorem within (u : Account P A n c) (d j i) (h : u.anchors j i) : u.field d j i := by
  obtain ⟨port,mem,hit⟩ := h
  exact ⟨port,List.mem_append_left _ (Tree.included _ mem),hit⟩

def Heavy (u : Account P A n c) (d : Nat) :=
  ∃ due, u.roots.answer.Ready due d ∧ ∀ j,
    ∃ w, Tariff due (u.rows j) w ∧ 2^d < total w

theorem free (h : u.Heavy d) : Free (u.field d) := by
  intro j
  obtain ⟨_,ready,priced⟩ := h
  obtain ⟨_,payment,short⟩ := priced j
  exact Tree.hidden (Tree.paid payment ready) short

/-- Condition only on the label and steering footprint. In particular
    neither placements nor completion times must be fixed on a path. -/
def Same (d : Nat) (x y : Board n c V) (u v : Account P A n c) :=
  u.anchors = v.anchors ∧ (Agree u.anchors x y →
    u.roots.answer.frame = v.roots.answer.frame ∧ u.field d = v.field d)

variable [Inhabited A]

theorem distinguish (same : u.roots.answer.frame = v.roots.answer.frame)
    (msg : u.roots.answer.broadcast n d = v.roots.answer.broadcast n d)
    (eq : Agree (u.field d) x y) :
    ¬u.roots.answer.Rift (u.moved x y) v.roots.answer := by
  intro diff
  obtain ⟨p,member,j,i,hit,ne⟩ :=
    Tree.audible same (Tree.received same msg) diff
  exact ne (eq j i ⟨p,member,hit⟩)

/-- A conditional converse. A rival that evades the weight bound on
    all executions must pay in label variety or hint bandwidth. -/
theorem variety {result : Board n c V → Y} (useful : Recovers result)
    (data : Code V b) (route : Code K p) (aux : Code A a)
    (pos : 0 < n) (base : 0 < b)
    (path : Board n c V → Account P A n c) (label : Board n c V → K)
    (law : ∀ x y, label x = label y → Same d x y (path x) (path y) ∧
      (Agree (path x).anchors x y → result x ≠ result y →
        (path x).roots.answer.Rift ((path x).moved x y) (path y).roots.answer))
    (cheap : ∀ x, (path x).Heavy d) :
    b^c ≤ p*a^(n-2) := by
  refine Puncture.adaptive data route (aux.array _) useful pos base label
    (fun x => (path x).roots.answer.broadcast n d)
    (fun x => (path x).anchors) (fun x => (path x).field d)
    (fun x => within _ _) (fun x => free (cheap x)) ?_
  intro x y key
  obtain ⟨⟨fence,rest⟩,separate⟩ := law x y key
  refine ⟨fence,fun agree => ?_⟩
  obtain ⟨shape,foot⟩ := rest agree
  refine ⟨foot,fun msg eq => ?_⟩
  exact Classical.byContradiction (fun ne => distinguish shape msg eq (separate agree ne))

end Accelerando.Cone.Account
