import Accelerando.Schedule.Spur
import Accelerando.Bounds.Speech

namespace Accelerando.Spur.Expr
open Cone

variable {n c k : Nat} {V S P A : Type} {x y : Input n c V}
    {e : Expr n c V S P A} {u v : Replies n c P}

/-- The wires a listener must actually inspect, given the first
    k layers of hints. Addresses always require their full support. -/
def exposed : Expr n c V S P A → Nat → List P
  | .lit _, _ => []
  | .read p a b .., _ => p :: (a.exposed 0 ++ b.exposed 0)
  | .gate l r aux g .., 0 => (aux.exposed 0 ++ g.exposed 0) ++ (l.exposed 0 ++ r.exposed 0)
  | .gate l r .., k+1 => l.exposed k ++ r.exposed k

def wire (x : Input n c V) : Expr n c V S P A → Tree P A
  | .lit _ => .fixed
  | .read p a b .. => .tap p (a.exposed 0 ++ b.exposed 0)
  | .gate l r aux g h _ => .join (l.wire x) (r.wire x) (h (aux.eval x) (g.eval x))
      (aux.exposed 0 ++ g.exposed 0)

theorem skeleton (e : Expr n c V S P A) (x y : Input n c V) :
    (e.wire x).frame = (e.wire y).frame := by
  induction e with
  | lit | read => rfl
  | gate _ _ _ _ _ _ left right _ _ => rw [wire,wire,Tree.frame,Tree.frame,left,right]

theorem scope (e : Expr n c V S P A) (x : Input n c V) (k : Nat) (p : P) :
    p ∈ e.exposed k ↔ p ∈ (e.wire x).taps ∨ p ∈ (e.wire x).mute k := by
  induction e generalizing k with
  | lit | read => cases k <;> simp [exposed,wire,Tree.taps,Tree.mute]
  | gate l r aux g h f left right _ _ =>
    cases k <;> simp only [exposed,wire,Tree.taps,Tree.mute,List.mem_append,left,right] <;>
      grind only

theorem observed (due : P → Nat) (e : Expr n c V S P A) :
    ∀ p ∈ e.exposed 0, due p ≤ e.ready due := by
  induction e with
  | lit => simp [exposed]
  | read p _ _ _ _ left right =>
    rw [exposed,ready,List.forall_mem_cons]
    refine ⟨by omega,?_⟩
    rw [List.forall_mem_append]
    exact ⟨fun q m => by have := left q m; omega,fun q m => by have := right q m; omega⟩
  | gate _ _ _ _ _ _ l r a b =>
    rw [exposed,ready]
    intro p mem
    simp only [List.mem_append] at mem
    rcases mem with (h|h)|h|h
    · have := a p h; omega
    · have := b p h; omega
    · have := l p h; omega
    have := r p h; omega

theorem available (x : Input n c V) (due : P → Nat) (e : Expr n c V S P A) :
    (e.wire x).Ready due (e.ready due) := by
  induction e with
  | lit => trivial
  | read p a b _ _ _ _ =>
    rw [ready,wire]
    refine ⟨by omega,?_⟩
    rw [List.forall_mem_append]
    exact ⟨fun q m => by have := observed due a q m; omega,
      fun q m => by have := observed due b q m; omega⟩
  | gate _ _ a b _ _ left right _ _ =>
    rw [ready,wire]
    exact ⟨_,Nat.lt_succ_self _,left.weaken (by omega),right.weaken (by omega),
      fun p m => by
        rcases List.mem_append.mp m with e|e
        · have := observed due a p e; omega
        have := observed due b p e; omega⟩

def Compatible (x y : Input n c V) (u v : Replies n c P) (ps : List P) :=
  ∀ p ∈ ps, ∀ j i, i ∈ u p j → i ∈ v p j → x j i = y j i

def Match (u v : Replies n c P) (ps : List P) := ∀ p ∈ ps, u p = v p

private theorem joined {ps qs : List P} :
    Compatible x y u v (ps ++ qs) ↔ Compatible x y u v ps ∧ Compatible x y u v qs :=
  List.forall_mem_append

private theorem matched {ps qs : List P} :
    Match u v (ps ++ qs) ↔ Match u v ps ∧ Match u v qs :=
  List.forall_mem_append

private theorem dark (x y : Input n c V) (e : Expr n c V S P A) :
    (e.wire x).tape 0 = (e.wire y).tape 0 := by
  cases e <;> rfl

/-- No fixed-address, single-level steering or shared-layout
    hypothesis. Compare only the digits fetched on both executions. -/
theorem lock (paid : e.served x u) (other : e.served y v)
    (agree : Compatible x y u v (e.exposed k))
    (hints : (e.wire x).tape k = (e.wire y).tape k) :
    Match u v (e.exposed k) ∧ e.eval x = e.eval y := by
  induction e generalizing k with
  | lit => exact ⟨by simp [Match,exposed],rfl⟩
  | read p a b pick take left right =>
    rw [exposed,Compatible,List.forall_mem_cons] at agree
    have inputs := joined.mp (show Compatible x y u v _ from agree.2)
    obtain ⟨l,le⟩ := left paid.2.1 other.2.1 inputs.1 (dark _ _ _)
    obtain ⟨r,re⟩ := right paid.2.2 other.2.2 inputs.2 (dark _ _ _)
    have hit : u p = v p := by rw [paid.1,other.1,le,re]
    refine ⟨?_,?_⟩
    · rw [exposed,Match,List.forall_mem_cons]
      exact ⟨hit,matched.mpr ⟨l,r⟩⟩
    rw [eval,eval,le,re,← other.1]
    apply congrArg
    unfold cells
    funext j
    apply List.map_congr_left
    intro i member
    exact agree.1 j i (by rwa [hit]) member
  | gate l r aux g h f left right side fourth =>
    cases k with
    | zero =>
      rw [exposed,joined,joined,joined] at agree
      obtain ⟨a,ae⟩ := side paid.2.2.1 other.2.2.1 agree.1.1 (dark _ _ _)
      obtain ⟨z,ze⟩ := fourth paid.2.2.2 other.2.2.2 agree.1.2 (dark _ _ _)
      obtain ⟨b,be⟩ := left paid.1 other.1 agree.2.1 (dark _ _ _)
      obtain ⟨c,ce⟩ := right paid.2.1 other.2.1 agree.2.2 (dark _ _ _)
      rw [exposed,matched,matched,matched,eval,eval,ze,ae,be,ce]
      exact ⟨⟨⟨a,z⟩,b,c⟩,rfl⟩
    | succ k =>
      rw [exposed,joined] at agree
      obtain ⟨head,tail⟩ := List.cons.inj hints
      have len : ((l.wire x).tape k).length = ((l.wire y).tape k).length := by
        rw [Tree.tape_length,Tree.tape_length,← Tree.frame_joins,← Tree.frame_joins (l.wire y),
          skeleton l x y]
      obtain ⟨lh,rh⟩ := List.append_inj tail len
      obtain ⟨b,be⟩ := left paid.1 other.1 agree.1 lh
      obtain ⟨c,ce⟩ := right paid.2.1 other.2.1 agree.2 rh
      rw [exposed,matched,eval,eval,head,be,ce]
      exact ⟨⟨b,c⟩,rfl⟩

end Accelerando.Spur.Expr
