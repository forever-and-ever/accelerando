import Accelerando.Schedule.Fare

namespace Accelerando.Joint
inductive Along {X : Type} (r : X → X → Prop) : List X → List X → Prop
  | nil : Along r [] []
  | cons {a b xs ys} : r a b → Along r xs ys → Along r (a::xs) (b::ys)

theorem Along.append {X : Type} {r : X → X → Prop} {a b c d : List X}
    (h : Along r a b) (g : Along r c d) : Along r (a++c) (b++d) := by
  induction h with
  | nil => exact g
  | cons step _ ih => exact .cons step ih

namespace Instruction

variable {G R : Type} [DecidableEq R]

/-- Keep every producer, rename group and program-order edge.
    The consumer may need fewer operands and finish sooner. -/
structure Shrink (x y : Instruction G R) : Prop where
  front : x.front = y.front
  target : x.targets = y.targets
  needs : x.sources ⊆ y.sources
  duration : x.execute.duration ≤ y.execute.duration
  costs : ∀ atTick r t, load (Slot.draws ⟨atTick,x.execute⟩ .single) r t ≤
    load (Slot.draws ⟨atTick,y.execute⟩ .single) r t
  safe : Scoreboard.clear y.execute → Scoreboard.clear x.execute
  now : (∀ d ∈ y.execute.uses, d.tick = 0) → ∀ d ∈ x.execute.uses, d.tick = 0

theorem Shrink.refl (x : Instruction G R) : Shrink x x :=
  ⟨rfl,rfl,fun _ h => h,Nat.le_refl _,fun _ _ _ => Nat.le_refl _,id,id⟩

theorem Shrink.same (xs : List (Instruction G R)) : Along Shrink xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.refl _) ih

end Instruction
namespace Scoreboard

variable {G R : Type} [DecidableEq R] [DecidableEq G] {cap : Supply R}
  {u : R} {age price : Nat} {x y : Tile G R} {xs ys : List (Instruction G R)}

private def copy (a b : Beat G R) : Prop :=
  a.enter = b.enter ∧ a.issue = b.issue ∧ a.op.Shrink b.op

omit [DecidableEq G] in
private theorem mount (h : Along Instruction.Shrink xs (path y)) :
    ∃ x, path x = xs ∧ Along copy x y := by
  induction y generalizing xs with
  | nil =>
    cases h
    exact ⟨[],rfl,.nil⟩
  | cons b y ih =>
    cases h with
    | @cons a _ _ _ small rest =>
      obtain ⟨x,rfl,less⟩ := ih rest
      exact ⟨⟨a,b.enter,b.issue⟩::x,rfl,.cons ⟨rfl,rfl,small⟩ less⟩

private theorem mimic (h : Along copy x y) {s t} (run : Run s t y) : Run s t x := by
  induction h generalizing s with
  | nil => exact run
  | @cons a b x y same _ ih =>
    obtain ⟨en,atB,sub⟩ := same
    obtain ⟨⟨cf,ce,door,next,reads⟩,more⟩ := run
    refine ⟨⟨sub.front.symm ▸ cf,sub.safe ce,by rw [en]; exact door,by rw [en,atB]; exact next,
      fun k hk => atB.symm ▸ reads k (sub.needs hk)⟩,(ih more).weaken ⟨Nat.le_of_eq en,?_⟩⟩
    intro k
    simp only [File.next,sub.target,Beat.back,Slot.finish,atB]
    split
    · exact Nat.add_le_add_left sub.duration _
    exact Nat.le_refl _

omit [DecidableEq G] in
private theorem less (h : Along copy x y) (r : R) (t : Nat) :
    load (footprint .single (plan x)) r t ≤ load (footprint .single (plan y)) r t := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons a b x y same _ ih =>
    obtain ⟨en,atB,sub⟩ := same
    have front : a.front = b.front := by simp only [Beat.front,en,sub.front]
    simp only [plan,List.flatMap_cons,List.cons_append,List.nil_append,footprint,
      load_append,front,Beat.back,atB]
    exact Nat.add_le_add_left (Nat.add_le_add (sub.costs _ _ _) ih) _

omit [DecidableEq G] in
private theorem bounds (h : Along copy x y) {t stop : Nat} {prev : Option Nat}
    (ok : grouped u prev y = true) (last : ∀ b ∈ y, b.enter+age < t)
    (quick : Dwell age y) (now : Cadence.Immediate (plan y)) (done : Done (plan y) stop) :
    grouped u prev x = true ∧ (∀ b ∈ x, b.enter+age < t) ∧ Dwell age x ∧
      Cadence.Immediate (plan x) ∧ Done (plan x) stop := by
  induction h generalizing prev with
  | nil => exact ⟨ok,last,quick,now,done⟩
  | @cons a b x y same _ ih =>
    obtain ⟨en,atB,sub⟩ := same
    have front : a.front = b.front := by simp only [Beat.front,en,sub.front]
    have fin : a.back.finish ≤ b.back.finish := by
      simp only [Beat.back,Slot.finish,atB]
      exact Nat.add_le_add_left sub.duration _
    simp only [Dwell,Cadence.Immediate,Done,plan,List.flatMap_cons,List.cons_append,
      List.nil_append,List.forall_mem_cons,grouped,Bool.and_eq_true] at ok last quick now done ⊢
    obtain ⟨g,l,q,n,d⟩ := ih ok.2 last.2 quick.2 now.2.2 done.2.2
    refine ⟨⟨?_,en.symm ▸ g⟩,⟨by rw [en];exact last.1,l⟩,
      ⟨⟨by rw [front,en]; exact quick.1.1,Nat.le_trans fin (by rw [en];exact quick.1.2)⟩,q⟩,
      ⟨by rw [front]; exact now.1,sub.now now.2.1,n⟩,
      by rw [front]; exact done.1,Nat.le_trans fin done.2.1,d⟩
    simpa only [starts,sub.front,en] using ok.1

theorem Fare.shrink (h : Fare cap u age ys price)
    (smaller : Along Instruction.Shrink xs ys) : Fare cap u age xs price := by
  intro a
  obtain ⟨y,rfl,ok,limit⟩ := h a
  obtain ⟨x,rfl,sub⟩ := mount smaller
  obtain ⟨g,last,quick,now,done⟩ := bounds sub limit.groups limit.last ok.quick ok.instant ok.drain
  exact ⟨x,rfl,⟨mimic sub ok.order,quick,fun r t => Nat.le_trans (less sub r t) (ok.paid r t),now,done⟩,
    g,last⟩

end Scoreboard
end Accelerando.Joint
