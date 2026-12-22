import Accelerando.Schedule.Plan

namespace Accelerando.Joint

/-- One renamed instruction. Names include flags, memory tokens and
    any other dependency that must survive out-of-order issue. -/
structure Instruction (K R : Type) where
  front : Route R
  execute : Route R
  sources : List K := []
  targets : List K := []
  deriving DecidableEq, Repr

namespace Scoreboard
variable {K R X : Type}

/-- Abstract instruction order and concrete availability use the same
    overwrite operation. A write cannot hide the instruction's own inputs. -/
structure File (K X : Type) where
  door : X
  atName : K → X

def empty (x : X) : File K X := ⟨x, fun _ => x⟩

variable [DecidableEq K]

def File.next (s : File K X) (op : Instruction K R) (front back : X) : File K X :=
  ⟨front,fun k => if k ∈ op.targets then back else s.atName k⟩

def needs (how : Anchor) (i : Option Nat) : List Edge :=
  i.toList.map fun k => {source := k, anchor := how}

def gates (s : File K (Option Nat)) (op : Instruction K R) (i : Nat) : List (Job R) :=
  [{routes := [op.front], needs := needs .start s.door},
   {routes := [op.execute], needs := {source := i,anchor := .start} ::
      op.sources.flatMap fun k => needs .finish (s.atName k)}]

def lower (s : File K (Option Nat)) (i : Nat) : List (Instruction K R) → List (Job R)
  | [] => []
  | op::ops => gates s op i ++ lower (s.next op (some i) (some (i+1))) (i+2) ops

def jobs := @lower K R _ (empty none) 0

/-- Dispatch and execution need not be adjacent in time. -/
structure Beat (K R : Type) where
  op : Instruction K R
  enter : Nat
  issue : Nat
  deriving DecidableEq, Repr

abbrev Tile (K R : Type) := List (Beat K R)
def path (z : Tile K R) := z.map Beat.op
def Beat.front (b : Beat K R) : Slot R := ⟨b.enter,b.op.front⟩
def Beat.back (b : Beat K R) : Slot R := ⟨b.issue,b.op.execute⟩

def plan (z : Tile K R) : Plan R := z.flatMap fun b => [b.front,b.back]

def File.LE (s t : File K Nat) := s.door ≤ t.door ∧ ∀ k, s.atName k ≤ t.atName k

def clear (r : Route R) : Prop := 0 < r.duration ∧ ∀ u ∈ r.uses, u.tick < r.duration

def Ready (s : File K Nat) (b : Beat K R) :=
  clear b.op.front ∧ clear b.op.execute ∧ s.door ≤ b.enter ∧ b.enter ≤ b.issue ∧
    ∀ k ∈ b.op.sources, s.atName k ≤ b.issue

def Run (s t : File K Nat) : Tile K R → Prop
  | [] => s.LE t
  | b::z => Ready s b ∧ Run (s.next b.op b.enter b.back.finish) t z

variable {s t u : File K Nat} {z y : Tile K R}

theorem Run.weaken (ok : Run t u z) (le : s.LE t) : Run s u z := by
  induction z generalizing s t with
  | nil => exact ⟨Nat.le_trans le.1 ok.1, fun k => Nat.le_trans (le.2 k) (ok.2 k)⟩
  | cons b z ih =>
    obtain ⟨⟨a,c,d,e,f⟩,r⟩ := ok
    exact ⟨⟨a,c,Nat.le_trans le.1 d,e,fun k hk => Nat.le_trans (le.2 _) (f k hk)⟩,
      ih r ⟨Nat.le_refl _,fun k => by simp only [File.next]; split; exact Nat.le_refl _; exact le.2 _⟩⟩

theorem Run.append (left : Run s t z) (right : Run t u y) : Run s u (z ++ y) := by
  induction z generalizing s with
  | nil => exact right.weaken left
  | cons b z ih => exact ⟨left.1,ih left.2⟩

private def Carries (p : Plan R) (h : Anchor) (x : Option Nat) (d : Nat) : Prop :=
  ∀ i, x = some i → ∃ slot, p[i]? = some slot ∧
    (match h with | .start => slot.start | .finish => slot.finish) ≤ d

private def Invariant (p : Plan R) (m : File K (Option Nat)) (a : File K Nat) :=
  Carries p .start m.door a.door ∧ ∀ k, Carries p .finish (m.atName k) (a.atName k)

private theorem Carries.edge {p : Plan R} {x : Option Nat} {d t : Nat} {h : Anchor}
    (bound : Carries p h x d) (le : d ≤ t) (e : Edge) (he : e ∈ needs h x) :
    e.holds .single p t := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  obtain ⟨slot,atSlot,early⟩ := bound k (Option.mem_toList.mp hk)
  simp only [Edge.holds,atSlot,Option.any_some,Edge.accepts,decide_eq_true_eq]
  cases h <;> exact ⟨trivial, Nat.le_trans early le⟩

variable [DecidableEq R]

private def suitable (p : Plan R) (x : Job R × Slot R) :=
  x.1.allows x.2 && x.1.needs.all (·.holds .single p x.2.start)

private theorem matchUp (ok : Run s t z) (base : Plan R)
    (m : File K (Option Nat)) (inv : Invariant (base ++ plan z) m s) :
    ((lower m base.length (path z)).zip (plan z)).all (suitable (base ++ plan z)) := by
  induction z generalizing s m base with
  | nil => rfl
  | cons b z ih =>
    let p := base ++ plan (b::z)
    have atF : p[base.length]? = some b.front := by
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
    have atB : p[base.length+1]? = some b.back := by
      rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; rfl
    obtain ⟨⟨cf,cb,door,order,ready⟩,rest⟩ := ok
    have step : Invariant p (m.next b.op (some base.length) (some (base.length+1)))
        (s.next b.op b.enter b.back.finish) := by
      constructor
      · intro k h
        cases Option.some.inj h
        exact ⟨_,atF,Nat.le_refl _⟩
      intro k
      simp only [File.next]
      split
      · intro i h
        cases Option.some.inj h
        exact ⟨_,atB,Nat.le_refl _⟩
      exact inv.2 k
    let more := base ++ [b.front,b.back]
    have same : more ++ plan z = p := by simp [more,p,plan]
    have len : more.length = base.length + 2 := by simp [more]
    have next := ih rest more (m.next b.op (some base.length) (some (base.length+1))) (same.symm ▸ step)
    rw [same,len] at next
    change (suitable p (⟨[b.op.front],needs .start m.door,0⟩,b.front) &&
      (suitable p (⟨[b.op.execute],{source := base.length,anchor := .start} ::
        b.op.sources.flatMap (fun k => needs .finish (m.atName k)),0⟩,b.back) &&
        _)) = true
    refine Bool.and_eq_true_iff.mpr ⟨?_,Bool.and_eq_true_iff.mpr ⟨?_,next⟩⟩
    · refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr (inv.1.edge door)⟩
      simp [Job.allows,Beat.front,cf.1]
      exact fun u hu => decide_eq_true (cf.2 u hu)
    refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr ?_⟩
    · simp [Job.allows,Beat.back,cb.1]
      exact fun u hu => decide_eq_true (cb.2 u hu)
    intro e he
    rcases List.mem_cons.mp he with rfl | more
    · simp [Edge.holds,atF,Edge.accepts,Beat.front,Beat.back,order]
    obtain ⟨k,hk,mem⟩ := List.mem_flatMap.mp more
    exact (inv.2 k).edge (ready k hk) _ mem

theorem Run.placed (ok : Run (empty 0) t z) : placed .single (jobs (path z)) (plan z) := by
  have size (i : Nat) (m : File K (Option Nat)) : (lower m i (path z)).length = (plan z).length := by
    clear ok
    induction z generalizing i m with
    | nil => rfl
    | cons b z ih =>
      simp only [path,plan,List.map_cons,List.flatMap_cons,lower,List.length_append]
      exact congrArg (2 + ·) (ih _ _)
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (size 0 (empty none)).symm,?_⟩
  exact matchUp ok [] (empty none) ⟨by intro i h; contradiction,
    by intro k i h; contradiction⟩

end Scoreboard
end Accelerando.Joint
