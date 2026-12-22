import Accelerando.Results.Braid.Calendar

namespace Accelerando.Braid
open Joint V3.Conveyor
open AArch64.Tile (Entry caller)
open AArch64.Stencil (Reg)

variable {n H : Nat} {K : Type} {w : List Bool} (p : Page n)

def poison : Entry :=
  ⟨{caller with x := fun j => if j = 0 then BitVec.ofNat 64 p.dst else caller.x j},fun _ => 1⟩

theorem legal : (contract p).pre (poison p) := by
  have small : p.dst < 2^64 := by have := p.room; have := p.live;omega
  exact ⟨⟨show (0x1000000 : BitVec 64).toNat % 16 = 0 by decide,rfl⟩,Nat.mod_eq_of_lt small⟩

theorem volume : (sectors 16 p.dst (32*n)).length = 2*n := by
  rw [sectors,List.length_range']
  have := p.aligned
  split <;> omega

def Accounts (b : Behavior Entry (List (Stamped K))) :=
  ∀ s t ops, (contract p).pre s → b.returns s t ops →
    Written (sector 16 s.data) (sector 16 t.data) 1 Stamped.writes ops

theorem admitted (length : w.length = n) : Accounts p (call p w (bytesOf w)) := by
  intro s t ops valid ran
  have ok := correct p length
  cases ok.only valid ran
  apply Written.frame (b:=p.dst) (n:=32*n) _ (by decide)
    (by rw [volume,work,length];exact Nat.le_refl _)
  intro a outside
  rw [(ok.result valid ran).2,Pattern.paint,ByteBank.write,if_neg (by omega)]

def Rival (ops : List (Stamped K)) :=
  ∃ b, Accounts p b ∧ Implements b (contract p) ∧ ∃ t, b.returns (poison p) t ops

theorem mandatory {ops : List (Stamped K)} (h : Rival p ops) :
    2*n ≤ demand Stamped.writes ops := by
  obtain ⟨b,paid,right,t,ran⟩ := h
  have cover := paid _ _ _ (legal p) ran
  rw [(right.result (legal p) ran).2] at cover
  rw [← volume p]
  refine Marked.work (Dirty.marked ?_ (by decide)) cover
  intro i hi
  rw [Pattern.paint,ByteBank.write,if_pos (by omega)]
  exact show (1 : BitVec 8) ≠ 0 by decide

theorem lower (H : Nat) [DecidableEq K] {ops : List (Stamped K)}
    (h : Rival p ops) {d : Nat} {plans : Train Port}
    (ok : Repeats supply ((StoreMode.clock H K).lower ops) d plans) :
    plans.length*n ≤ d := by
  apply StoreMode.pressure H ok
  rw [StoreMode.cost]
  exact Nat.le_trans (mandatory p h) (Nat.le_add_right ..)

/-- A closed formula for the optimum interval of each *specific*
    function. The bound rules out amortizing a fractional win by
    scheduling many invocations together. -/
structure Exact (H : Nat) (w : List Bool) : Prop where
  correct : Uniform (call p w (bytesOf w)) (contract p) (trace w)
  admitted : Accounts p (call p w (bytesOf w))
  upper : Repeats supply ((StoreMode.clock H Reg).lower (trace w)) (Afterglow.price H w)
    [(ticket H w).place 0]
  lower : ∀ {d plans}, Repeats supply ((StoreMode.clock H Reg).lower (trace w)) d plans →
    plans.length * Afterglow.price H w ≤ d

theorem all (H : Nat) (length : w.length = n) : Exact p H w :=
  ⟨correct p length,admitted p length,repeats H (by rw [length];exact p.live),
    fun ok => StoreMode.pressure H ok (Nat.le_of_eq (charged ..).symm)⟩

structure Certificate (H : Nat) (w : List Bool) : Prop extends Exact p H w where
  cost : Afterglow.price H w = n
  eligible : Rival p (trace w)
  minimal : ∀ {K : Type} [DecidableEq K] {ops : List (Stamped K)} {d plans},
    Rival p ops → Repeats supply ((StoreMode.clock H K).lower ops) d plans →
    plans.length * Afterglow.price H w ≤ d

theorem optimal {H : Nat} (length : w.length = n) (price : Afterglow.price H w = n) :
    Certificate p H w := by
  have a := all p H length
  obtain ⟨t,ops,ran⟩ := (a.correct.total _ (legal p)).2
  have stays := a.correct.only (legal p) ran
  refine ⟨a,price,⟨_,a.admitted,a.correct.toImplements,t,stays ▸ ran⟩,?_⟩
  rw [price]
  exact fun h ok => lower p H h ok

theorem pure (H : Nat) (b : Bool) : Certificate p H (List.replicate n b) :=
  optimal p List.length_replicate (by cases b; exact Afterglow.never ..; exact Afterglow.always ..)

theorem unique (H : Nat) : Certificate p H (List.replicate n true) ∧
    ∀ v, v.length = n → (image v).length ≤ (image (List.replicate n true)).length →
      v = List.replicate n true := by
  refine ⟨pure p H true,?_⟩
  intro v length few
  rw [instructions (List.replicate ..)] at few
  have none : (List.replicate n true).count false = 0 := List.count_eq_zero_of_not_mem (by simp)
  simp [none] at few
  exact (shortest v (by rw [length];exact few)).trans (by rw [length])

end Accelerando.Braid
