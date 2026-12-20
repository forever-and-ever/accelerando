import Accelerando.Models.V3.Curve
import Accelerando.Models.V3.Horizon

namespace Accelerando.V3.Anvil
open Spur Mass

structure Bill where
  curve : Curve
  fee : Nat

def tariff (k c : Nat) : Bill :=
  if k = 4 then
    if c = 2 then ⟨⟨3,64,0,64⟩,64⟩ else ⟨⟨2,64,48,112⟩,0⟩
  else if c = 2 then ⟨⟨4,128,0,64⟩,128⟩
    else if c = 3 then ⟨⟨3,64,128,96⟩,64⟩ else ⟨⟨2,64,64,128⟩,0⟩

def horizon (k : Nat) := if k = 4 then 9 else 10
def cost (k : Nat) := horizon k+1

def Bill.wins (b : Bill) (k c : Nat) :=
  0 < b.curve.waves ∧ c < horizon k ∧
    b.curve.accepts (horizon k-(c+1)) (horizon k) b.fee ∧
    ∀ q : Fin (k+1), 2^(horizon k) < b.fee*(if c < 4 then 5 else 1) +
      b.curve.floor 16 k q.val

instance (b : Bill) (k c : Nat) : Decidable (b.wins k c) := by
  unfold Bill.wins; infer_instance

variable {k c d : Nat} {t : Table 16} {A S : Type}

theorem schedules (rate : k = 3 ∨ k = 4) (range : 2 ≤ c ∧ c ≤ 4) :
    (tariff k c).wins k c := by
  rcases rate with rfl|rfl <;>
    rcases (show c = 2 ∨ c = 3 ∨ c = 4 by omega) with rfl|rfl|rfl <;> decide +kernel

private theorem shallow (e : Cone.Tree Scalar.Port A) (c : Nat)
    (low : c < 2) : e.joins (c+1) ≤ 3 := by
  have one (e : Cone.Tree Scalar.Port A) : e.joins 1 ≤ 1 := by
    have zero (z : Cone.Tree Scalar.Port A) : z.joins 0 = 0 := by cases z <;> rfl
    cases e <;> simp [Cone.Tree.joins,zero]
  rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl
  · exact Nat.le_trans (one e) (by decide)
  cases e with
  | join l r a g =>
    rw [Cone.Tree.joins]
    have := one l
    have right := one r
    omega
  | _ => exact Nat.zero_le _

theorem silence {x : Record} {e : Wire S A} (h : Issued t d k) (rate : k = 3 ∨ k = 4)
    (quick : e.ready t.reply ≤ horizon k) :
    Puncture.Free (e.screen x t.served 5 4) := by
  intro j
  let depth := (e.wire x).radius 5 4
  obtain ⟨low,_,above⟩ := (e.wire x).radius_spec 5 4
  have reach : 2 ≤ depth := by
    apply Nat.le_of_not_gt
    intro short
    have far := above (show depth < 4 by omega)
    have := shallow (e.wire x) depth short
    change 5 ≤ (e.wire x).joins (depth+1)+1 at far
    omega
  let b := tariff k depth
  obtain ⟨pos,less,valid,limit⟩ := schedules rate ⟨reach,low⟩
  have cap : t.early.length ≤ k := by have := h.bound j (ticks := 1) (by decide); omega
  have price := limit ⟨t.early.length,by omega⟩
  have billable : (if depth < 4 then 5 else 1) ≤ (e.wire x).joins (depth+1)+1 := by
    split
    · next early => exact above early
    omega
  have full : 2^(horizon k) < b.fee*((e.wire x).joins (depth+1)+1)+total (b.curve.row t j) :=
    Nat.lt_of_lt_of_le price (Nat.add_le_add (Nat.mul_le_mul_left _ billable)
      (b.curve.volume h pos j))
  obtain ⟨i,miss⟩ := Expr.missing (e := e) (Curve.sound h valid j) quick (by omega) full
  exact ⟨i,fun seen => miss ((e.reach _ _ _ _ _ _).mp seen)⟩

end Accelerando.V3.Anvil
