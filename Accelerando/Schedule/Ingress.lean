import Std

namespace Accelerando.Joint.Ingress

variable {E : Type}

/-- Deliver a stream in order. A prefix costs the sum of its tokens;
    delivery through a job must precede its issue, not its completion. -/
def sent (charge : E → Nat) (issue : Nat → Nat) (width deadline : Nat) :
    Nat → Nat → List E → Prop
  | _,used,[] => used ≤ width*(deadline+1)
  | i,used,e::rest =>
    used + charge e ≤ width*(issue i+1) ∧ sent charge issue width deadline
      (i+1) (used+charge e) rest

def tokens (charge : E → Nat) : List E → Nat
  | [] => 0
  | e::rest => charge e + tokens charge rest

variable {charge : E → Nat} {issue : Nat → Nat}
    {w d i c : Nat} {es : List E}

def verify (charge : E → Nat) (issue : Nat → Nat) (width deadline : Nat) :
    Nat → Nat → List E → Bool
  | _,used,[] => decide (used ≤ width*(deadline+1))
  | i,used,e::rest =>
    decide (used + charge e ≤ width*(issue i+1)) && verify charge issue width deadline
      (i+1) (used+charge e) rest

theorem verified : verify charge issue w d i c es ↔ sent charge issue w d i c es := by
  induction es generalizing i c with
  | nil => simp [verify,sent]
  | cons e es ih => simp only [verify,sent,Bool.and_eq_true,decide_eq_true_eq,ih]

theorem later {e : Nat} (ok : sent charge issue w d i c es) (wait : d ≤ e) :
    sent charge issue w e i c es := by
  induction es generalizing i c with
  | nil => exact Nat.le_trans ok (Nat.mul_le_mul_left w (Nat.succ_le_succ wait))
  | cons _ _ ih => exact ⟨ok.1,ih ok.2⟩

theorem volume (ok : sent charge issue w d i c es) : c + tokens charge es ≤ w*(d+1) := by
  induction es generalizing i c with
  | nil => exact ok
  | cons e es ih =>
    rw [tokens,← Nat.add_assoc]
    exact ih ok.2

theorem instant (ok : c + tokens charge es ≤ w) : sent charge issue w d i c es := by
  induction es generalizing i c with
  | nil =>
    rw [tokens] at ok
    rw [sent,Nat.mul_add,Nat.mul_one]
    omega
  | cons e es ih =>
    rw [tokens,← Nat.add_assoc] at ok
    refine ⟨?_,ih ok⟩
    rw [Nat.mul_add,Nat.mul_one]
    omega

end Accelerando.Joint.Ingress
