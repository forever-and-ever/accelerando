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
