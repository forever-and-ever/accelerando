import Accelerando.Core.Demand

namespace Accelerando

/-- Repeated trials. Breaks between windows have no requirements. -/
structure Streak {X : Type} (next : X → X → Prop) where
  calls : List X
  linked : ∀ a x y b, calls = a ++ x::y::b → next x y

namespace Streak
variable {X : Type} {next : X → X → Prop} {charge : X → Nat} {k : Nat}

def links (s : Streak next) := s.calls.length-1
def price (charge : X → Nat) (s : Streak next) := demand charge s.calls

theorem floor (cut : ∀ x y, next x y → k ≤ charge y) (s : Streak next) :
    s.links*k ≤ s.price charge := by
  have tail (x : X) (ys : List X)
      (ok : ∀ a u v b, x::ys = a ++ u::v::b → next u v) :
      ys.length*k ≤ demand charge ys := by
    induction ys generalizing x with
    | nil => rw [List.length_nil,Nat.zero_mul];exact Nat.zero_le _
    | cons y ys ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (cut x y (ok [] _ _ _ rfl)) (ih y fun a u v b eq =>
        ok (x::a) _ _ _ (congrArg (x :: ·) eq))
  obtain ⟨calls,h⟩ := s
  cases calls with
  | nil => simp [links]
  | cons x xs =>
    change xs.length*k ≤ charge x + demand charge xs
    exact Nat.le_trans (tail x xs h) (Nat.le_add_left ..)

theorem pooled (cut : ∀ x y, next x y → k ≤ charge y) (runs : List (Streak next)) :
    demand links runs * k ≤ demand (price charge) runs := by
  induction runs with
  | nil => simp [demand]
  | cons s ss ih =>
    change (s.links + demand links ss)*k ≤ price charge s + demand (price charge) ss
    rw [Nat.add_mul]
    exact Nat.add_le_add (floor cut s) ih

/-- An independent rival need not share a resource schedule with
    the reference. The only bridge is a constraint on its own output. -/
structure Envelope (charge : X → Nat) (runs : List (Streak next))
    (time gain period burst : Nat) : Prop where
  law : period * demand (price charge) runs ≤ gain * time + period * burst

variable {runs : List (Streak next)} {time gain period burst : Nat}

theorem Envelope.bound (ok : Envelope charge runs time gain period burst)
    (cut : ∀ x y, next x y → k ≤ charge y) :
    period*(demand links runs*k) ≤ gain*time + period*burst :=
  Nat.le_trans (Nat.mul_le_mul_left period (pooled cut runs)) ok.law

theorem Envelope.margin (ok : Envelope charge runs time gain period burst)
    (cut : ∀ x y, next x y → k ≤ charge y) (pos : 0 < gain)
    {a b reference : Nat}
    (room : gain * (b * reference) + a * (period * burst) ≤
      a * (period * (demand links runs*k))) :
    b*reference ≤ a*time := by
  have low := Nat.mul_le_mul_left a (ok.bound cut)
  rw [Nat.mul_add,← Nat.mul_assoc a gain,Nat.mul_comm a gain,Nat.mul_assoc] at low
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_right (Nat.le_trans room low)) pos

end Streak
end Accelerando
