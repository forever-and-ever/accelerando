import Accelerando.Results.Utf8.Brake.Exposure

namespace Accelerando.Utf8.Brake.Offline
open Joint
open Dual (hidden)

variable (z : Pitch) {s a : Sluice} {p r : Pool} {b q : Nat}
  {x : Fresh.Data} {fault : Nat → Fresh.Data}

theorem ceiling (rate : (z.gear.guard s).Rate p) (big : 512 ≤ q) (x : Fresh.Data) :
    cost z s b q x * p.channels ≤ (q+z.drain)*p.latency :=
  Nat.le_trans (response z rate _ x)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (size z big (bound _ _ big)).2.2.2 _))

def budget (q n : Nat) (mass : Nat → Nat) :=
  Liability.budget (List.range q) (exposure q) z.drain (z.drain+60) n mass

def floor (q n : Nat) (mass : Nat → Nat) := Liability.floor (List.range q) n mass

def risk (x : Fresh.Data) (fault : Nat → Fresh.Data) (q n : Nat) (mass : Nat → Nat) :=
  Liability.risk (List.range q) x fault n mass

/-- Price a prior once. The right-hand side does not depend on
    which legal order the competitor will choose. -/
theorem prior (cover : (z.gear.guard s).Rate p) (rival : a.Rate r)
    (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1)
    (bad : hidden b q x fault) (other : Dual.Test a b q) (n : Nat) (mass : Nat → Nat) :
    risk x fault q n mass (cost z s b q)*p.channels ≤ budget z q n mass*p.latency ∧
    floor q n mass*r.latency ≤ risk x fault q n mass other.deadline*r.channels := by
  exact (liable z cover big yes bad).prior bad other rival n mass

theorem insured (cover : (z.gear.guard s).Rate p) (rival : a.Rate r)
    (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1)
    (bad : hidden b q x fault) (other : Dual.Test a b q) (n : Nat) (mass : Nat → Nat)
    (room : 10*(budget z q n mass*p.latency)*r.channels ≤ 11*(floor q n mass*r.latency)*p.channels) :
    10*risk x fault q n mass (cost z s b q) ≤ 11*risk x fault q n mass other.deadline := by
  exact (liable z cover big yes bad).insure bad other rival n mass room

theorem uniformRisk (rate : s.Rate p) (cover : (z.gear.guard s).Rate p)
    (long : 20*(z.drain+60) ≤ q) (yes : answer (b*64) (q*64) x = 1)
    (bad : hidden b q x fault) (other : Dual.Test s b q) (n m : Nat) :
    10*(n*cost z s b q x+m*demand (cost z s b q ∘ fault) (List.range q)) ≤
      11*(n*other.deadline x+m*demand (other.deadline ∘ fault) (List.range q)) := by
  apply (liable z cover (by omega) yes bad).uniform bad other rate
  all_goals rw [List.length_range]; omega

end Accelerando.Utf8.Brake.Offline
