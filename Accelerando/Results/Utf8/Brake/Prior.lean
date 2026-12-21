import Accelerando.Core.PairTax
import Accelerando.Results.Utf8.Brake.Exposure

namespace Accelerando.Utf8.Brake
open Joint
open Dual (gear hidden)

variable {s a : Sluice} {p r : Pool} {b q : Nat}
  {x : Fresh.Data} {fault : Nat → Fresh.Data}

theorem ceiling (rate : (gear.guard s).Rate p) (big : 512 ≤ q) (x : Fresh.Data) :
    cost s b q x * p.channels ≤ (q+52)*p.latency :=
  Nat.le_trans (response rate _ x)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (size big (bound _ _ big)).2.2.2 _))

def budget (q n : Nat) (mass : Nat → Nat) :=
  n*(q+52) + total (List.range q) mass (fun j => min (q+52) (exposure q j+113))

def floor (q n : Nat) (mass : Nat → Nat) := n*q + pairTax mass (List.range q)

def risk (x : Fresh.Data) (fault : Nat → Fresh.Data) (q n : Nat) (mass : Nat → Nat)
    (f : Fresh.Data → Nat) := n*f x + total (List.range q) mass (f ∘ fault)

private theorem convert (ks : List Nat) (m f : Nat → Nat) (u : Nat) :
    total ks m (fun j => f j*u) = total ks m f*u := by
  simp only [Nat.mul_comm _ u,total_mul]

/-- Price a prior once. The right-hand side does not depend on
    which legal order the competitor will choose. -/
theorem prior (cover : (gear.guard s).Rate p) (rival : a.Rate r)
    (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1)
    (bad : hidden b q x fault) (other : Dual.Test a b q) (n : Nat) (mass : Nat → Nat) :
    risk x fault q n mass (cost s b q)*p.channels ≤ budget q n mass*p.latency ∧
    floor q n mass*r.latency ≤ risk x fault q n mass other.deadline*r.channels := by
  obtain ⟨base,_⟩ := bad.volumeCost other rival
  rw [List.length_range] at base
  have misses := PairTax.price (bad.rankCost other rival) mass
  rw [convert (List.range q) mass (fun j => other.deadline (fault j))] at misses
  constructor
  · rw [risk,budget,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc n (q+52)]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (ceiling cover big _)) ?_
    rw [← convert,← convert (List.range q) _ (fun j => min (q+52) (exposure q j+113))]
    refine demand_mono fun j hj => Nat.mul_le_mul_left _ ?_
    have limit := exposureBound big (List.mem_range.mp hj) yes
      (bad.localize j hj) (bad.changes j hj)
    exact Nat.le_trans (response cover b (fault j)) (Nat.mul_le_mul_right _
      (Nat.le_min.mpr ⟨Nat.add_le_add_right (size big (bound _ _ big)).2.2.2 _,by omega⟩))
  rw [floor,risk,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc n (other.deadline x)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ base) misses

theorem insured (cover : (gear.guard s).Rate p) (rival : a.Rate r)
    (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1)
    (bad : hidden b q x fault) (other : Dual.Test a b q) (n : Nat) (mass : Nat → Nat)
    (room : 10*(budget q n mass*p.latency)*r.channels ≤ 11*(floor q n mass*r.latency)*p.channels) :
    10*risk x fault q n mass (cost s b q) ≤ 11*risk x fault q n mass other.deadline := by
  obtain ⟨hi,lo⟩ := prior cover rival big yes bad other n mass
  have le := Nat.le_trans (Nat.mul_le_mul_right r.channels (Nat.mul_le_mul_left 10 hi))
    (Nat.le_trans room (Nat.mul_le_mul_right p.channels (Nat.mul_le_mul_left 11 lo)))
  rw [← Nat.mul_assoc,← Nat.mul_assoc 11,Nat.mul_right_comm _ r.channels p.channels] at le
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right le r.openLane) p.openLane

private theorem scaled (f : Nat → Nat) (q c : Nat) :
    demand (fun j => f j*c) (List.range q) = demand f (List.range q)*c := by
  simp only [Nat.mul_comm _ c,demand_mul]

theorem uniformRisk (rate : s.Rate p) (cover : (gear.guard s).Rate p)
    (long : 2240 ≤ q) (yes : answer (b*64) (q*64) x = 1)
    (bad : hidden b q x fault) (other : Dual.Test s b q) (n m : Nat) :
    10*(n*cost s b q x+m*demand (cost s b q ∘ fault) (List.range q)) ≤
      11*(n*other.deadline x+m*demand (other.deadline ∘ fault) (List.range q)) := by
  have big : 512 ≤ q := by omega
  obtain ⟨base,errors⟩ := bad.volumeCost other rate
  rw [List.length_range] at base errors
  have clean := ceiling (b:=b) cover big x
  have shift := (profile rate cover big yes bad other).mean
  rw [List.length_range,scaled (fun j => cost s b q (fault j)),scaled (fun j => other.deadline (fault j))] at shift
  have valid : 10*cost s b q x ≤ 11*other.deadline x := by
    apply Nat.le_of_mul_le_mul_right _ p.openLane
    rw [Nat.mul_assoc,Nat.mul_assoc 11]
    have := Nat.mul_le_mul_right p.latency long
    rw [Nat.add_mul] at clean
    omega
  have faults : 10*demand (cost s b q ∘ fault) (List.range q) ≤
      11*demand (other.deadline ∘ fault) (List.range q) := by
    apply Nat.le_of_mul_le_mul_right _ p.openLane
    rw [Nat.mul_assoc,Nat.mul_assoc 11]
    have room := Nat.mul_le_mul_right p.latency (Nat.mul_le_mul_left q long)
    rw [Nat.mul_succ,Nat.add_mul,Nat.mul_assoc 2] at errors
    rw [← Nat.mul_assoc q, Nat.mul_comm q 112, Nat.mul_assoc 112] at shift
    rw [Nat.mul_comm q 2240,Nat.mul_assoc] at room
    simp only [Function.comp_def] at errors ⊢
    omega
  simp only [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 10 n,Nat.mul_comm 10 m,
    Nat.mul_comm 11 n,Nat.mul_comm 11 m]
  simp only [Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left n valid) (Nat.mul_le_mul_left m faults)

end Accelerando.Utf8.Brake
