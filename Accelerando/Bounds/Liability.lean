import Accelerando.Core.Gini
import Accelerando.Core.Dominance
import Accelerando.Bounds.Ambush

namespace Accelerando.Joint

/-- D pays the whole-input drain, E the excess over each key's
    exposure rank. No shared acquisition order or line price. -/
structure Liability {X K : Type} (p : Pool) (ks : List K) (fault : K → X)
    (time : X → Nat) (tag : K → Nat) (D E : Nat) : Prop where
  limit : ∀ x, time x*p.channels ≤ (ks.length+D)*p.latency
  hit : ∀ i ∈ ks, time (fault i)*p.channels ≤ (tag i+1+E)*p.latency
  bounded : ∀ i ∈ ks, tag i < ks.length
  injective : ∀ i ∈ ks, ∀ j ∈ ks, tag i = tag j → i = j

namespace Liability
variable {X K V A : Type} {p r : Pool} {s : Sluice} {ks : List K} {fault : K → X}
  {time : X → Nat} {tag : K → Nat} {D E : Nat} {x : X}
  {read : X → K → V} {answer : X → A}

def risk (ks : List K) (x : X) (fault : K → X) (v : Nat) (m : K → Nat) (clock : X → Nat) :=
  v*clock x + Accelerando.total ks m (clock ∘ fault)

def budget (ks : List K) (tag : K → Nat) (D E v : Nat) (m : K → Nat) :=
  v*(ks.length+D) + Accelerando.total ks m (fun i => min (ks.length+D) (tag i+1+E))

def floor (ks : List K) (v : Nat) (m : K → Nat) := v*ks.length + pairTax m ks

private theorem scaled (ks : List K) (m f : K → Nat) (u : Nat) :
    Accelerando.total ks m (fun i => f i*u) = Accelerando.total ks m f*u := by
  simp only [Nat.mul_comm _ u,total_mul]

variable (h : Liability p ks fault time tag D E) (bad : Ambush read answer x fault ks)
  (other : Acquisition s read answer)
include h bad

theorem dominates (rate : s.Rate p) :
    Dominates ks (fun i => time (fault i)*p.channels)
      (fun i => other.deadline (fault i)*p.channels) (E*p.latency) := by
  apply (bad.rankCost other rate).dominate bad.unique tag h.bounded h.injective
  intro i hi
  rw [← Nat.add_mul]
  exact h.hit i hi

theorem prior (rate : s.Rate r) (v : Nat) (m : K → Nat) :
    risk ks x fault v m time*p.channels ≤ budget ks tag D E v m*p.latency ∧
    floor ks v m*r.latency ≤ risk ks x fault v m other.deadline*r.channels := by
  have base := (bad.volumeCost other rate).1
  have misses := PairTax.price (bad.rankCost other rate) m
  rw [scaled ks m (fun j => other.deadline (fault j))] at misses
  constructor
  · rw [risk,budget,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc v (ks.length+D)]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (h.limit _)) ?_
    rw [← scaled,← scaled ks m (fun i => min (ks.length+D) (tag i+1+E))]
    refine demand_mono fun i hi => Nat.mul_le_mul_left _ ?_
    simp only [Function.comp_apply]
    rcases Nat.le_total (ks.length+D) (tag i+1+E) with le|le
    · rw [Nat.min_eq_left le]; exact h.limit _
    rw [Nat.min_eq_right le]; exact h.hit i hi
  rw [floor,risk,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc v (other.deadline x)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ base) misses

theorem insure (rate : s.Rate r) (v : Nat) (m : K → Nat) {a b : Nat}
    (room : a*(budget ks tag D E v m*p.latency)*r.channels ≤
      b*(floor ks v m*r.latency)*p.channels) :
    a*risk ks x fault v m time ≤ b*risk ks x fault v m other.deadline := by
  obtain ⟨hi,lo⟩ := h.prior bad other rate v m
  have le := Nat.le_trans (Nat.mul_le_mul_right r.channels (Nat.mul_le_mul_left a hi))
    (Nat.le_trans room (Nat.mul_le_mul_right p.channels (Nat.mul_le_mul_left b lo)))
  rw [← Nat.mul_assoc,← Nat.mul_assoc b,Nat.mul_right_comm _ r.channels p.channels] at le
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right le r.openLane) p.openLane

theorem excess (v : Nat) (m : K → Nat) :
    budget ks tag D E v m ≤ floor ks v m + v*D + demand m ks*E + disparity m ks := by
  have cap : Accelerando.total ks m (fun i => min (ks.length+D) (tag i+1+E)) ≤
      Accelerando.total ks m (fun i => tag i+1) + demand m ks*E := by
    have eq : Accelerando.total ks m (fun _ => E) = demand m ks*E := by
      simp only [Accelerando.total,Nat.mul_comm _ E,demand_mul]
    rw [← eq,← total_add]
    exact demand_mono fun _ _ => Nat.mul_le_mul_left _ (Nat.min_le_right ..)
  have := PairTax.regret m bad.unique h.bounded h.injective
  rw [budget,floor,Nat.mul_add v]
  omega

theorem basin (rate : s.Rate p) (v : Nat) (m : K → Nat)
    (room : 20*(v*D + demand m ks*E) + 21*disparity m ks ≤
      2*(v*ks.length) + (ks.length+1)*demand m ks) :
    10*risk ks x fault v m time ≤ 11*risk ks x fault v m other.deadline := by
  apply h.insure bad other rate
  apply Nat.mul_le_mul_right
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  have le := h.excess bad v m
  rw [← PairTax.gini] at room
  unfold floor at *
  omega

omit h bad in
private theorem even (m : Nat) (xs : List K) : disparity (fun _ => m) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [disparity,ih]
    simp [demand,List.map_const',List.sum_replicate_nat]

theorem uniform (rate : s.Rate p) (v m : Nat)
    (base : 10*D ≤ ks.length) (long : 20*E ≤ ks.length+1) :
    10*(v*time x+m*demand (time ∘ fault) ks) ≤
      11*(v*other.deadline x+m*demand (other.deadline ∘ fault) ks) := by
  have bounds : 20*(v*D + demand (fun _ => m) ks*E) + 21*disparity (fun _ => m) ks ≤
      2*(v*ks.length) + (ks.length+1)*demand (fun _ => m) ks := by
    rw [even,Nat.mul_zero,Nat.add_zero,Nat.mul_add]
    apply Nat.add_le_add
    · have := Nat.mul_le_mul_left v base
      rw [Nat.mul_left_comm] at this
      omega
    rw [Nat.mul_comm (ks.length+1),Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ long
  simpa only [risk,Accelerando.total,demand_mul] using h.basin bad other rate v (fun _ => m) bounds

end Liability
end Accelerando.Joint
