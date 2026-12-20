import Accelerando.Bounds.Stake
import Accelerando.Models.V3.Ladder

namespace Accelerando.V3.Anvil
open Mass Spur

/-- Two steps in row prices, with a discount for any row returned
    by a wide instruction in the first wave. -/
structure Curve where
  waves : Nat
  first : Nat
  more : Nat
  cap : Nat

namespace Curve

variable {n k r time : Nat} {x : Table n} {j : Fin 8} {p : Scalar.Port} {i : Fin n}

def raw (c : Curve) (x : Table n) (j : Fin 8) : Weight n :=
  fun i => c.first * missing (x.first j c.waves) i +
    c.more * missing (x.first j (c.waves+1)) i

def row (c : Curve) (x : Table n) (j : Fin 8) : Weight n :=
  fun i => if i ∈ x.lanes j then min (c.raw x j i) c.cap else c.raw x j i

def scalar (c : Curve) (t : Nat) :=
  if t < c.waves+4 then 0 else if t = c.waves+4 then c.first else c.first+c.more

def charge (c : Curve) (t : Nat) :=
  max (c.scalar t) (if t < 8 then 0 else if t = 8 then 2*c.cap else 2*(c.first+c.more))

def floor (c : Curve) (n k q : Nat) :=
  c.first * (n-(c.waves*k-q)) + c.more * (n-((c.waves+1)*k-q)) -
    2*q*(c.first+c.more-c.cap)

theorem price (c : Curve) (x : Table n) (j : Fin 8) (i : Fin n) :
    c.row x j i ≤ c.raw x j i ∧ c.raw x j i ≤ c.first+c.more := by
  constructor
  · unfold row; split <;> omega
  unfold raw missing
  split <;> split <;> simp

theorem billed (c : Curve) (live : Issued x r k) (hit : i ∈ x.visible j p)
    (early : x.reply p ≤ time) (narrow : x.form p.1 ≠ .wide) :
    c.row x j i ≤ c.scalar time := by
  have cost := c.price x j i
  rw [scalar]
  split
  · next low =>
    have l := Table.arrived (ticks := c.waves) live narrow (p := p) (by omega) hit
    have h := Table.arrived (ticks := c.waves+1) live narrow (p := p) (by omega) hit
    rw [raw,missing,if_pos l,missing,if_pos h] at cost
    omega
  split
  · next atWave =>
    have h := Table.arrived (ticks := c.waves+1) live narrow (p := p) (by omega) hit
    simp only [raw,missing,if_pos h,Nat.mul_zero,Nat.add_zero] at cost
    split at cost <;> omega
  exact Nat.le_trans cost.1 cost.2

theorem quoted (c : Curve) (live : Issued x r k) (j : Fin 8) (early : x.reply p ≤ time) :
    packet (c.row x j) (x.visible j) p ≤ c.charge time := by
  by_cases wide : x.form p.1 = .wide
  · refine Nat.le_trans ?_ (Nat.le_max_right _ _)
    have := Table.large wide
    rw [if_neg (by omega)]
    split
    · next first =>
      apply Table.packet_le (x.counted j p)
      intro i hit
      rw [row,if_pos (Table.giant live wide (by omega) hit)]
      exact Nat.min_le_right _ _
    apply Table.packet_le (x.counted j p)
    intro i _
    have cost := c.price x j i
    exact Nat.le_trans cost.1 cost.2
  exact Nat.le_trans (Table.alone_le wide (fun _ hit => c.billed live hit early wide))
    (Nat.le_max_left _ _)

theorem volume (c : Curve) (live : Issued x r k) (pos : 0 < c.waves) (j : Fin 8) :
    c.floor n k x.early.length ≤ total (c.row x j) := by
  let loss := c.first+c.more-c.cap
  have charged : total (c.raw x j) ≤ total (c.row x j) + bill (fun _ => loss) (· ∈ x.lanes j) := by
    rw [bill,← add]
    apply mono
    intro i
    have := (c.price x j i).2
    unfold row loss
    by_cases lane : i ∈ x.lanes j
    · simp only [if_pos lane]; omega
    simp [lane]
  have billable : bill (fun _ => loss) (· ∈ x.lanes j) ≤ 2*x.early.length*loss :=
    Nat.le_trans (list_bound (x.lanes j) (fun _ h => h) (fun _ _ => Nat.le_refl _))
      (Nat.mul_le_mul_right _ (x.lane_count j))
  have low (ticks) (active : 0 < ticks) :
      n-(ticks*k-x.early.length) ≤ total (missing (x.first j ticks)) := by
    have := live.bound j active
    exact Nat.le_trans (by omega) (missing_bound _)
  unfold raw at charged
  rw [Mass.add,scale,scale] at charged
  exact Nat.sub_le_iff_le_add.mpr (Nat.le_trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (low c.waves pos)) (Nat.mul_le_mul_left _ (low (c.waves+1) (by omega))))
    (Nat.le_trans charged (Nat.add_le_add_left billable _)))

/-- A finite obligation independent of the trace. -/
def accepts (c : Curve) (s d fee : Nat) :=
  fee ≤ 2^s ∧ d ≤ s+5 ∧ s ≤ d ∧ c.charge s = 0 ∧
  ∀ t : Fin (d+1), s ≤ t.val →
    fee+c.charge t.val+(if s+4 < t.val then 2^(s+1)*2 else 0) ≤ 2^t.val

instance (c : Curve) (s d fee : Nat) : Decidable (c.accepts s d fee) := by
  unfold accepts; infer_instance

theorem sound {V S A : Type} {c : Curve} {s d fee : Nat}
    (live : Issued x r k) (valid : c.accepts s d fee) (j : Fin 8) :
    Stake (c := 8) (S := S) (V := V) (A := A) s d fee x.reply (x.visible j) (c.row x j) := by
  obtain ⟨base,last,_,free,fits⟩ := valid
  refine Stake.build base (fun p early i hit => ?_) (fun t low high p early => ?_) last
  · have cost := Nat.le_trans (Spur.contains (w := c.row x j) (seen := x.visible j) hit)
      (c.quoted live j early)
    exact Nat.eq_zero_of_le_zero (free ▸ cost)
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (c.quoted live j early) _) _)
    (fits ⟨t,by omega⟩ low)

end Curve
end Accelerando.V3.Anvil
