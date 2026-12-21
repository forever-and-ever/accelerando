import Accelerando.Bounds.CircuitMean
import Accelerando.Schedule.Refill

namespace Accelerando.Joint.Cadence
variable {c : Cadence} {m r T k h a d : Nat}

/-- The monitor is allowed to see the future. Even so, only its
    number of colours matters for the precision it can attain. -/
def Monitored (c : Cadence) (m a d : Nat) :=
  ∃ colour : Nat → Fin m, ∃ φ : Fin m → Nat, ∀ t,
    (c.live t).toNat*d + φ (colour (t+1)) ≤ a + φ (colour t)

structure Balanced (c : Cadence) (r T : Nat) : Prop where
  positive : 0 < T
  fills : ∀ t, t*r ≤ c.count t*T
  cap : ∀ i j, i ≤ j → (c.count j-c.count i)*T < (j-i)*r+T

/-- A denominator-limited rational lies in the closed interval. -/
def Bridge (m r T a d : Nat) :=
  ∃ h k, 0 < k ∧ k ≤ m ∧ k*r ≤ h*T ∧ h*d ≤ k*a

theorem Monitored.necessary (f : Monitored c m a d) (fills : ∀ t, t*r ≤ c.count t*T) :
    Bridge m r T a d := by
  obtain ⟨colour,φ,pay⟩ := f
  let stream : Move Nat := fun t s w n => s = t+1 ∧ w = (c.live t).toNat ∧ n = 1
  let g := stream.see colour
  have tick : ∀ ⦃x y w n⦄, g x y w n → n = 1 ∧ w ≤ 1 := by
    rintro _ _ _ _ ⟨t,_,rfl,rfl,rfl,rfl,rfl⟩
    cases c.live t <;> decide
  have stable : Move.Funds (g.price d a) φ := by
    rintro _ _ _ _ ⟨_,_,⟨t,_,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
    rw [Nat.one_mul]
    exact pay t
  have run (n) : stream.Path 0 n (c.count n) n := by
    induction n with
    | zero => exact .empty _
    | succ n ih =>
      have one : stream.Path n (n+1) (c.live n).toNat 1 :=
        .step ⟨rfl,rfl,rfl⟩ (.empty _)
      rw [c.unit]
      exact ih.link one
  obtain ⟨x,h,k,period,pos,small,lo⟩ :=
    Move.circuitMean (T:=T) (r:=r) tick fun b =>
      ⟨_,_,_,_,(run (b+1)).see colour,Nat.lt_succ_self b,fills _⟩
  have := stable.path (period.price d a)
  exact ⟨h,k,pos,small,lo,by omega⟩

/-- A streaming, single-counter construction. -/
def debt (c : Cadence) (h k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => debt c h k t + (c.live t).toNat*k - h

theorem suffix (c : Cadence) (h k t : Nat) :
    ∃ i, i ≤ t ∧ c.debt h k t + c.count i*k + (t-i)*h = c.count t*k := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,by simp [debt]⟩
  | succ t ih =>
    obtain ⟨i,le,p⟩ := ih
    by_cases hit : h ≤ c.debt h k t + (c.live t).toNat*k
    · refine ⟨i,by omega,?_⟩
      rw [debt,c.unit,Nat.add_mul,show t+1-i = (t-i)+1 by omega,Nat.succ_mul]
      omega
    exact ⟨t+1,Nat.le_refl _,by rw [debt,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hit)];simp⟩

theorem Balanced.bounded (b : c.Balanced r T) (pos : 0 < k) (lo : k*r ≤ h*T) (t) :
    c.debt h k t < k := by
  obtain ⟨i,le,eq⟩ := c.suffix h k t
  have x := Nat.mul_lt_mul_of_pos_right (b.cap i t le) pos
  rw [Nat.add_mul,Nat.mul_right_comm,Nat.sub_mul,Nat.mul_assoc (t-i) r k,
    Nat.mul_comm r k,Nat.mul_comm T k] at x
  have y := Nat.mul_le_mul_left (t-i) lo
  rw [← Nat.mul_assoc (t-i) h T] at y
  have ok : c.count t*k*T < (c.count i*k + (t-i)*h + k)*T := by
    rw [Nat.sub_mul] at x
    rw [Nat.add_mul,Nat.add_mul]
    omega
  have := Nat.lt_of_mul_lt_mul_right ok
  omega

private theorem scale {u x y : Nat} (pos : 0 < k) (hi : h*d ≤ k*a)
    (paid : u*k+y ≤ h+x) : u*d + y*d/k ≤ a + x*d/k := by
  have b := Nat.mul_le_mul_right d paid
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_right_comm] at b
  have l : k*(u*d) + y*d ≤ k*a + x*d := by rw [Nat.mul_comm k];omega
  have less : (k*(u*d)+y*d)/k ≤ (k*a+x*d)/k := Nat.div_le_div_right l
  rw [Nat.mul_add_div pos,Nat.mul_add_div pos] at less
  exact less

theorem Balanced.sufficient (b : c.Balanced r T) (f : Bridge m r T a d) :
    c.Monitored m a d := by
  obtain ⟨h,k,pos,le,lo,hi⟩ := f
  have bound := b.bounded pos lo
  refine ⟨fun t => ⟨c.debt h k t,Nat.lt_of_lt_of_le (bound t) le⟩,
    fun i => (k-1-i.val)*d/k,?_⟩
  intro t
  apply scale pos hi
  dsimp only
  have := bound t
  have next := bound (t+1)
  rw [debt] at next ⊢
  omega

theorem Balanced.spectrum (b : c.Balanced r T) :
    c.Monitored m a d ↔ Bridge m r T a d :=
  ⟨fun f => f.necessary b.fills,b.sufficient⟩

/-- For a stream with one rest per lap, saving *any* slack requires
    as many colours as certifying the exact rate. -/
theorem Balanced.cliff (b : c.Balanced r T) (p : Nat) (lap : (p+1)*r = p*T) :
    c.Monitored m a d ↔ 0 < m ∧ (d ≤ a ∨ p+1 ≤ m ∧ p*d ≤ (p+1)*a) := by
  have unit : r ≤ T := by
    have := Nat.mul_le_mul_right T (Nat.le_succ p)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_of_eq lap) this) (Nat.succ_pos _)
  rw [b.spectrum]
  constructor
  · rintro ⟨h,k,z,cap,l,u⟩
    have cross : k*p ≤ h*(p+1) := by
      have f := Nat.mul_le_mul_right (p+1) l
      rw [Nat.mul_assoc k,Nat.mul_comm r,lap,← Nat.mul_assoc,Nat.mul_right_comm h] at f
      exact Nat.le_of_mul_le_mul_right f b.positive
    refine ⟨by omega,?_⟩
    by_cases all : k ≤ h
    · exact .inl (Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right d all) u) z)
    have less := Nat.mul_le_mul_right p (Nat.lt_of_not_ge all)
    rw [Nat.succ_mul] at less
    have rate := Nat.mul_le_mul_right d cross
    have endRate := Nat.mul_le_mul_right (p+1) u
    rw [Nat.mul_right_comm h,Nat.mul_assoc k] at rate
    rw [Nat.mul_assoc k,Nat.mul_comm a (p+1)] at endRate
    rw [Nat.mul_succ] at cross
    exact .inr ⟨by omega,Nat.le_of_mul_le_mul_left (Nat.le_trans rate endRate) z⟩
  rintro ⟨z,y|⟨cap,y⟩⟩
  · exact ⟨1,1,by decide,z,by simpa,by simpa⟩
  exact ⟨p,p+1,Nat.succ_pos _,cap,Nat.le_of_eq lap,y⟩

theorem quantized (lo : 0 < r) (hi : r ≤ T) :
    (Refill.constant lo hi).pulses.Balanced r T where
  positive := Nat.lt_of_lt_of_le lo hi
  fills t := ((Refill.constant lo hi).rounding t).1
  cap i j le := by
    rw [Nat.sub_mul j i r]
    exact (Refill.constant lo hi).interval le

end Accelerando.Joint.Cadence
