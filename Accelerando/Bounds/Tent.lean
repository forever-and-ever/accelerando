import Accelerando.Bounds.Recovery

namespace Accelerando.Afterglow
variable {H K i j p q m : Nat}

/-- Run two counters on the same letters. Until the first reset
    they may both be cold; thereafter only the tail can differ. -/
def Match (H K i j : Nat) := i ≤ H ∧ j = i-(H-K)

def tent (H K i j : Nat) := (i-j)*(2*K+1) - j*(2*(H-K))

theorem straight (h : K ≤ H) (s : Match H K i j) (b : Bool) :
    Match H K (next H i b) (next K j b) := by
  cases b <;> simp [Match,next] at * <;> omega

/-- Credit builds as the counters agree, peaking when the shorter
    one hits zero. Then the gap in the rates consumes it exactly. -/
theorem tension (h : K ≤ H) :
    (meter H).Simulation (meter K) (H+K+1) (2*H+1) (Match H K) (tent H K) where
  preserves := fun _ _ same => straight h same
  drift := by
    intro i j same b
    obtain ⟨cap,over⟩ := same
    have base : (H-K)*(2*K+1) = K*(2*(H-K)) + (H-K) := by
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (H-K) (2*K),Nat.mul_comm 2 K,Nat.mul_assoc K]
    cases b
    · change tick i false*(H+K+1) + tent H K (i-1) (j-1) ≤
        tick j false*(2*H+1) + tent H K i j
      by_cases z : i = 0
      · have := show j = 0 by omega
        simp [tick,z,this,tent];omega
      by_cases c : j = 0
      · simp only [c,tick,Bool.false_or,beq_iff_eq,if_neg z,if_true,tent,Nat.sub_zero,
          Nat.zero_sub,Nat.zero_mul]
        have := Nat.succ_mul (i-1) (2*K+1)
        rw [show (i-1).succ = i by omega] at this
        omega
      have u := Nat.succ_mul (j-1) (2*(H-K))
      rw [show (j-1).succ = j by omega] at u
      have enough := Nat.mul_le_mul_right (2*(H-K)) (show j ≤ K by omega)
      simp only [tick,Bool.false_or,beq_iff_eq,if_neg z,if_neg c,tent,
        show i-1-(j-1) = H-K by omega,show i-j = H-K by omega]
      omega
    change 1*(H+K+1) + tent H K H K ≤ 1*(2*H+1) + tent H K i j
    have : tent H K H K = H-K := by unfold tent;omega
    omega

theorem smaller (h : K ≤ H) :
    (meter K).Simulation (meter H) 1 1 (fun j i => Match H K i j) (fun _ _ => 0) where
  preserves := fun _ _ same => straight h same
  drift := by
    intro j i same b
    obtain ⟨_,l⟩ := same
    change tick j b*1+0 ≤ tick i b*1+0
    cases b <;> simp [tick]
    split <;> split <;> omega

theorem together (h : K ≤ H) (w : List Bool) :
    price K w ≤ price H w ∧ price H w*(H+K+1) ≤ price K w*(2*H+1) := by
  have large := tension h
  have same : Match H K (lag H w) (lag K w) :=
    (large.valid (show Match H K 0 0 by simp [Match]) w).1
  refine ⟨?_,large.stationary same w (stable ..) (stable ..)⟩
  simpa [price] using (smaller h).stationary same w (stable ..) (stable ..)

theorem entry (K : Nat) (w : List Bool) :
    (meter K).cost 0 w ≤ price K w ∧ price K w ≤ (meter K).cost 0 w + K := by
  have shift (j : Nat) :
      (meter K).cost 0 w ≤ (meter K).cost j w ∧
      (meter K).cost j w ≤ (meter K).cost 0 w + j := by
    induction w generalizing j with
    | nil => simp [Accountant.cost]
    | cons b w ih =>
      cases b
      · change 1+(meter K).cost 0 w ≤ tick j false + (meter K).cost (j-1) w ∧
          tick j false + (meter K).cost (j-1) w ≤ 1+(meter K).cost 0 w + j
        have := ih (j-1)
        simp only [tick,Bool.false_or,beq_iff_eq]
        split <;> omega
      exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  have z := shift (lag K w)
  unfold price
  have := bound K w;omega

def watch (lt : K < m) (p : Nat) : Accountant Bool (Fin m) where
  next i b := ⟨next K i.val b,by have := i.isLt;unfold next;split <;> omega⟩
  fee i b := tick i.val b*p

theorem run (lt : K < m) (p : Nat) (i : Fin m) (w : List Bool) :
    (watch lt p).cost i w = (meter K).cost i.val w*p := by
  induction w generalizing i with
  | nil => simp [Accountant.cost]
  | cons b w ih =>
    rw [Accountant.cost,Accountant.cost,ih,Nat.add_mul]
    rfl

theorem sufficient (den : 0 < q) (lt : K < m) (small : K ≤ H)
    (room : (2*H+1)*(q*q) ≤ (H+K+1)*(p*p)) :
    (watch lt p).Accurate (price H) ⟨0,by omega⟩ p q := by
  refine ⟨q,K*(p*p),den,?_⟩
  intro w
  rw [run]
  obtain ⟨a,b⟩ := entry K w
  obtain ⟨l,r⟩ := together small w
  change (meter K).cost 0 w*p*q ≤ _ ∧ _ ≤ (meter K).cost 0 w*p*p + _
  constructor
  · rw [Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans a l)) (Nat.le_add_right ..)
  have comp := Nat.mul_le_mul_right (q*q) r
  have cover := Nat.mul_le_mul_left (price K w) room
  rw [← Nat.mul_assoc (price K w) (2*H+1),← Nat.mul_assoc (price K w) (H+K+1),
    Nat.mul_right_comm (price K w) (H+K+1)] at cover
  rw [Nat.mul_right_comm (price H w)] at comp
  have eq := Nat.le_of_mul_le_mul_right (Nat.le_trans comp cover) (Nat.succ_pos _)
  have := Nat.mul_le_mul_right (p*p) b
  rw [Nat.add_mul] at this
  rw [Nat.mul_assoc]
  omega

/-- The exact state–precision frontier, including bounded endpoint
    effects and arbitrary integer prices in a rational currency. -/
theorem spectrum (den : 0 < q) (factor : q ≤ p) (live : 0 < m) :
    (∃ (a : Accountant Bool (Fin m)) (s : Fin m), a.Accurate (price H) s p q) ↔
      (2*H+1)*(q*q) ≤ (H+m)*(p*p) := by
  constructor
  · exact fun ⟨_,_,h⟩ => states h
  intro cap
  let k := min H (m-1)
  have room : (2*H+1)*(q*q) ≤ (H+k+1)*(p*p) := by
    by_cases hit : H ≤ m-1
    · rw [show H+k+1 = 2*H+1 by unfold k; omega]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul factor factor)
    rw [show H+k+1 = H+m by unfold k;omega]
    exact cap
  exact ⟨_,_,sufficient den (by unfold k;omega : k < m) (Nat.min_le_left ..) room⟩

end Accelerando.Afterglow
