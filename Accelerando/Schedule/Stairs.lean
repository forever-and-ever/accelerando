import Accelerando.Schedule.Concurrency

namespace Accelerando.Joint.Pool

structure Service (p : Pool) (r : Nat → Nat) (n d : Nat) (f : Nat → p.Fill) : Prop where
  windows : p.Fits (· < n) f d
  released : ∀ i, i < n → r i ≤ (f i).start

def Cuts (p : Pool) (r : Nat → Nat) (n d : Nat) :=
  ∀ i, i < n → n-i ≤ (d-r i)/p.latency*p.channels

/-- Greedy in release order: no unrolling and no known horizon. -/
def send (p : Pool) (r : Nat → Nat) (i : Nat) : Nat :=
  if p.channels ≤ i then max (r i) (send p r (i-p.channels) + p.latency) else r i
termination_by i
decreasing_by have := p.openLane; omega

def fifo (p : Pool) (r : Nat → Nat) (i : Nat) : p.Fill :=
  ⟨⟨i%p.channels,Nat.mod_lt _ p.openLane⟩,p.send r i⟩

variable {p : Pool} {r r' : Nat → Nat} {n d : Nat} {f : Nat → p.Fill}

theorem Service.cuts (h : p.Service r n d f) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    p.Cuts r n d := by
  intro i _
  refine h.windows.blocks (Census.Code.index (n-i)) (fun j => i+j.val) ?_ ?_
  · intro x
    have hi := x.isLt
    exact ⟨by omega,Nat.le_trans (sorted i (i+x.val) (by omega))
      (h.released _ (by omega))⟩
  exact fun x y eq => Fin.ext (Nat.add_left_cancel eq)

theorem send_causal {i : Nat} (p : Pool) (agree : ∀ j, j ≤ i → r j = r' j) :
    p.send r i = p.send r' i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [send,send.eq_def p r',agree i (Nat.le_refl _)]
    split
    · have := p.openLane
      rw [ih (i-p.channels) (by omega) (fun _ h => agree _ (by omega))]
    rfl

private theorem sendAfter {i j : Nat} (earlier : i < j)
    (share : i%p.channels = j%p.channels) :
    p.send r i+p.latency ≤ p.send r j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have far := pitch share earlier
    rw [send.eq_def p r j,if_pos (by omega)]
    apply Nat.le_trans _ (Nat.le_max_right ..)
    by_cases h : i = j-p.channels
    · rw [h]; exact Nat.le_refl _
    have rem : i%p.channels = (j-p.channels)%p.channels := by
      rw [share,← Nat.add_mod_right (j-p.channels),Nat.sub_add_cancel (by omega)]
    have := p.openLane
    exact Nat.le_trans (ih _ (by omega) (by omega) rem) (Nat.le_add_right ..)

private theorem Cuts.stair (h : p.Cuts r n d) (i k : Nat) (fit : i+k*p.channels < n) :
    r i + (k+1)*p.latency ≤ d := by
  have long : k < (d-r i)/p.latency := by
    apply Nat.lt_of_not_ge
    intro bad
    have := Nat.mul_le_mul_right p.channels bad
    have := h i (by omega)
    omega
  have enough := (Nat.le_div_iff_mul_le p.delayed).mp long
  rw [Nat.succ_mul] at enough ⊢
  have := p.delayed
  omega

private theorem Cuts.endBy (h : p.Cuts r n d) (i : Nat) (k : Nat) (fit : i+k*p.channels < n) :
    p.send r i + (k+1)*p.latency ≤ d := by
  induction i using Nat.strongRecOn generalizing k with
  | ind i ih =>
    have now := h.stair i k fit
    rw [send]
    split
    · have := p.openLane
      have prev := ih (i-p.channels) (by omega) (k+1)
        (by rw [Nat.succ_mul]; omega)
      rw [Nat.succ_mul (k+1)] at prev
      omega
    exact now

theorem Cuts.sufficient (h : p.Cuts r n d) : p.Service r n d (p.fifo r) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    simpa [fifo,Fill.ready] using h.endBy i 0 (by simpa using hi)
  · intro i j _ _ same le ne
    have eq : i%p.channels = j%p.channels := congrArg Fin.val same
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · exact sendAfter lt eq
    have rev := sendAfter (r:=r) gt eq.symm
    change p.send r i ≤ p.send r j at le
    have := p.delayed
    omega
  intro i _
  change r i ≤ p.send r i
  rw [send]; split <;> omega

theorem staircase (p : Pool) (n d : Nat) (sorted : ∀ i j, i ≤ j → r i ≤ r j) :
    (∃ f, p.Service r n d f) ↔ p.Cuts r n d :=
  ⟨fun ⟨_,h⟩ => h.cuts sorted,fun h => ⟨_,h.sufficient⟩⟩

theorem simultaneous (p : Pool) (n d : Nat) :
    (∃ f, p.Service (fun _ => 0) n d f) ↔ (n+p.channels-1)/p.channels*p.latency ≤ d := by
  rw [staircase p n d (fun _ _ _ => Nat.le_refl 0),← Nat.le_div_iff_mul_le p.delayed,
      ← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul p.openLane,Nat.succ_mul]
  have := p.openLane
  constructor
  · intro h
    by_cases zero : n = 0
    · omega
    have ok := h 0 (by omega)
    simp only [Nat.sub_zero] at ok
    omega
  intro fit i _
  simp only [Nat.sub_zero]
  omega

end Accelerando.Joint.Pool
