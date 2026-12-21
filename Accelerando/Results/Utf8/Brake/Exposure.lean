import Accelerando.Core.Dominance
import Accelerando.Results.Utf8.Brake.Optimum

namespace Accelerando.Utf8.Brake
open Joint Stencil
open Dual (fork pairs surveyed)

def exposure (q j : Nat) :=
  if j < fork q then 2*j else if j < 2*fork q then 2*(j-fork q)+1 else j

variable {b i j q : Nat} {x y : Fresh.Data}

theorem below (big : 512 ≤ q) (lt : j < q) : exposure q j < q := by
  have := Dual.split big
  unfold exposure; (repeat' split) <;> omega

theorem distinct (same : exposure q i = exposure q j) : i = j := by
  unfold exposure at same; (repeat' split at same) <;> omega

private theorem repair (yes : Valid (block (q*64) (offset b x))) (short : j+1 < q)
    (agree : ∀ k, k ≠ j → sector 64 x (b+k) = sector 64 y (b+k))
    (around : ∀ r, 64*j ≤ r → r < 64*(j+1)+3 → good (offset b y) r) :
    Valid (block (q*64) (offset b y)) := by
  obtain ⟨ok,endAt⟩ := (boundary ..).mp yes
  refine (boundary ..).mpr ⟨?_,?_⟩
  · intro k hk
    by_cases near : 64*j ≤ 0+k ∧ 0+k < 64*(j+1)+3
    · exact around _ near.1 near.2
    refine (halo (u:=offset b x) ?_).mp (ok k hk)
    exact fun r lo hi => byteAt (agree _ (by omega))
  have last (i) (small : i < 3) :
      lane start (offset b y) (q*64) i = lane start (offset b x) (q*64) i := by
    rw [lane,lane,if_pos (by omega),if_pos (by omega)]
    exact (byteAt (agree _ (by omega))).symm
  rw [Closed,Quiet,last 0 (by decide),last 1 (by decide),last 2 (by decide)]
  exact endAt

/-- A localized change can move the first failed lane past the end
    of its line. It cannot survive the next three bytes. -/
theorem exposureBound (z : Pitch) (big : 512 ≤ q) (lt : j < q)
    (yes : answer (b*64) (q*64) x = 1)
    (agree : ∀ k, k ≠ j → sector 64 x (b+k) = sector 64 y (b+k))
    (changed : answer (b*64) (q*64) x ≠ answer (b*64) (q*64) y) :
    bill z b q y ≤ exposure q j+61 := by
  let k := cutAt b q y
  have fits : k ≤ pairs q := bound _ _ big
  have lim := size z big fits
  have := Dual.split big
  have valid : Valid (block (q*64) (offset b x)) := by
    unfold answer at yes
    split at yes
    · assumption
    contradiction
  change charge z q k ≤ _
  apply Nat.le_of_not_gt
  intro slow
  unfold exposure at slow
  have short : j+1 < q := by (repeat' split at slow) <;> omega
  have under : k-1 < k := by (repeat' split at slow) <;> omega
  have finish := (checked b y big).passed _ under
  apply changed
  rw [yes]
  refine Eq.symm (if_pos (repair valid short agree ?_))
  intro r hr endAt
  split at slow
  · have ok := finish.1 r (by unfold Dual.low; omega)
    simpa only [Nat.zero_add] using ok
  rw [surveyed,Dual.middle big] at finish
  have place : fork q*64 ≤ r := by omega
  have width : r-fork q*64 < 64*(k-1) := by split at slow <;> omega
  simpa only [Nat.add_sub_of_le place] using finish.2 _ width

variable (z : Pitch) {s : Sluice} {p : Pool} {fault : Nat → Fresh.Data}

def cost (s : Sluice) (b q : Nat) := time z (Pacer.eager z.gear s) b q

theorem profile (rate : s.Rate p) (cover : (z.gear.guard s).Rate p)
    (big : 512 ≤ q) (yes : answer (b*64) (q*64) x = 1)
    (bad : Dual.hidden b q x fault) (other : Dual.Test s b q) :
    Dominates (List.range q) (fun j => cost z s b q (fault j)*p.channels)
      (fun j => other.deadline (fault j)*p.channels) ((z.drain+60)*p.latency) := by
  apply (bad.rankCost other rate).dominate List.nodup_range (exposure q)
  · intro j hj
    rw [List.length_range]
    exact below big (List.mem_range.mp hj)
  · exact fun _ _ _ _ eq => distinct eq
  intro j hj
  have bound := exposureBound z big (List.mem_range.mp hj) yes (bad.localize j hj) (bad.changes j hj)
  refine Nat.le_trans (response z cover b (fault j)) ?_
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

end Accelerando.Utf8.Brake
