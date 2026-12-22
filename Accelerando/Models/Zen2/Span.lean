import Accelerando.Models.Zen2.Canopy
import Accelerando.Schedule.Spool

namespace Accelerando.Zen2.Weir

open Joint Joint.Scoreboard X86.Vex

/-- Half-open range of input bytes. Constants and the return link
    still consume their core slots but do not use the input stream. -/
def Scope (lo hi : Nat) (tr : List Event) :=
  ∀ e ∈ tr, ∀ p, e.touch = .read p → lo ≤ p ∧ p+32 ≤ hi

variable {lo hi a b c : Nat} {xs ys : List Event}

theorem Scope.widen (h : Scope lo hi xs) (l : a ≤ lo) (r : hi ≤ b) : Scope a b xs :=
  fun e mem p ok => ⟨Nat.le_trans l (h e mem p ok).1,Nat.le_trans (h e mem p ok).2 r⟩

theorem Scope.join (l : Scope lo hi xs) (r : Scope lo hi ys) : Scope lo hi (xs++ys) :=
  fun e mem => (List.mem_append.mp mem).elim (l e) (r e)

theorem Scope.nil : Scope lo hi [] := by simp [Scope]

private theorem marked (o : Op) (cut : Bool) (tag : Probe Nat) {x} {ks}
    (m : x ∈ decode o cut tag) (h : x.probe = .demand ks) : tag = .demand ks := by
  cases o <;> simp [decode] at m <;>
    first | subst x; exact h | rcases m with rfl|rfl <;> first | exact h | contradiction

theorem Scope.limit {p n : Nat} (h : Scope p (p+n) xs)
    (x : Station Nat Reg Port) (mem : x ∈ tape (p/64) xs)
    (ks : List Nat) (read : x.probe = .demand ks) (k : Nat) (key : k ∈ ks) :
    k < (p+n-1)/64+1-p/64 := by
  obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp mem
  have tag := marked e.op (splitAt e.touch) (observe (p/64) e.touch) hx read
  cases eq : e.touch with
  | none | fetch | write | copy => rw [eq] at tag; contradiction
  | read addr =>
    obtain ⟨min,max⟩ := h _ he _ eq
    rw [eq] at tag
    unfold observe at tag
    rw [← Probe.demand.inj tag] at key
    split at key <;> simp at key <;> omega

/-- Recover the actual line keys from the ISA memory actions.
    A crossing read needs both lines, even for a single byte. -/
theorem Scope.keys {origin p : Nat} (h : Scope lo hi xs)
    (l : p ≤ lo+128) (r : hi ≤ p+1920)
    (x : Station Nat Reg Port) (mem : x ∈ tape origin xs)
    (ks : List Nat) (read : x.probe = .demand ks) (k : Nat) (key : k ∈ ks) :
    k+1 ≤ p/64-origin+32 ∧ p/64-origin ≤ k+2 := by
  obtain ⟨e,he,hx⟩ := List.mem_flatMap.mp mem
  have tag := marked e.op (splitAt e.touch) (observe origin e.touch) hx read
  cases eq : e.touch with
  | none | fetch | write | copy => rw [eq] at tag; contradiction
  | read addr =>
    obtain ⟨min,max⟩ := h _ he _ eq
    rw [eq] at tag
    unfold observe at tag
    have eqks := Probe.demand.inj tag
    rw [← eqks] at key
    split at key <;> simp at key <;> omega

theorem Scope.buy {origin p h start price finish : Nat} {s : Spool}
    (hull : Scope lo hi xs) (l : p ≤ lo+128) (r : hi ≤ p+1920)
    (cost : Fare supply .front h (Station.core (tape origin xs)) price)
    (beginAt : s.clock.atTick (p/64-origin+32) ≤ start)
    (pay : start+price ≤ finish)
    (stop : start+price ≤ s.clock.atTick (p/64-origin+s.room-1)) :
    s.Segment supply .front h (tape origin xs) start finish := by
  apply Spool.segment cost pay
  intro x hx ks read i mem
  obtain ⟨lo,hi⟩ := hull.keys l r x hx ks read i mem
  exact ⟨Nat.le_trans (s.clock.order.mpr lo) beginAt,
    Nat.le_trans stop (s.clock.order.mpr (by omega))⟩

end Accelerando.Zen2.Weir
