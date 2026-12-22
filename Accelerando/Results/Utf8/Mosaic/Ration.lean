import Accelerando.Results.Utf8.Mosaic.Sheets

namespace Accelerando.Utf8.Mosaic
open Joint Joint.Scoreboard X86 X86.SysV X86.Vex Zen2 Zen2.Weir

/-- Absolute address coordinate: a character in a suffix has the
    same debt and supply time as in the enclosing slice. -/
structure Budget where
  bank : Spool
  base : Nat
  last : Nat
  wide : Bool
  delay : Nat → Nat
  debt : Nat → Nat
  endAt : Nat

namespace Budget
def rank (c : Budget) (a : Nat) := a/64-c.base/64
def due (c : Budget) (a : Nat) := c.bank.clock.atTick (c.rank a+32)+c.delay a
def expiry (c : Budget) (a : Nat) := c.bank.clock.atTick (c.rank a+c.bank.room-1)
def guard (c : Budget) (a : Nat) := c.due a+2
def probe (c : Budget) (a : Nat) := c.due a+114+c.debt a
def active (c : Budget) (a : Nat) := c.base ≤ a ∧ a ≤ c.last
def grid (c : Budget) (a : Nat) := c.base+320 ≤ a ∧ (a-c.base)%128 = 64
def test (c : Budget) (a : Nat) := c.grid a ∧ a+448 ≤ c.last

def Segment (c : Budget) (tr : List Event) (a b : Nat) :=
  c.bank.Segment supply .front 19 (tape (c.base/64) tr) a b

theorem Segment.append {c : Budget} {xs ys : List Event} {a b d : Nat}
    (l : c.Segment xs a b) (r : c.Segment ys b d) : c.Segment (xs++ys) a d := by
  rw [Segment,show tape (c.base/64) (xs++ys) = tape (c.base/64) xs ++ tape (c.base/64) ys from List.flatMap_append]
  exact Spool.Segment.append l r

theorem Segment.relax {c : Budget} {xs : List Event} {a b d : Nat}
    (l : c.Segment xs a b) (le : b ≤ d) : c.Segment xs a d :=
  Spool.Segment.relax l le

/-- One set of inequalities for all paths. Only actual bright ranges
    can trigger the large charge. -/
structure Covered (c : Budget) (v : Stream) : Prop where
  fit : Fit c.wide c.base
  later : ∀ {a b}, a ≤ b → c.due a ≤ c.due b
  endBy : ∀ a, c.active a → c.due a+226+c.debt a ≤ c.endAt
  live : ∀ a, c.active a → c.due a+226+c.debt a ≤ c.expiry a
  sweep : ∀ a, c.base ≤ a → a+512 ≤ c.last →
    c.guard a + (2*clearCost c.wide+5) ≤ c.guard (a+512)
  clean : ∀ a, c.test a → c.probe a+(clearCost c.wide+2) ≤ c.probe (a+256)
  dirty : ∀ a b, c.test a → bright v (a+extra b) →
    c.probe a+80 ≤ c.probe (a+extra b+256)

theorem release (c : Budget) (p : Nat) :
    c.bank.clock.atTick (c.rank p+32) ≤ c.due p := Nat.le_add_right ..

variable {c : Budget} {v : Stream} {a b price lo hi start : Nat} {tr : List Event}

theorem Covered.buy (ok : c.Covered v) (inside : c.active a) (sheet : Sheet lo hi tr price)
    (left : a ≤ lo+128) (right : hi ≤ a+1920) (release : c.due a ≤ start)
    (afford : start+price ≤ c.due a+226+c.debt a) (fits : start+price ≤ b) :
    c.Segment tr start b :=
  sheet.hull.buy left right (sheet.fare _) (Nat.le_trans (c.release _) release) fits (Nat.le_trans afford (ok.live a inside))

theorem Covered.finish (ok : c.Covered v) (inside : c.active a) (sheet : Sheet lo hi tr price)
    (left : a ≤ lo+128) (right : hi ≤ a+1920) (release : c.due a ≤ start)
    (afford : start+price ≤ c.due a+226+c.debt a) : c.Segment tr start c.endAt :=
  ok.buy inside sheet left right release afford (Nat.le_trans afford (ok.endBy a inside))

end Budget

/-- A run of indistinguishable tiles. Only the core is repetitive:
    the line labels still come from their individual addresses. -/
structure Chain (c : Budget) (time : Nat → Nat) (xs : Script) (period credit : Nat)
    (a b count : Nat) (tr : List Event) : Prop where
  hull : Scope a b tr
  shape : Below (c.base/64) tr (List.replicate count xs).flatten
  earn : time a + count*(period+credit) ≤ time b

namespace Chain
variable {c : Budget} {time : Nat → Nat} {xs : Script} {period credit a b d count pad : Nat}
  {tr ys : List Event}

theorem nil : Chain c time xs period credit a a 0 [] :=
  ⟨Scope.nil,.nil,by simp⟩

theorem step (h : Chain c time xs period credit a b count tr) (before : a ≤ b)
    (le : b ≤ d) (next : Scope b d ys) (shape : Below (c.base/64) ys xs)
    (pay : time b+(period+credit) ≤ time d) :
    Chain c time xs period credit a d (count+1) (tr++ys) := by
  refine ⟨(h.hull.widen (Nat.le_refl _) le).join (next.widen before (Nat.le_refl _)),?_,?_⟩
  · rw [List.replicate_succ',List.flatten_append,List.flatten_singleton]
    exact append h.shape shape
  rw [Nat.succ_mul,← Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_right h.earn _) pay

theorem spend (h : Chain c time xs period credit a b count tr)
    (wall : b ≤ a+1920) (rate : Cycle xs period pad)
    (beginAt : c.due a ≤ time a) (expires : time a+(count*period+pad) ≤ c.expiry a)
    (saved : pad ≤ count*credit+d) : c.Segment tr (time a) (time b+d) := by
  have funds := h.earn
  rw [Nat.mul_add] at funds
  have cost : time a+(count*period+pad) ≤ time b+d := by omega
  exact h.hull.buy (Nat.le_add_right ..) wall ((rate count).shrink h.shape)
    (Nat.le_trans (c.release _) beginAt) cost expires

end Chain
end Accelerando.Utf8.Mosaic
