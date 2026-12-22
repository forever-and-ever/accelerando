import Accelerando.Results.Fold.Online
import Accelerando.Models.V3.Variety

namespace Accelerando.Fold
open AArch64 Harvest Words V3 V3.Scalar

variable {n d : Nat} {op : Op} {bytes : List Nat} {m : Issue}
    {q : Behavior Tile.Entry Scalar.Trace}

def labels (n : Nat) := (256^8-1)/8^(n-2)

theorem enough (n : Nat) : labels n * 8^(n-2) < 256^8 :=
  Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by decide +kernel)

def baseline (n : Nat) (small : n ≤ 16) : Fin (labels n) :=
  ⟨0,Nat.div_pos (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 8)
    (show n-2 ≤ 14 by omega)) (by decide +kernel)) (Nat.pow_pos (by decide))⟩

def competitors (n : Nat) (op : Op) (small : n ≤ 16) (d : Nat) :=
  limited (experiment n op small) d (labels n)

theorem Victory.one {time : Nat} (win : Victory m n op q time)
    (small : n ≤ 16) (d : Nat) :
    competitors n op small d q := by
  obtain ⟨deck,full,ok,runs⟩ := win.live
  refine ⟨⟨sample small op runs,fun _ => baseline _ small,?_,?_⟩⟩
  · exact fun _ _ _ => ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩
  exact fun x y _ _ => rift (small := small) win.correct runs full ok x y

theorem Victory.broad {slow fast : Issue} (win : Victory slow n op q (d+1))
    (allowed : (Relay.policy slow).Refines (Scalar.clock fast))
    (positive : 0 < n) (small : n ≤ 16) (mass : 2^d < Scalar.demand fast n) :
    Clock.Duel (Scalar.clock fast) (Relay.policy slow) (Harvest.contract n op)
      (competitors n op small d) q (d+1) :=
  ⟨win.correct,win.one _ _,allowed,win.attain,
   variety _ (recovers op n) fast small positive mass (enough n)⟩

theorem raw (positive : 0 < n) (small : n ≤ 16) (mass : 2^d < Scalar.demand m n)
    (ok : check m n op (d+1) false bytes) :
    Clock.Duel (Scalar.clock m) (Relay.policy m) (Harvest.contract n op)
      (competitors n op small d) (program n false bytes) (d+1) :=
  (victory small ok).broad (Relay.oracle m) positive small mass

theorem more (p : Issue) : (Relay.policy .ports).Refines (Scalar.clock p) := by
  refine Clock.Refines.trans ?_ (Relay.oracle .ports)
  rintro tr t ⟨a,h,paid,done⟩
  refine ⟨a,⟨h.valid,h.covers,?_⟩,paid,done⟩
  intro u tick
  suffices rate .ports u ≤ rate p u from Nat.le_trans (h.resources u tick) this
  cases u <;> cases p <;> first | exact Nat.le_refl _ | decide

/-- The same causal clock attains the global bound even when the
    challenger gets a third paired load and six GPR results per tick. -/
theorem robust {z : Size} (ok : accepts z op bytes) (p : Issue) :
    Clock.Duel (Scalar.clock p) Relay.clock (Harvest.contract z.n op)
      (competitors z.n op z.small (z.groups+5)) (run z bytes) z.latency := by
  refine (wins ok).broad (more p) (by have := z.lo; unfold Size.n; omega) z.small ?_
  obtain ⟨g,lo,hi⟩ := z
  rcases (show g = 2 ∨ g = 3 ∨ g = 4 by omega) with rfl|rfl|rfl <;>
    cases p <;> simp only [Size.n] <;> decide +kernel

end Accelerando.Fold
