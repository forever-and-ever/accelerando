import Accelerando.Bounds.Observation
import Accelerando.Schedule.Backlog

namespace Accelerando.Joint.Pool

variable {K X V A : Type} {p : Pool} {n d : Nat} {r w : Nat → Nat}

/-- The complete lifetime of the acquisition side of a batch.
    A physical address in two independent calls gives two keys. -/
structure Ledger (p : Pool) (r : Nat → Nat) (n d : Nat) (need : Nat × K → Prop)
    (fills : Nat × K → p.Fill) : Prop where
  paid : p.Fits need fills d
  last : ∀ i, i < n → r i ≤ d
  fresh : ∀ x, need x → x.1 < n ∧ r x.1 ≤ (fills x).start

/-- The answers of a batch cannot distinguish a replacement which
    agrees on the keys acquired by this execution. No other limits
    on local computation, scheduling or information sharing. -/
def Replays (read : Nat → X → K → V) (answer : Nat → X → A)
    (x : Nat → X) (n : Nat) (need : Nat × K → Prop) :=
  ∀ y : Nat → X, (∀ z, need z → read z.1 (x z.1) z.2 = read z.1 (y z.1) z.2) →
    ∀ i, i < n → answer i (x i) = answer i (y i)

def Rival (p : Pool) (r : Nat → Nat) (read : Nat → X → K → V)
    (answer : Nat → X → A) (x : Nat → X) (n d : Nat) :=
  ∃ need fills, p.Ledger r n d need fills ∧ Replays read answer x n need

variable {read : Nat → X → K → V} {answer : Nat → X → A} {x : Nat → X}
    {need : Nat × K → Prop}

theorem Replays.collect (replay : Replays read answer x n need)
    {i : Nat} (hi : i < n) {k : K} (vital : EssentialAt (read i) (answer i) (x i) k) :
    need (i,k) := by
  obtain ⟨y,keep,change⟩ := vital
  apply Classical.byContradiction
  intro miss
  let alt := fun j => if j = i then y else x j
  have same : ∀ z, need z → read z.1 (x z.1) z.2 = read z.1 (alt z.1) z.2 := by
    rintro ⟨j,u⟩ paid
    by_cases h : j = i
    · subst j
      simpa only [alt,if_true] using keep u (by rintro rfl; contradiction)
    simp only [alt,if_neg h]
  exact change (by simpa only [alt,if_true] using replay alt same i hi)

/-- Crop to any batch of not-yet-released essential keys; a partial
    slot at the end of the interval cannot pay for an observation. -/
theorem Rival.blocks {B : Type} {m a : Nat} (ok : p.Rival r read answer x n d)
    (set : Census.Code B m) (id : B → Nat × K)
    (distinct : ∀ u v, id u = id v → u = v) (late : ∀ u, a ≤ r (id u).1)
    (inBatch : ∀ u, (id u).1 < n)
    (essential : ∀ u, EssentialAt (read (id u).1) (answer (id u).1)
        (x (id u).1) (id u).2) :
    m ≤ (d-a)/p.latency*p.channels := by
  obtain ⟨need,fills,ledger,seen⟩ := ok
  refine ledger.paid.blocks set id ?_ distinct
  intro u
  have mem := seen.collect (inBatch u) (essential u)
  exact ⟨mem,Nat.le_trans (late u) (ledger.fresh _ mem).2⟩

theorem Rival.floor (ok : p.Rival r read answer x n d)
    (sorted : ∀ i j, i ≤ j → r i ≤ r j) (addr : Nat → Nat → K)
    (unique : ∀ i j k, addr i j = addr i k → j = k)
    (essential : ∀ i, i < n → ∀ j, j < w i →
      EssentialAt (read i) (answer i) (x i) (addr i j)) :
    p.frontier r w n ≤ d*p.channels := by
  obtain ⟨need,fills,ledger,seen⟩ := ok
  refine ledger.paid.bound sorted ledger.last (fun z => (z.1,addr z.1 z.2)) ?_ ?_
  · intro z h
    have present := seen.collect h.1 (essential _ h.1 _ h.2)
    exact ⟨present,(ledger.fresh _ present).2⟩
  rintro ⟨i,j⟩ ⟨u,v⟩ _ _ eq
  obtain ⟨rfl,a⟩ := Prod.mk.inj eq
  exact Prod.ext rfl (unique _ _ _ a)

end Accelerando.Joint.Pool
