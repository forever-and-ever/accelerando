import Accelerando.Schedule.Train

namespace Accelerando.Joint

/-- Both coordinates are upper bounds. The two schedules may differ. -/
structure Point where
  latency : Nat
  ticks : Nat
  calls : Nat
  deriving DecidableEq, Repr

def Point.dominates (a b : Point) : Prop :=
  a.latency ≤ b.latency ∧ a.ticks * b.calls ≤ b.ticks * a.calls

instance {a b : Point} : Decidable (a.dominates b) :=
  inferInstanceAs (Decidable (a.latency ≤ b.latency ∧ a.ticks * b.calls ≤ b.ticks * a.calls))

def Antichain (points : List Point) : Prop :=
  points.Pairwise fun a b => ¬a.dominates b ∧ ¬b.dominates a

instance {points : List Point} : Decidable (Antichain points) :=
  inferInstanceAs (Decidable (points.Pairwise fun a b => ¬a.dominates b ∧ ¬b.dominates a))

variable {S T R U : Type} [DecidableEq R] [DecidableEq U]

def Model.attains (m : Model T R) (t : T) (goal : Point) :=
  m.clock.meets t goal.latency ∧
    ∃ batch, batch.length = goal.calls ∧ Repeats m.supply (m.lower t) goal.ticks batch

structure Model.Refines (strong : Model T U) (weak : Model T R) : Prop where
  latency : strong.clock.Refines weak.clock
  train : ∀ t p tr, Repeats strong.supply (strong.lower t) p tr →
    ∃ ts, ts.length = tr.length ∧ Repeats weak.supply (weak.lower t) p ts

theorem Model.Refines.attains {strong : Model T U} {weak : Model T R}
    (inc : strong.Refines weak) {t : T} {point : Point} (hits : strong.attains t point) :
    weak.attains t point := by
  obtain ⟨latency,batch,len,h⟩ := hits
  obtain ⟨other,same,repeats⟩ := inc.train _ _ _ h
  exact ⟨inc.latency _ _ latency,other,same.trans len,repeats⟩

/-- The point can depend on the rival and its achieved pair, but the
    difficult trace must be chosen before seeing either schedule. -/
def Covers (m : Model T R) (c : Contract S) (allow : Behavior S T → Prop)
    (points : List Point) :=
  ∀ q, allow q → Implements q c → m.clock.Total c q →
    ∃ t, q.Run c t ∧ ∀ pair, m.attains t pair → ∃ a ∈ points, a.dominates pair

structure Reaches (m : Model T R) (c : Contract S) (allow : Behavior S T → Prop)
    (program : Behavior S T) (point : Point) : Prop where
  correct : Implements program c
  admitted : allow program
  fits : ∀ t, program.Run c t → m.attains t point

structure Frontier (m : Model T R) (c : Contract S) (allow : Behavior S T → Prop)
    (entries : List (Behavior S T × Point)) : Prop where
  witnesses : ∀ e ∈ entries, Reaches m c allow e.1 e.2
  exclusion : Covers m c allow (entries.map Prod.snd)
  irredundant : Antichain (entries.map Prod.snd)

/-- Publication boundary. Supply actual code, interpreted by the witness
    machine, while admitting rivals at the level of behavior. -/
structure Linked {Code : Type} (m : Model T R) (c : Contract S)
    (allow : Behavior S T → Prop) (run : Code → Behavior S T)
    (entries : List (Code × Point)) : Prop where
  populated : entries ≠ []
  exact : Frontier m c allow (entries.map fun e => (run e.1, e.2))

variable {c : Contract S} {allow : Behavior S T → Prop} {points : List Point}
    {strong : Model T U} {weak : Model T R}

theorem Covers.transport (h : Covers weak c allow points) (inc : strong.Refines weak) :
    Covers strong c allow points := by
  intro q a ok total
  obtain ⟨t,ran,hit⟩ := h q a ok (inc.latency.total total)
  exact ⟨t,ran,fun pair cost => hit pair (inc.attains cost)⟩

theorem Reaches.relax {p : Behavior S T} {a : Point} (h : Reaches strong c allow p a)
    (inc : strong.Refines weak) : Reaches weak c allow p a :=
  ⟨h.correct,h.admitted,fun t run => inc.attains (h.fits t run)⟩

theorem interval {V : Type} [DecidableEq V] {middle : Model T V}
    {entries : List (Behavior S T × Point)}
    (lower : Covers weak c allow (entries.map Prod.snd))
    (upper : ∀ e ∈ entries, Reaches strong c allow e.1 e.2)
    (order : Antichain (entries.map Prod.snd))
    (left : middle.Refines weak) (right : strong.Refines middle) :
    Frontier middle c allow entries :=
  ⟨fun e mem => (upper e mem).relax right,lower.transport left,order⟩

end Accelerando.Joint
