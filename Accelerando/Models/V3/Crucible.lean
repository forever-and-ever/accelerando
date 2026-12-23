import Accelerando.ISA.AArch64.Extend
import Accelerando.Models.V3.Impulse
import Accelerando.Models.V3.Stores
import Accelerando.Schedule.Quench

namespace Accelerando.V3.Conveyor
open Joint

structure Tariff where
  mint : Nat
  transfer : Nat
  single : Nat
  favor : mint ≤ transfer
  positive : 0 < transfer
  deriving Repr

def Tariff.unit (p : Tariff) := p.mint+p.transfer
def Tariff.peak (p : Tariff) := 2*p.unit

/-- The form and packet annotation survive normalization separately.
    Extra mints can pay for additional results or in-store assembly.
    A rival can even claim the paired rate on every transfer. -/
structure Stamped (K : Type) where
  op : Op K
  paired : Bool
  extra : Nat := 0
  deriving DecidableEq, Repr

variable {K : Type} (p : Tariff)

def tag (i : AArch64.Extend.Insn) : List (Stamped AArch64.Stencil.Reg) :=
  i.ops.map fun op => ⟨op,match i with | .pair .. => true | _ => false,0⟩

def enrich (xs : List AArch64.Extend.Insn) := xs.flatMap tag

def Stamped.mints (t : Stamped K) :=
  (match t.op.form with
  | .wide | .double | .scalar | .vector => 1
  | _ => 0) + t.extra

def Stamped.writes (t : Stamped K) := t.op.writes
def Stamped.single (t : Stamped K) := if t.paired then 0 else t.writes

def point (t : Stamped K) := t.mints*p.mint + t.writes*p.transfer + t.single*p.single

def fees (ops : List (Stamped K)) := ops.flatMap fun t => [0,point p t]

def tickets [DecidableEq K] (ops : List (Stamped K)) := (clock K).lower (ops.map Stamped.op)

theorem balance (ops : List (Stamped K)) :
    (fees p ops).sum = demand Stamped.mints ops*p.mint + demand Stamped.writes ops*p.transfer +
      demand Stamped.single ops*p.single := by
  induction ops with
  | nil => simp [fees,demand]
  | cons t ops ih =>
    change (0 :: point p t :: fees p ops).sum = _
    rw [List.sum_cons,List.sum_cons,ih,point]
    simp only [demand,List.map_cons,List.sum_cons,Nat.add_mul]
    omega

variable [DecidableEq K]

theorem size (ops : List (Stamped K)) : (tickets ops).length = (fees p ops).length := by
  suffices ∀ m i, (Scoreboard.lower m i ((ops.map Stamped.op).map Op.expand)).length =
      (fees p ops).length from this _ _
  intro m i
  induction ops generalizing m i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,Scoreboard.lower,List.length_append,ih]
    change 2 + (fees p xs).length = (fees p xs).length + 1 + 1
    omega

theorem work {ops : List (Stamped K)} {policy : Supply Port} {plan : Plan Port}
    (ok : Legal policy .single (tickets ops) plan) :
    demand Stamped.writes ops ≤ demand (meter .write) plan := by
  have h := written (ops.map Stamped.op) ok
  simp only [demand,List.map_map,Function.comp_def] at h
  exact h

theorem straight (ops : List (Stamped K)) : Cadence.Instant (tickets ops) :=
  immediate _

end Accelerando.V3.Conveyor
