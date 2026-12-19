import Accelerando.Bounds.Experiment
import Accelerando.Core.Calling
import Accelerando.Results.Raid5.Bounds

namespace Accelerando.Raid5

/-- Argument order: destination then the four sources. The projected
    memory has separate segments and an opaque caller-owned frame. -/
structure Pages where
  input : Memory
  out : Memory
  frame : Memory

def written (p : Pages) : Page := fun i => p.out i.val

def observe (p : Pages) := (p.input,p.frame,written p)

def task : Contract Pages :=
  .observing (fun _ => True) (fun p => (p.input, p.frame, answer p.input))
    observe

theorem visible : task.Determines observe := Contract.observing_determines _ _ _

abbrev Bases := Fin 5 → BitVec 64

def Placed (base : Bases) : Prop :=
  (∀ i, (base i).toNat % 4096 = 0 ∧ (base i).toNat + 4096 < 2^64) ∧
  ∀ i j, base i = base j → i = j

theorem Placed.disjoint {base : Bases} (ok : Placed base) (i j : Fin 5) (u v : Fin 4096)
    (eq : (base i).toNat + u.val = (base j).toNat + v.val) : i = j ∧ u = v := by
  have := (ok.1 i).1
  have := (ok.1 j).1
  exact ⟨ok.2 _ _ (BitVec.eq_of_toNat_eq (by omega)), Fin.ext (by omega)⟩

def filled (x : Memory) : Pages := ⟨x, fun _ => 0, fun _ => 0⟩

def hard : Memory := fun k => if k < 4096 then 255 else 0

theorem changed (i : Fin 4096) : written (filled hard) i ≠ answer hard i := by
  simp [written, filled, answer, rebuild, hard, i.isLt]
  repeat' first | omega | split | decide

end Accelerando.Raid5
