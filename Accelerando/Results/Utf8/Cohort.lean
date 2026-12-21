import Accelerando.Schedule.Quarters
import Accelerando.Results.Utf8.Exclusion
import Accelerando.Results.Utf8.Crossing
import Accelerando.Results.Utf8.Certificate

namespace Accelerando.Utf8
open Joint Joint.Scoreboard Zen2.Weir X86.SysV

set_option maxRecDepth 8192

theorem Motif.retire (q : Nat) (large : 1 ≤ q) :
    Bounded .front 15 (80+q*8) (Motif.run q) := by
  open Motif in
    have initial : Bounded .front 15 (4+13) entryTile := by decide +kernel
    have hint : Bounded .front 15 (1+15) hintTile := by decide +kernel
    have head : Bounded .front 15 (24+2) openingTile := by decide +kernel
    have body : Bounded .front 15 (8+15) turnTile := by decide +kernel
    have tail : Bounded .front 15 (16+4) exitTile := by decide +kernel
    have warm := (initial.repeatAt 0 1).append (hint.repeatAt 4 25) (by decide)
    have go := (warm.append (head.repeatAt 32 1) (by decide)).append
      (body.repeatAt 56 (q-1)) (by omega)
    have endAt := tail.repeatAt (60+q*8) 1
    rw [show 60+q*8+1*16+4 = 80+q*8 by omega] at endAt
    exact go.append endAt (by omega)

namespace Fresh
def Layout (b q : Nat) (e : Slice.Entry) :=
  Utf8.Legal e ∧ Slice.base e = b*64 ∧ Slice.size e = q*64

/-- No conditions on contents. This class concerns the time claim,
    not the all-length calling contract of the validator. -/
def Large (b w : Nat → Nat) (n : Nat) :=
  ∀ i, i < n → 80 ≤ w i ∧ ∃ e, Layout (b i) (w i) e

abbrev Traces := Nat → List X86.Vex.Event

def Actual (b w : Nat → Nat) (n : Nat) (tr : Traces) :=
  ∀ i, i < n → ∃ e t, Layout (b i) (w i) e ∧ validator.returns e t (tr i)

def lower (b : Nat → Nat) (tr : Traces) (i : Nat) := tape (b i) (tr i)

def Rivals (p : Pool) (r b w : Nat → Nat) (n d : Nat) :=
  ∀ x, Challenge p r b w x n d

variable {p : Pool} {b r w : Nat → Nat} {q n d : Nat}

theorem Large.inhabited (h : Large b w n)
    (correct : Implements validator (Slice.function answer)) :
    ∃ tr, Actual b w n tr := by
  have each (i : Nat) : ∃ tr, i < n → ∃ e t, Layout (b i) (w i) e ∧ validator.returns e t tr := by
    by_cases hi : i < n
    · obtain ⟨e,here⟩ := (h i hi).2
      obtain ⟨t,tr,ran⟩ := (correct.total e here.1).2
      exact ⟨tr,fun _ => ⟨e,t,here,ran⟩⟩
    exact ⟨[],fun lt => (hi lt).elim⟩
  exact ⟨fun i => (each i).choose,fun i => (each i).choose_spec⟩

theorem admitTrace (proof : mismatch.Closed) (s : p.Scale 9) (h : p.channels ≤ 16)
    (size : Large b w n) {tr : Traces} (actual : Actual b w n tr) (i : Nat) (hi : i < n) :
    (route s h).Admitted supply (w i) (lower b tr i) (sheet (w i)) := by
  obtain ⟨e,t,⟨ok,ptr,len⟩,ran⟩ := actual i hi
  have big := (size i hi).1
  have path := (machine (laneOfUnsat proof)).2 ok ran
  rw [longTrace (by omega),ptr,len] at path
  rw [lower,path]
  exact admit s h _ _ big

theorem blank (b w : Nat → Nat) (i : Nat) : result b w i (fun _ => 0) = 1 := by
  have h (n : Nat) : Valid (Stencil.block n (fun _ => 0)) := by
    induction n with
    | zero => exact .empty
    | succ n ih =>
      rw [Stencil.block,List.ofFn_succ]
      exact .one (by decide) ih
  exact if_pos (h _)

theorem limit (sorted : ∀ i j, i ≤ j → r i ≤ r j) (rival : Rivals p r b w n d) :
    p.frontier r w n ≤ d*p.channels :=
  forced (fun i _ => blank b w i) sorted (rival fun _ _ => 0)

abbrev ready : Nat → Nat := fun _ => 0
abbrev uniform (q : Nat) : Nat → Nat := fun _ => q

end Fresh
end Accelerando.Utf8
