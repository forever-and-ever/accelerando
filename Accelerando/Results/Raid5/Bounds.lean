import Accelerando.Core.Certificate
import Accelerando.Bounds.Basis
import Accelerando.Bounds.Read
import Accelerando.Bounds.Write
import Accelerando.Specs.Raid5

namespace Accelerando.Raid5

private theorem flip (x : Memory) (n : Nat) (hn : n < 16384) :
    ∃ i < 4096, rebuild x i ≠ rebuild (fun k => if k = n then x k ^^^ 1 else x k) i := by
  let i := n % 4096
  have cases : n = i ∨ n = 4096+i ∨ n = 8192+i ∨ n = 12288+i := by unfold i; omega
  refine ⟨i, Nat.mod_lt _ (by decide), ?_⟩
  dsimp only [rebuild]
  repeat' first | omega | split
  all_goals
    simp only [ne_eq, BitVec.xor_left_inj, BitVec.xor_right_inj]
    intro eq
    have h := congrArg (fun v => v.getLsbD 0) eq
    simp at h

theorem essential (x : Memory) (n : Nat) (hn : n ∈ List.range 16384) :
    EssentialAt (fun m : Memory => m) answer x n := by
  obtain ⟨i, hi, different⟩ := flip x n (List.mem_range.mp hn)
  refine ⟨fun k => if k = n then x k ^^^ 1 else x k, fun k h => by simp [h], ?_⟩
  exact fun eq => different (congrFun eq ⟨i, hi⟩)

def inputBasis (x : Memory) : Basis (fun m : Memory => m) answer x where
  keys := List.range 16384
  distinct := List.nodup_range
  essential := essential x
  sufficient := by
    intro y same
    have atByte (k : Nat) (h : k < 16384) : x k = y k := same k (List.mem_range.mpr h)
    funext i
    unfold answer rebuild
    rw [atByte _ (by omega), atByte _ (by omega), atByte _ (by omega), atByte _ (by omega)]

variable {Event : Type} {width rate : Nat} {charge : Event → Nat}
    {price : List Event → Nat} {trace : List Event}

/-- For this specification, counting the reads exactly characterizes
    the relaxation, independently of their width or instruction set. -/
theorem accounted_iff :
    Accounted (fun m : Memory => m) answer width charge trace ↔
      16384 ≤ width * demand charge trace := by
  constructor
  · intro ok
    simpa only [List.length_range] using ok.work List.nodup_range essential
  intro enough
  refine ⟨fun _ => 0,?_⟩
  apply ((inputBasis (fun _ => 0)).budget _).mpr
  simpa only [inputBasis, List.length_range] using enough

theorem readFloor (law : Capacity charge price rate) (positive : 0 < width * rate)
    (ok : Accounted (fun m : Memory => m) answer width charge trace) :
    pressure 16384 (width * rate) ≤ price trace := by
  simpa only [List.length_range] using
    observation_bound List.nodup_range essential law positive ok

theorem certifyReads {Code : Type} {realizes : Code → List Event → Prop} {code : Code}
    (run : realizes code trace) (law : Capacity charge price rate)
    (positive : 0 < width * rate) (enough : 16384 ≤ width * demand charge trace)
    (paid : price trace = pressure 16384 (width * rate)) :
    Optimal realizes (Accounted (fun m : Memory => m) answer width charge)
      price code (pressure 16384 (width * rate)) :=
  ⟨⟨trace, run, accounted_iff.mpr enough, paid⟩, fun _ => readFloor law positive⟩

theorem writeFloor (law : Capacity charge price rate) (positive : 0 < width * rate)
    (ok : Written (fun _ => 255) (answer (fun _ => 0)) width charge trace) :
    pressure 4096 (width * rate) ≤ price trace := by
  apply law.floor positive
  rw [← List.length_finRange (n := 4096)]
  apply ok.work (List.nodup_finRange _)
  intro _ _
  simp [answer, rebuild]

end Accelerando.Raid5
