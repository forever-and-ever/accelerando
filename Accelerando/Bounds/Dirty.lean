import Accelerando.Bounds.Sector
import Accelerando.Bounds.Write

namespace Accelerando
variable {V E : Type} {w b n : Nat} {x y : Nat → V} {charge : E → Nat} {trace : List E}

def Dirty (b n : Nat) (x y : Nat → V) := ∀ i < n, x (b+i) ≠ y (b+i)

/-- One disagreement anywhere inside each overlapping sector. -/
def Marked (w b n : Nat) (x y : Nat → V) :=
  ∀ k ∈ sectors w b n, sector w x k ≠ sector w y k

theorem Marked.work (h : Marked w b n x y)
    (covered : Written (sector w x) (sector w y) 1 charge trace) :
    (sectors w b n).length ≤ demand charge trace := by
  simpa only [Nat.one_mul,sectors] using covered.work (List.nodup_range' 1 (by decide)) h

/-- Addresses of the changed cells, with no restriction on the shape
    of an individual transaction. -/
theorem Dirty.flat (h : Dirty b n x y) (covered : Written x y w charge trace) :
    n ≤ w * demand charge trace := by
  have forced (a) (mem : a ∈ List.range' b n) : x a ≠ y a := by
    obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp mem
    simpa using h i hi
  simpa using covered.work (List.nodup_range' 1 (by decide)) forced

theorem Dirty.marked (h : Dirty b n x y) (pos : 0 < w) : Marked w b n x y := by
  intro k mem
  obtain ⟨i,rfl⟩ := (mem_sectors pos k).mp mem
  intro same
  apply h i i.isLt
  have inside := congrFun same ⟨(b+i.val)%w,Nat.mod_lt _ pos⟩
  simpa only [sector,Nat.mul_comm _ w,Nat.div_add_mod] using inside

/-- An endpoint frame and a measured fee suffice for admission.
    Padding in a partially written sector need not change. -/
theorem Written.frame (outside : ∀ a, a < b ∨ b+n ≤ a → x a = y a) (pos : 0 < w)
    (paid : (sectors w b n).length ≤ demand charge trace) :
    Written (sector w x) (sector w y) 1 charge trace := by
  refine ⟨sectors w b n,?_,by simpa⟩
  intro k miss
  funext j
  apply outside
  apply Classical.byContradiction
  intro h
  apply miss
  apply (mem_sectors pos k).mpr
  refine ⟨⟨k*w+j.val-b,by omega⟩,?_⟩
  dsimp
  rw [Nat.add_sub_of_le (show b ≤ k*w + j.val by omega),Nat.mul_comm k w]
  simp [Nat.mul_add_div pos,Nat.div_eq_of_lt j.isLt]

end Accelerando
