import Accelerando.Bounds.Basis
import Accelerando.Bounds.Sector

namespace Accelerando.Basis

variable {V A : Type} {w base n : Nat} {x : Nat → V}

/-- At a sensitive input, changing a single cell at any offset can
    change the answer. Sector size and alignment are immaterial. -/
def sensitive (pos : 0 < w) (f : (Nat → V) → A)
    (depends : ∀ y, (∀ i : Fin n, x (base+i.val) = y (base+i.val)) → f x = f y)
    (poison : ∀ i : Fin n, ∃ c, f x ≠ f (fun j => if j = base+i.val then c else x j)) :
    Basis (sector w) f x where
  keys := sectors w base n
  distinct := List.nodup_range' 1 (by decide)
  sufficient := by
    intro y same
    apply depends
    intro i
    let a := base+i.val
    have equal := congrFun (same (a/w) ((mem_sectors pos _).mpr ⟨i,rfl⟩))
      (⟨a%w,Nat.mod_lt _ pos⟩ : Fin w)
    simpa only [sector,Nat.mul_comm (a/w),Nat.div_add_mod] using equal
  essential := by
    intro k hk
    obtain ⟨i,rfl⟩ := (mem_sectors pos _).mp hk
    obtain ⟨c,change⟩ := poison i
    refine ⟨_,?_,change⟩
    intro j ne
    funext t
    have diff : j*w + t.val ≠ base+i.val := by
      intro eq
      apply ne
      rw [← eq]
      exact (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)).symm
    simp only [sector,if_neg diff]

end Accelerando.Basis
