import Accelerando.Bounds.Basis
import Accelerando.Bounds.Sector

namespace Accelerando.Scan

abbrev Byte := BitVec 8
abbrev Memory := Nat → Byte

def first (hit : Byte → Bool) (base n : Nat) (x : Memory) :=
  (List.finRange n).findIdx fun i => hit (x (base + i.val))

variable {w base n : Nat} {hit : Byte → Bool} {x : Memory}

theorem miss : first hit base n x = n ↔ ∀ i : Fin n, hit (x (base + i.val)) = false := by
  simpa [first] using
    (List.findIdx_eq_length (xs := List.finRange n) (p := fun i => hit (x (base + i.val))))

/-- Both first-match and any-match callers require the same sectors.
    The answer need only distinguish a miss from every possible hit. -/
def basis {A : Type} (pos : 0 < w) (absent : first hit base n x = n)
    (fires : ∃ c, hit c = true) (report : Nat → A)
    (separates : ∀ i ≤ n, report i = report n → i = n) :
    Basis (sector w) (fun y => report (first hit base n y)) x where
  keys := sectors w base n
  distinct := List.nodup_range' 1 (by decide)
  sufficient := by
    intro y same
    have eq (i : Fin n) : x (base+i.val) = y (base+i.val) := by
      let a := base+i.val
      have equal := congrFun (same (a/w) ((mem_sectors pos _).mpr ⟨i,rfl⟩))
        (⟨a%w, Nat.mod_lt _ pos⟩ : Fin w)
      simpa only [sector, Nat.mul_comm (a/w), Nat.div_add_mod] using equal
    have none : first hit base n y = n := miss.mpr
      fun i => by rw [← eq i]; exact miss.mp absent i
    exact congrArg report (absent.trans none.symm)
  essential := by
    intro k hk
    obtain ⟨i, rfl⟩ := (mem_sectors pos _).mp hk
    obtain ⟨c,fires⟩ := fires
    let y := fun j => if j = base+i.val then c else x j
    refine ⟨y, ?_, ?_⟩
    · intro j ne
      funext t
      have diff : j*w + t.val ≠ base+i.val := by
        intro eq
        apply ne
        rw [← eq]
        exact (Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)).symm
      simp [sector, y, diff]
    · intro eq
      have le : first hit base n y ≤ n := by simpa [first] using
        (List.findIdx_le_length (p := fun i : Fin n => hit (y (base+i.val)))
          (xs := List.finRange n))
      dsimp only at eq
      rw [absent] at eq
      have bad := miss.mp (separates _ le eq.symm) i
      simp [y, fires] at bad

def high (b : Byte) := decide (128 ≤ b.toNat)
def escape (b : Byte) := decide (b.toNat < 32 ∨ b.toNat = 34 ∨ b.toNat = 92)

def ascii (base n : Nat) (x : Memory) := decide (first high base n x = n)
def jsonPrefix := first escape

def asciiBasis (pos : 0 < w) (base n : Nat) :
    Basis (sector w) (ascii base n) (fun _ => 0) :=
  basis (hit := high) (base := base) (n := n) pos (miss.mpr (by intro; rfl))
    ⟨255,rfl⟩ (fun i => decide (i = n)) (by simp)

def jsonBasis (pos : 0 < w) (base n : Nat) :
    Basis (sector w) (jsonPrefix base n) (fun _ => 97) :=
  basis (hit := escape) (base := base) (n := n) pos (miss.mpr (by intro; rfl))
    ⟨34,rfl⟩ id (by simp)

end Accelerando.Scan
