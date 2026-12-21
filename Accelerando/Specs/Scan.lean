import Accelerando.Bounds.Poison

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
    Basis (sector w) (fun y => report (first hit base n y)) x :=
  Basis.sensitive (n := n) (base := base) pos _ (by
    intro y eq
    have none : first hit base n y = n := miss.mpr
      fun i => by rw [← eq i]; exact miss.mp absent i
    exact congrArg report (absent.trans none.symm)) (by
    intro i
    obtain ⟨c,fires⟩ := fires
    let y := fun j => if j = base+i.val then c else x j
    refine ⟨c,?_⟩
    intro eq
    have le : first hit base n y ≤ n := by simpa [first] using
      (List.findIdx_le_length (p := fun i : Fin n => hit (y (base+i.val)))
        (xs := List.finRange n))
    change report (first hit base n x) = report (first hit base n y) at eq
    rw [absent] at eq
    have bad := miss.mp (separates _ le eq.symm) i
    simp [y,fires] at bad)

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
