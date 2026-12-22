import Std

namespace Accelerando.Census

/-- A total numbering in both directions. Use arithmetic on the sizes,
    never a materialized list of all messages. -/
structure Code (X : Type) (n : Nat) where
  rank : X → Fin n
  read : Fin n → X
  left : ∀ x, read (rank x) = x
  right : ∀ i, rank (read i) = i

namespace Code
variable {X Y : Type} {m n : Nat}

def index (n : Nat) : Code (Fin n) n :=
  ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def bits (w : Nat) : Code (BitVec w) (2^w) :=
  ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩

def pair (a : Code X m) (b : Code Y n) : Code (X × Y) (m*n) where
  rank p :=
    let x := a.rank p.1
    let y := b.rank p.2
    ⟨x.val + m*y.val,by
      have := Nat.mul_le_mul_left m y.isLt
      rw [Nat.mul_succ] at this
      omega⟩
  read i :=
    have pos : 0 < m := Nat.pos_of_ne_zero (by intro e; have := i.isLt; simp [e] at this)
    (a.read ⟨i.val % m,Nat.mod_lt _ pos⟩,
     b.read ⟨i.val / m,(Nat.div_lt_iff_lt_mul pos).mpr (by simpa only [Nat.mul_comm n m] using i.isLt)⟩)
  left := by
    rintro ⟨x,y⟩
    have l : (a.rank x).val < m := (a.rank x).isLt
    have p : 0 < m := by omega
    simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,Nat.add_mul_div_left _ _ p,
      Nat.div_eq_of_lt l,a.left,b.left]
  right := by
    intro i
    apply Fin.ext
    simp only [a.right,b.right,Nat.mod_add_div]

def array (a : Code X m) : (k : Nat) → Code (Fin k → X) (m^k)
  | 0 => {
      rank := fun _ => ⟨0,by simp⟩
      read := fun _ i => Fin.elim0 i
      left := fun _ => by funext i; exact Fin.elim0 i
      right := fun i => by apply Fin.ext; simp; omega }
  | k+1 =>
    let parts := pair a (array a k)
    let size : m^(k+1) = m*m^k := by rw [Nat.pow_succ,Nat.mul_comm]
    { rank := fun x => (parts.rank (x 0,fun i => x i.succ)).cast size.symm
      read := fun i =>
        let w := parts.read (i.cast size)
        Fin.cases w.1 w.2
      left := by
        intro x
        simp only [Fin.cast_cast,Fin.cast_refl,id_eq,parts.left]
        funext i
        cases i using Fin.cases <;> rfl
      right := by
        intro i
        change (parts.rank (parts.read (i.cast size))).cast size.symm = _
        rw [parts.right]
        rfl }

theorem count (a : Code X m) (b : Code Y n) (f : X → Y)
    (inj : ∀ x y, f x = f y → x = y) : m ≤ n := by
  let send := fun i => b.rank (f (a.read i))
  have unique : ((List.finRange m).map send).Nodup := by
    refine List.pairwise_map.mpr ((List.nodup_finRange _).imp ?_)
    intro i j ne eq
    have same := congrArg b.read eq
    simp only [send,b.left] at same
    apply ne
    simpa only [a.right] using congrArg a.rank (inj _ _ same)
  have bound := unique.length_le_of_subset
    (l₂ := List.finRange n) (fun {i} _ => List.mem_finRange i)
  simpa only [List.length_finRange,List.length_map] using bound

end Code
end Accelerando.Census
