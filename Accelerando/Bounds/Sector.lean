import Std

namespace Accelerando

def sector {V : Type} (w : Nat) (x : Nat → V) (k : Nat) (j : Fin w) := x (k*w + j.val)

def sectors (w base n : Nat) :=
  List.range' (base / w) (if n = 0 then 0 else (base + n - 1) / w + 1 - base / w)

variable {w base n : Nat}

theorem mem_sectors (pos : 0 < w) (k : Nat) :
    k ∈ sectors w base n ↔ ∃ i : Fin n, (base + i.val) / w = k := by
  simp only [sectors, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    let s := base / w + i
    have upper : s ≤ (base+n-1)/w := by unfold s; split at hi <;> omega
    let a := max base (s*w)
    have nonempty : 0 < n := by split at hi <;> omega
    have before := (Nat.le_div_iff_mul_le pos).mp upper
    have after := (Nat.div_lt_iff_lt_mul pos).mp (show base / w < s + 1 by unfold s; omega)
    refine ⟨⟨a-base, by unfold a; omega⟩, Nat.div_eq_of_lt_le ?_ ?_⟩
    · change s*w ≤ base + (a-base)
      unfold a; omega
    · change base + (a-base) < (s+1)*w
      rw [Nat.succ_mul]; rw [Nat.succ_mul] at after
      unfold a; omega
  · rintro ⟨i,rfl⟩
    have lo := Nat.div_le_div_right (c := w) (Nat.le_add_right base i.val)
    have hi := Nat.div_le_div_right (c := w) (show base + i.val ≤ base+n-1 by omega)
    have := i.isLt
    exact ⟨(base+i.val)/w - base/w, by rw [if_neg (by omega)]; omega, by omega⟩

/-- The addresses are in execution order. Two consecutive operands
    touching the same sector pay twice. -/
def transfers (w n : Nat) (addresses : List Nat) :=
  addresses.flatMap fun a => sectors w a n

theorem transfers_le (pos : 0 < w) (short : n ≤ w) (addresses : List Nat) :
    (transfers w n addresses).length ≤ addresses.length * 2 := by
  induction addresses with
  | nil => simp [transfers]
  | cons k ks ih =>
    have split : (sectors w k n).length ≤ 2 := by
      simp only [sectors,List.length_range']
      have after := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (k / w))
      have top := (Nat.div_lt_iff_lt_mul pos).mpr
        (show k+n-1 < (k/w + 2)*w by rw [Nat.add_mul]; rw [Nat.succ_mul] at after; omega)
      split <;> omega
    simp only [transfers, List.flatMap_cons, List.length_append, List.length_cons] at *
    omega

end Accelerando
