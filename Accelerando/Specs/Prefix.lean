import Accelerando.Specs.Scan

namespace Accelerando.Scan

variable {base n i j : Nat} {hit : Byte → Bool} {x : Memory}

/-- Only the bytes up to and including the first hit can matter. -/
def extent (n i : Nat) := min n (i + 1)

structure FirstAt (hit : Byte → Bool) (base n : Nat) (x : Memory) (i : Nat) : Prop where
  bound : i ≤ n
  clean : ∀ j, j < i → hit (x (base + j)) = false
  found : i < n → hit (x (base + i)) = true

theorem least (hit : Byte → Bool) (base n : Nat) (x : Memory) :
    FirstAt hit base n x (first hit base n x) := by
  unfold first
  let p := fun i : Fin n => hit (x (base + i.val))
  constructor
  · simpa using (List.findIdx_le_length (xs := List.finRange n) (p := p))
  · intro j h
    simpa only [p, List.getElem_finRange, Fin.val_cast] using List.not_of_lt_findIdx h
  · intro h
    have l : (List.finRange n).findIdx p < (List.finRange n).length := by simpa using h
    simpa only [p, List.getElem_finRange, Fin.val_cast] using List.findIdx_getElem (w := l)

theorem FirstAt.unique (h : FirstAt hit base n x i) (k : FirstAt hit base n x j) : i = j := by
  have f := h.bound
  have g := k.bound
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact absurd (h.found (by omega)) (by simp [k.clean i lt])
  · exact eq
  · exact absurd (k.found (by omega)) (by simp [h.clean j gt])

theorem FirstAt.eq (h : FirstAt hit base n x i) : first hit base n x = i :=
  (least hit base n x).unique h

theorem FirstAt.congr (h : FirstAt hit base n x i) {y : Memory}
    (same : ∀ j, j < extent n i → x (base+j) = y (base+j)) :
    FirstAt hit base n y i := by
  have := h.bound
  refine ⟨this,?_,?_⟩
  · intro j lt
    rw [← same j (by unfold extent; omega)]
    exact h.clean j lt
  · intro lt
    rw [← same i (by unfold extent; omega)]
    exact h.found lt

/-- Padding with a matching lane makes the first inactive index the
    miss sentinel. No padding byte is part of the input. -/
theorem FirstAt.padded {w : Nat} (h : FirstAt hit base n x i) (le : n ≤ w)
    {pad : Byte} (stop : hit pad = true) :
    first hit 0 w (fun j => if j < n then x (base+j) else pad) = i := by
  have bound := h.bound
  apply FirstAt.eq
  refine ⟨by omega,?_,?_⟩
  · intro j lt
    simpa only [Nat.zero_add,if_pos (show j < n by omega)] using h.clean j lt
  · intro _
    rw [Nat.zero_add]
    split
    · exact h.found (by assumption)
    · exact stop

/-- Flip one byte's classification. At the stop itself this requires
    a nonmatching byte, not another match. -/
def FirstAt.basis (h : FirstAt hit base n x i)
    (on : ∃ b, hit b = true) (off : ∃ b, hit b = false) :
    Basis (fun m : Memory => m) (first hit base n) x where
  keys := List.range' base (extent n i)
  distinct := List.nodup_range' 1 (by decide)
  sufficient := by
    intro y same
    exact h.eq.trans (h.congr (y := y) (fun j lt => same _
      (List.mem_range'.mpr ⟨j,lt,by simp⟩))).eq.symm
  essential := by
    intro k member
    obtain ⟨j,lt,rfl⟩ := List.mem_range'.mp member
    rw [Nat.one_mul]
    obtain ⟨a,ha⟩ := on
    obtain ⟨b,hb⟩ := off
    let y : Memory := fun k => if k = base+j then (if j < i then a else b) else x k
    refine ⟨y,fun k ne => by simp [y,ne],?_⟩
    intro eq
    have next := least hit base n y
    rw [← eq,h.eq] at next
    by_cases before : j < i
    · have := next.clean _ before
      simp [y,before,ha] at this
    unfold extent at lt
    have : j = i := by omega
    subst j
    have := next.found (by omega)
    simp [y,hb] at this

end Accelerando.Scan
