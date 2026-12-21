import Accelerando.Bounds.Paint

namespace Accelerando.Paint
variable {K V P I : Type}

private theorem count (xs : List I) : demand (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    omega

theorem picket {p : Paint K V P} {x y : K → V} {patches : List P}
    (cover : p.Covers x y patches) (addr : I → K) (keys : List I)
    (unique : keys.Nodup) (cost : ∀ j, 0 < p.price j)
    (due : ∀ i ∈ keys, x (addr i) ≠ y (addr i) ∧ ¬p.exempt (addr i) (y (addr i)))
    (separate : ∀ j i k, p.reaches j (addr i) → p.reaches j (addr k) → i = k) :
    keys.length ≤ demand p.price patches := by
  classical
  let price (i : I) (j : P) := if p.reaches j (addr i) then 1 else 0
  have law : p.Packing addr keys (fun _ => 1) price := by
    refine ⟨fun i _ j h => by simp [price,h],?_⟩
    intro j
    refine Nat.le_trans ?_ (cost j)
    apply demand_embed (ys:=[()]) (g:=fun _ => 1) (fun _ => ()) unique
    · intro i _ _
      simp [price];split <;> decide
    intro i _ h k _ g _
    by_cases a : p.reaches j (addr i)
    · by_cases b : p.reaches j (addr k)
      · exact separate j i k a b
      simp [price,b] at g
    simp [price,a] at h
  rw [← count]
  exact law.cut cover due

def windows (w : Nat) (free : V → Prop) : Paint Nat V Nat :=
  ⟨fun j k => j ≤ k ∧ k < j+w,fun _ => free,fun _ => 1⟩

/-- Alignment is irrelevant. Patches may start at any byte and overlap;
    the selected output addresses are separated by the window width. -/
theorem stride {w base : Nat} {x y : Nat → V} {free : V → Prop} {starts : List Nat}
    (cover : (windows w free).Covers x y starts) (keys : List Nat) (unique : keys.Nodup)
    (due : ∀ i ∈ keys, x (base+i*w) ≠ y (base+i*w) ∧ ¬free (y (base+i*w))) :
    keys.length ≤ starts.length := by
  rw [← count starts]
  refine picket cover (fun i => base+i*w) keys unique (fun _ => Nat.le_refl _) due ?_
  intro j i k a b
  change j ≤ base+i*w ∧ base+i*w < j+w at a
  change j ≤ base+k*w ∧ base+k*w < j+w at b
  by_cases h : i < k
  · have := Nat.mul_le_mul_right w h
    rw [Nat.succ_mul] at this
    omega
  by_cases h' : k < i
  · have := Nat.mul_le_mul_right w h'
    rw [Nat.succ_mul] at this
    omega
  omega

end Accelerando.Paint
