import Accelerando.Specs.Prefix
import Accelerando.Bounds.ReadWindow

namespace Accelerando.Scan

/-- Visit full windows in increasing order. The ragged last window
    slides left just enough to stay in bounds. Offsets are relative. -/
inductive Sweep (w n i : Nat) : Nat → List Nat → Prop where
  | hit {p} : i < p+w → Sweep w n i p [p]
  | miss {p} : p+w ≤ i → p+w = n → Sweep w n i p [p]
  | next {p tail} : p+w ≤ i → p+w < n →
      Sweep w n i (min (p+w) (n-w)) tail → Sweep w n i p (p::tail)

variable {w n i p base : Nat} {ps : List Nat}

theorem FirstAt.block {hit : Byte → Bool} {x : Memory} (h : FirstAt hit base n x i)
    (before : p ≤ i) (fits : p+w ≤ n) :
    FirstAt hit (base+p) w x (min w (i-p)) := by
  refine ⟨by omega,?_,?_⟩
  · intro j lt
    rw [Nat.add_assoc]
    exact h.clean _ (by omega)
  · intro lt
    rw [Nat.add_assoc,show p + min w (i-p) = i by omega]
    exact h.found (by omega)

namespace Sweep

theorem existsFrom {p : Nat} (pos : 0 < w) (fits : p+w ≤ n) (i : Nat) :
    ∃ path, Sweep w n i p path := by
  by_cases found : i < p+w
  · exact ⟨_,.hit found⟩
  by_cases last : p+w = n
  · exact ⟨_,.miss (by omega) last⟩
  obtain ⟨path,h⟩ := existsFrom (p := min (p+w) (n-w)) pos (by omega) i
  exact ⟨_,.next (by omega) (by omega) h⟩
termination_by n-p
decreasing_by omega

theorem covers (s : Sweep w n i p ps) (base : Nat) :
    ∀ j, p ≤ j → j < extent n i →
      ∃ addr ∈ ps.map (base+·), addr ≤ base+j ∧ base+j < addr+w := by
  induction s with
  | @hit p | @miss p =>
    intro j _ lt
    unfold extent at lt
    exact ⟨base+p,by simp,by omega,by omega⟩
  | @next p _ _ _ _ ih =>
    intro j hp lt
    rw [List.map_cons]
    by_cases done : j < p+w
    · exact ⟨base+p,by simp,by omega,by omega⟩
    obtain ⟨a,ha,b⟩ := ih j (by omega) lt
    exact ⟨a,List.mem_cons_of_mem _ ha,b⟩

private theorem lastCount {k : Nat} (pos : 0 < w)
    (cursor : p = min (k*w) (n-w)) (hi : k*w ≤ i) (lt : k*w < n)
    (endOfScan : i < p+w ∨ p+w = n) : pressure (extent n i) w = k+1 := by
  unfold pressure extent
  apply Nat.div_eq_of_lt_le
  · rw [Nat.succ_mul]; omega
  · rw [Nat.succ_mul, Nat.succ_mul]; omega

private theorem remaining (s : Sweep w n i p ps) (pos : 0 < w)
    (fits : w ≤ n) {k : Nat} (cursor : p = min (k*w) (n-w))
    (hi : k*w ≤ i) (lt : k*w < n) : pressure (extent n i) w = k + ps.length := by
  induction s generalizing k with
  | hit h => exact lastCount pos cursor hi lt (.inl h)
  | miss _ h => exact lastCount pos cursor hi lt (.inr h)
  | next _ _ _ ih =>
    have := ih (k := k+1) (by rw [Nat.succ_mul]; omega)
      (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
    rw [List.length_cons]; omega

theorem length (s : Sweep w n i 0 ps) (pos : 0 < w) (fits : w ≤ n) :
    ps.length = pressure (extent n i) w := by
  simpa using (s.remaining pos fits (k := 0) (by simp) (by simp) (by simp; omega)).symm

theorem tight (s : Sweep w n i 0 ps) (base : Nat) (pos : 0 < w) (fits : w ≤ n) :
    ReadWindow.Tight w base (extent n i) (ps.map (base+·)) :=
  ⟨fun j lt => s.covers base j (Nat.zero_le _) lt,
   (List.length_map ..).trans (s.length pos fits)⟩

end Sweep
end Accelerando.Scan
