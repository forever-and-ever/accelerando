import Accelerando.Core.Stencil

namespace Accelerando.Stencil

def Band (p : Nat → Prop) (a width : Nat) := ∀ j < width, p (a+j)

variable {α : Type} {p : Nat → Prop} {a b n w : Nat}

theorem cover (left : a ≤ b) (right : b ≤ a+w) :
    (Band p 0 b ∧ Band p a w) ↔ Band p 0 (a+w) := by
  simp only [Band,Nat.zero_add]
  constructor
  · rintro ⟨known,region⟩ i hi
    by_cases early : i < b
    · exact known i early
    simpa only [Nat.add_sub_of_le (by omega : a ≤ i)] using region (i-a) (by omega)
  · intro all
    exact ⟨fun j hj => all j (by omega),fun j hj => all _ (by omega)⟩

theorem adjacent : (Band p a n ∧ Band p (a+n) w) ↔ Band p a (n+w) := by
  simp only [Band,Nat.add_assoc]
  constructor
  · rintro ⟨lo,hi⟩ i h
    by_cases lt : i < n
    · exact lo i lt
    simpa only [Nat.add_sub_of_le (by omega : n ≤ i)] using hi (i-n) (by omega)
  · intro all
    exact ⟨fun j hj => all j (by omega),fun j hj => all _ (by omega)⟩

/-- All positions outside the open work interval have been checked.
    The endpoints may cross after any step. -/
def Rim (ok : Nat → Prop) (start stop left right : Nat) :=
  ∀ i, start ≤ i → i < stop → (i < left ∨ right ≤ i) → ok i

theorem Rim.close {l r : Nat} (rim : Rim p a b l r) (met : r ≤ l) :
    Band p a (b-a) :=
  fun j hj => rim _ (by omega) (by omega) (by omega)

theorem Rim.advance {l r : Nat} (rim : Rim p a b l r)
    (lo : Band p l w) (hi : Band p (r-w) w) :
    Rim p a b (l+w) (r-w) := by
  intro i pos small near
  by_cases old : i < l ∨ r ≤ i
  · exact rim _ pos small old
  rcases near with left|right
  · simpa only [Nat.add_sub_of_le (by omega : l ≤ i)] using lo (i-l) (by omega)
  simpa only [Nat.add_sub_of_le right] using hi (i-(r-w)) (by omega)

theorem trailing {test : Past α → α → Prop} {done : Past α → Prop}
    (stop : α) (endTest : ∀ h, test h stop ↔ done h)
    (still : ∀ h, done h → done (push h stop)) (xs : List α) (n : Nat) (h : Past α) :
    Accepts test done h (xs ++ List.replicate n stop) ↔ Accepts test done h xs := by
  have tail (g : Past α) : Accepts test done g (List.replicate n stop) ↔ done g := by
    induction n generalizing g with
    | zero => exact nil
    | succ n ih =>
      rw [List.replicate_succ,cons,endTest,ih]
      exact ⟨And.left,fun q => ⟨q,still g q⟩⟩
  rw [join,tail]
  rfl

def pad (endmark : α) (n : Nat) (v : Nat → α) (i : Nat) :=
  if i < n then v i else endmark

theorem padded {v : Nat → α} {x : α} (le : n ≤ w) :
    block w (pad x n v) = block n v ++ List.replicate (w-n) x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [block,List.ofFn_add,Nat.add_sub_cancel_left]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact if_pos i.isLt
  · apply List.ext_getElem
    · simp
    intro i _ _
    simp [pad]
    omega

end Accelerando.Stencil
