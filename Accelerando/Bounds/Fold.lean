import Accelerando.Core.Fuse
import Accelerando.Bounds.Puncture

namespace Accelerando.Fuse
open Puncture
variable {A V : Type} {n c : Nat} (f : Fuse A)

/-- Select a single missing term from each column. -/
private theorem rest (p : Fin n) :
    ∃ xs : List (Fin n), (List.finRange n).Perm (p::xs) ∧ p ∉ xs := by
  obtain ⟨l,r,h⟩ := List.mem_iff_append.mp (List.mem_finRange p)
  have eq : (List.finRange n).Perm (p::(l++r)) := h ▸ List.perm_middle
  exact ⟨_,eq,(List.nodup_cons.mp (eq.nodup_iff.mp (List.nodup_finRange _))).1⟩

theorem recovers (cancel : ∀ a b c, f.mix a c = f.mix b c → a = b)
    (place : Fin c → V → A) (order : List (Fin c))
    (pack : (Fin c → V) → A)
    (expand : ∀ v, pack v = f.gather (fun j => place j (v j)) order)
    (unique : ∀ x y, pack x = pack y → x = y) :
    Recovers (fun x : Board n c V =>
      f.gather (fun i => pack (fun j => x j i)) (List.finRange n)) := by
  intro h x y visible same
  let xs := fun j => Classical.choose (rest (h j))
  have law := fun j => Classical.choose_spec (rest (h j))
  let holes := fun (u : Board n c V) j => u j (h j)
  let publicPart := fun j => f.gather (fun i => place j (x j i)) (xs j)
  have split (u : Board n c V) (visible' : Outside h x u) :
      f.gather (fun i => pack (fun j => u j i)) (List.finRange n) =
        f.mix (pack (holes u)) (f.gather publicPart order) := by
    simp only [expand]
    rw [f.transpose (fun i j => place j (u j i)),← f.columns]
    suffices eq : (fun j => f.gather (fun i => place j (u j i)) (List.finRange n)) =
        (fun j => f.mix (place j (holes u j)) (publicPart j)) from congrArg (f.gather · order) eq
    funext j
    rw [f.perm _ (law j).1,gather]
    congr 1
    change f.gather _ (xs j) = f.gather _ (xs j)
    have cells : ∀ i ∈ xs j, place j (u j i) = place j (x j i) := by
      intro i mem
      have notin : h j ∉ xs j := (law j).2
      exact congrArg _ (visible' j i (fun e => notin (e ▸ mem))).symm
    generalize xs j = ys at cells ⊢
    induction ys with
    | nil => rfl
    | cons i ys ih =>
      rw [gather,gather,cells i (.head _),ih (fun k m => cells k (.tail _ m))]
  dsimp only at same
  rw [split x (fun _ _ _ => rfl),split y visible] at same
  have missing := unique _ _ (cancel _ _ _ same)
  funext j i
  by_cases p : i = h j
  · subst i; exact congrFun missing j
  exact visible j i p

end Accelerando.Fuse
