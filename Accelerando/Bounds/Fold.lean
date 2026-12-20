import Accelerando.Bounds.Puncture

namespace Accelerando

/-- Gather contributions in any order. Cancellation is only needed
    for recovery, not for compiling trees. -/
structure Fuse (A : Type) where
  unit : A
  mix : A → A → A
  neutral : ∀ x, mix unit x = x
  assoc : ∀ a b c, mix (mix a b) c = mix a (mix b c)
  comm : ∀ a b, mix a b = mix b a

namespace Fuse
open Puncture
variable {A I J V : Type} {n c : Nat} (f : Fuse A)

theorem right (x : A) : f.mix x f.unit = x := (f.comm _ _).trans (f.neutral _)

def gather (v : I → A) : List I → A
  | [] => f.unit
  | i::is => f.mix (v i) (gather v is)

theorem append (v : I → A) (xs ys : List I) :
    f.gather v (xs ++ ys) = f.mix (f.gather v xs) (f.gather v ys) := by
  induction xs with
  | nil => exact (f.neutral _).symm
  | cons i xs ih => simp only [List.cons_append,gather,ih,f.assoc]

theorem perm (v : I → A) {xs ys : List I} (p : xs.Perm ys) :
    f.gather v xs = f.gather v ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [gather,gather,ih]
  | swap => simp only [gather,← f.assoc]; rw [f.comm (v _) (v _)]
  | trans _ _ ih jh => exact ih.trans jh

private theorem columns (a b : J → A) (ys : List J) :
    f.gather (fun j => f.mix (a j) (b j)) ys =
      f.mix (f.gather a ys) (f.gather b ys) := by
  induction ys with
  | nil => exact (f.neutral _).symm
  | cons j ys ih =>
    simp only [gather,ih,f.assoc]
    rw [← f.assoc (b j),f.comm (b j),f.assoc]

theorem transpose (v : I → J → A) (xs : List I) (ys : List J) :
    f.gather (fun i => f.gather (v i) ys) xs =
      f.gather (fun j => f.gather (fun i => v i j) xs) ys := by
  induction xs with
  | nil =>
    simp only [gather]
    induction ys with
    | nil => rfl
    | cons j ys ih => rw [gather,f.neutral,← ih]
  | cons _ _ ih => simp only [gather,ih,f.columns]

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

end Fuse
end Accelerando
