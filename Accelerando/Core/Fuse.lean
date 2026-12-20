import Std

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
variable {A I J : Type} (f : Fuse A)

theorem right (x : A) : f.mix x f.unit = x := (f.comm _ _).trans (f.neutral _)

def gather (v : I → A) : List I → A
  | [] => f.unit
  | i::is => f.mix (v i) (gather v is)

theorem append (v : I → A) (xs ys : List I) :
    f.gather v (xs ++ ys) = f.mix (f.gather v xs) (f.gather v ys) := by
  induction xs with
  | nil => exact (f.neutral _).symm
  | cons i xs ih => simp only [List.cons_append,gather,ih,f.assoc]

theorem map (v : I → A) (u : J → I) (xs : List J) :
    f.gather v (xs.map u) = f.gather (v ∘ u) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.map_cons,gather,gather,ih]; rfl

theorem perm (v : I → A) {xs ys : List I} (p : xs.Perm ys) :
    f.gather v xs = f.gather v ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [gather,gather,ih]
  | swap => simp only [gather,← f.assoc]; rw [f.comm (v _) (v _)]
  | trans _ _ ih jh => exact ih.trans jh

theorem columns (a b : J → A) (ys : List J) :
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

end Fuse
end Accelerando
