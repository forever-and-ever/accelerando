import Accelerando.Bounds.Density
import Accelerando.Bounds.Embargo

namespace Accelerando.Embargo
open Census
variable {q n p : Nat} {book : Book q n}

def Hit (book : Book q n) (a : Word q n) := ∃ i, a i ∈ book i

theorem column (xs : List (Fin n)) (i : Fin q) :
    Density (fun a : Word q n => a i ∈ xs) (n^q) xs.length n := by
  intro m f inj inside
  have member (j : Fin m) : ∃ k, xs.get k = f j i := by
    simpa only [List.mem_iff_get] using inside j
  let send (x : Fin m × Fin n) : Word q n × Fin xs.length :=
    (fun z => if z = i then x.2 else f x.1 z, (member x.1).choose)
  refine Code.count ((Code.index m).pair (Code.index n))
    (((Code.index n).array q).pair (Code.index xs.length)) send ?_
  rintro ⟨x,v⟩ ⟨y,w⟩ eq
  obtain ⟨labels,slot⟩ := Prod.mk.inj eq
  apply Prod.ext
  · apply inj
    funext j
    by_cases same : j = i
    · subst j
      exact (member x).choose_spec.symm.trans
        ((congrArg xs.get slot).trans (member y).choose_spec)
    simpa only [if_neg same] using congrFun labels j
  simpa only [if_true] using congrFun labels i

theorem windfall (book : Book q n) :
    Density (Hit book) (n^q) (price book) n := by
  have lemma1 (ys : List (Fin q)) :
      Density (fun a : Word q n => ∃ i ∈ ys, a i ∈ book i)
        (n^q) (demand (fun i => (book i).length) ys) n := by
    induction ys with
    | nil =>
      intro m f _ hit
      cases m with
      | zero => simp
      | succ m => simpa using hit 0
    | cons y ys ih =>
      rw [show demand (fun i => (book i).length) (y::ys) = (book y).length +
        demand (fun i => (book i).length) ys by simp [demand]]
      exact ((column (book y) y).union ih).narrow (by
        rintro a ⟨i,h,k⟩
        obtain rfl|h := List.mem_cons.mp h
        · exact .inl k
        exact .inr ⟨_,h,k⟩)
  exact (lemma1 (List.finRange q)).narrow fun _ ⟨i,h⟩ => ⟨i,List.mem_finRange _,h⟩

/-- No bound on the address of a guess or on how it was selected.
    Only the range of distinguishable outcomes matters. -/
def ledger (guess : Fin q → Fin p → Fin n) : Book q n :=
  fun i => (List.finRange p).map (guess i)

theorem balance (guess : Fin q → Fin p → Fin n) : price (ledger guess) = q*p := by
  simp [price,ledger,demand,List.map_const',List.sum_replicate_nat]

theorem misses (guess : Fin q → Fin p → Fin n) (small : p < n) :
    ∃ a, ¬ Hit (ledger guess) a := by
  obtain ⟨a,h⟩ := choose (by omega) (ledger guess)
  refine ⟨a,?_⟩
  rintro ⟨i,m⟩
  have := h i m
  simp [ledger] at this
  omega

theorem charged {a : Word q n} {fee : Nat} (no : ¬ Hit book a)
    (paid : List (Fin q)) (limit : paid.length ≤ fee)
    (covered : ∀ i, i ∈ paid ∨ a i ∈ book i) : q ≤ fee := by
  have le : List.finRange q ⊆ paid := fun i _ =>
    (covered i).resolve_right fun h => no ⟨_,h⟩
  simpa only [List.length_finRange] using Nat.le_trans
    ((List.nodup_finRange q).length_le_of_subset le) limit

end Accelerando.Embargo
