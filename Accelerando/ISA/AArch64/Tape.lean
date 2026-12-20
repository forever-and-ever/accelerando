import Accelerando.ISA.AArch64.Transcript

namespace Accelerando.AArch64.Anvil
open Spur

variable {n c : Nat} {V S A B Y : Type} {x y : Input n c V} {p : Code n c V S A B} {r : File S}

def Read.Sealed (g : Read n c V S) :=
  ∀ b a i a' i' data, g.take b a i data = g.take b a' i' data

def Sealed : Code n c V S A B → Prop
  | .ret _ => True
  | .test _ _ _ next => ∀ b, Sealed (next b)
  | .op _ next | .fuse _ next => Sealed next
  | .load g next => g.Sealed ∧ Sealed next

def space : Block.Form → Nat
  | .single => 1
  | .pair | .wide => 2
  | _ => 0

def traffic (es : List (Event n c)) := (es.map (fun e => space e.form)).sum

def Tight (es : List (Event n c)) :=
  ∀ j, (fetched j es).length = traffic es

theorem slots (p : Code n c V S A B) (x : Input n c V) (r : File S) (j : Fin c) :
    (fetched j (run x p r).path).length ≤ traffic (run x p r).path := by
  induction p generalizing r with
  | ret => exact Nat.le_refl _
  | load g next ih =>
    have budget : g.kind.width false + g.kind.width true = space g.kind.form := by
      cases g.kind <;> rfl
    have tail := ih (g.step x r)
    simp only [run,Execution.prepend,fetched,List.flatMap_cons,List.length_append,
      Read.event,Read.select,List.length_take,traffic,List.map_cons,List.sum_cons] at tail ⊢
    omega
  | op g next ih =>
    have cap := ih (g.step r)
    cases eq : g.vector <;>
      simpa [run,Execution.prepend,Gate.event,eq,space,fetched,traffic] using cap
  | fuse g next ih => simpa [run,Execution.prepend,Compound.event,fetched,space,traffic] using ih (g.step r)
  | test a b pick next ih => simpa [run,Execution.prepend,fetched,space,traffic] using ih (pick (r a) (r b)) r

def visits (x : Input n c V) (p : Code n c V S A B) (r : File S) (j : Fin c) :=
  (fetched j (run x p r).path).map (x j)

def tape (p : Code n c V S A B) (r : File S) (x : Input n c V) : Input n c V :=
  fun j i => (visits x p r j)[i.val]?.getD (x j i)

structure Once (p : Code n c V S A B) (r : File S) (x : Input n c V) : Prop where
  used : traffic (run x p r).path = n
  full : Tight (run x p r).path
  order : ∀ j, (List.finRange n).Perm (fetched j (run x p r).path)

private theorem fill {I : Type} {xs ys : List I}
    (free : xs.Nodup) (cover : xs ⊆ ys) (count : ys.length ≤ xs.length) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have empty : ys = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero count)
    rw [empty]
  | cons i xs ih =>
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (cover List.mem_cons_self)
    have h := List.nodup_cons.mp free
    have tail : xs ⊆ l ++ r := by
      intro j mem
      have hit := cover (List.mem_cons_of_mem _ mem)
      have ne : j ≠ i := fun eq => h.1 (eq ▸ mem)
      simpa [ne] using hit
    have perm := ih h.2 tail (by simp only [List.length_append,List.length_cons] at count ⊢; omega)
    exact (List.Perm.cons i perm).trans List.perm_middle.symm

theorem once (col : Fin c) (varies : ∀ a : V, ∃ b, a ≠ b) (answer : S → Y)
    (useful : Puncture.Recovers (fun x => answer (run x p r).value))
    (cap : traffic (run x p r).path ≤ n) : Once p r x := by
  have perm (j) := fill (List.nodup_finRange _) (inspected p r j varies answer useful x)
    (by rw [List.length_finRange]; exact Nat.le_trans (slots p x r j) cap)
  have hits (j) : (fetched j (run x p r).path).length = n := by
    rw [← (perm j).length_eq,List.length_finRange]
  have used := Nat.le_antisymm cap (Nat.le_trans (Nat.le_of_eq (hits col).symm) (slots p x r col))
  exact ⟨used,fun j => (hits j).trans used.symm,perm⟩

theorem mandatory (col : Fin c) (varies : ∀ a : V, ∃ b, a ≠ b) (answer : S → Y)
    (useful : Puncture.Recovers (fun x => answer (run x p r).value)) (x) :
    n ≤ traffic (run x p r).path := by
  by_cases cap : traffic (run x p r).path ≤ n
  · exact Nat.le_of_eq (once col varies answer useful cap).used.symm
  omega

theorem Once.contents (h : Once p r x) (j) :
    (List.finRange n).map (tape p r x j) = visits x p r j := by
  have count : (visits x p r j).length = n := by
    rw [visits,List.length_map,h.full,h.used]
  apply List.ext_getElem (by rw [List.length_map,List.length_finRange,count])
  intro i left right
  simp only [List.getElem_map,List.getElem_finRange,tape,Fin.val_cast,List.getElem?_eq_getElem right,Option.getD_some]

theorem Once.shuffle (h : Once p r x) (j) :
    ((List.finRange n).map (x j)).Perm ((List.finRange n).map (tape p r x j)) := by
  rw [h.contents]
  exact (h.order j).map _

private theorem follows (p : Code n c V S A B) (r : File S)
    (same : ∀ j, visits x p r j = visits y p r j) :
    (run x p r).path = (run y p r).path := by
  induction p generalizing r with
  | ret => rfl
  | load g next ih =>
    simp only [visits,run,Execution.prepend,fetched,List.flatMap_cons,List.map_append] at same
    have split (j) := List.append_inj (same j) (by simp)
    have head (b j) : ((g.event r).rows b j).map (x j) = ((g.event r).rows b j).map (y j) := by
      have both := List.append_inj (split j).1 (by simp)
      cases b
      · exact both.1
      exact both.2
    have done : g.step x r = g.step y r := by
      unfold Read.step
      congr 1
      funext b
      apply congrArg
      exact funext (head b)
    simp only [run,Execution.prepend,← done]
    exact congrArg (List.cons _) (ih _ (fun j => by
      have := (split j).2
      rw [← done] at this
      exact this))
  | op g next ih | fuse g next ih =>
    simp only [run,Execution.prepend]
    exact congrArg (List.cons _) (ih _ same)
  | test a b pick next ih =>
    simp only [run,Execution.prepend]
    exact congrArg (List.cons _) (ih _ _ same)

/-- Recover the original ordering by replaying the addressing decisions. -/
theorem Once.unique (h : Once p r x) (k : Once p r y) (same : tape p r x = tape p r y) :
    x = y := by
  have eq (j) : visits x p r j = visits y p r j := by rw [← h.contents,← k.contents,same]
  have path := follows p r eq
  funext j i
  have row := eq j
  rw [visits,visits,← path] at row
  exact List.map_inj_left.mp row i ((h.order j).subset (List.mem_finRange i))

end Accelerando.AArch64.Anvil
