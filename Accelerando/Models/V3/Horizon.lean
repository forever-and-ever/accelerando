import Accelerando.Models.V3.Oracle
import Accelerando.Bounds.Envelope

namespace Accelerando.V3.Anvil
open AArch64.Anvil Spur

abbrev Wire (S A : Type) := Expr 16 8 (BitVec 8) S Ports A

variable {S A : Type} {t : Table 16} {e : Wire S A} {j : Fin 8}
    {d k : Nat}

def Table.support (t : Table 16) (e : Wire S A) (j : Fin 8) :=
  (e.exposed 0).flatMap (t.visible j)

theorem covered (h : Issued t d k) (early : e.ready t.reply ≤ 6) :
    t.support e j ⊆ t.first j 3 := by
  intro i mem
  obtain ⟨p,live,hit⟩ := List.mem_flatMap.mp mem
  have due := Expr.observed t.reply e p live
  exact Table.first_wave (p := p) h (by decide) (by omega) hit

theorem blank (short : e.ready t.reply < 4) : t.support e j = [] := by
  have none : e.exposed 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p mem
    have := Expr.observed t.reply e p mem
    have floor := t.minimum p
    omega
  simp only [Table.support,none,List.flatMap_nil]

private theorem serial {p : Ports} {a b : Wire S A} {pick take}
    (short : (Expr.read p a b pick take).ready t.reply ≤ 7) :
    (t.support (Expr.read p a b pick take) j).length ≤ 1 := by
  rw [Expr.ready] at short
  have l := blank (j := j) (t := t) (e := a) (by omega)
  have r := blank (j := j) (t := t) (e := b) (by omega)
  simp only [Table.support] at l r ⊢
  rw [Expr.exposed,List.flatMap_cons,List.flatMap_append,l,r,List.append_nil,List.append_nil]
  exact t.alone j p (fun wide => by have := Table.large wide; omega)

theorem single (short : e.ready t.reply ≤ 4) : (t.support e j).length ≤ 1 := by
  cases e with
  | read => exact serial (by omega)
  | lit => exact Nat.zero_le _
  | gate l r a b h f =>
    rw [Expr.ready] at short
    have empty (u : Wire S A) (h : u.ready t.reply < 4) :
        (u.exposed 0).flatMap (t.visible j) = [] := blank h
    simp only [Table.support,Expr.exposed,List.flatMap_append,
      empty l (by omega),empty r (by omega),empty a (by omega),empty b (by omega)]
    exact Nat.zero_le _

theorem seventh (h : Issued t d k) (early : e.ready t.reply ≤ 7) :
    t.support e j ⊆ t.first j 3 ∨ (t.support e j).length ≤ 1 := by
  cases e with
  | read => exact .inr (serial early)
  | lit => exact .inr (Nat.zero_le _)
  | gate l r a b f g =>
    rw [Expr.ready] at early
    left
    simp only [Table.support,Expr.exposed,List.flatMap_append]
    simp only [List.append_subset]
    exact ⟨⟨covered (e := a) h (by omega),covered (e := b) h (by omega)⟩,
      covered (e := l) h (by omega),covered (e := r) h (by omega)⟩

theorem eighth (h : Issued t d k) (cap : k ≤ 4) (early : e.ready t.reply ≤ 8) :
    ∃ xs : List (Fin 16), t.support e j ⊆ xs ∧ xs.length ≤ 15 := by
  cases e with
  | lit => exact ⟨[],List.Subset.refl _,by decide⟩
  | read p a b pick take =>
    rw [Expr.ready] at early
    refine ⟨_,List.Subset.refl _,?_⟩
    simp only [Table.support,Expr.exposed,List.flatMap_cons,List.flatMap_append,List.length_append]
    have l := single (j := j) (t := t) (e := a) (by omega)
    have r := single (j := j) (t := t) (e := b) (by omega)
    unfold Table.support at l r
    have := t.counted j p
    omega
  | gate l r a b f g =>
    rw [Expr.ready] at early
    let args := [t.support a j,t.support b j,t.support l j,t.support r j]
    have shape : ∀ xs ∈ args, xs ⊆ t.first j 3 ∨ xs.length ≤ 1 := by
      simp [args]
      exact ⟨seventh h (by omega),seventh h (by omega),seventh h (by omega),seventh h (by omega)⟩
    obtain ⟨ys,holds,size⟩ := envelope shape
    refine ⟨ys,?_,?_⟩
    · simpa [args,Table.support,Expr.exposed] using holds
    have := h.bound j (ticks := 3) (by decide)
    have count : args.length = 4 := rfl
    omega

theorem no_support {x : Record} (h : Issued t d k) (cap : k ≤ 4)
    (early : e.ready t.reply ≤ 8) : Puncture.Free (e.fence x t.served 0) := by
  intro col
  obtain ⟨ys,sub,count⟩ := eighth (j := col) h cap early
  apply Classical.byContradiction
  intro full
  have all : List.finRange 16 ⊆ ys := by
    intro i _
    have hit : e.fence x t.served 0 col i := Classical.byContradiction fun no => full ⟨i,no⟩
    obtain ⟨p,live,mem⟩ := hit
    apply sub
    apply List.mem_flatMap.mpr
    refine ⟨p,?_,mem⟩
    rw [Expr.scope _ x]
    exact List.mem_append.mp live
  have bound := (List.nodup_finRange _).length_le_of_subset all
  rw [List.length_finRange] at bound
  omega

end Accelerando.V3.Anvil
