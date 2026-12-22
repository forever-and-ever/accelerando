import Accelerando.Models.V3.Shelf
import Accelerando.Models.V3.Gall

namespace Accelerando.V3.Anvil
open AArch64.Anvil Spur

namespace Table
def rows (t : Table 16) (j : Fin 8) (i : Nat) := t.visible j (i,false) ++ t.visible j (i,true)

theorem cargo (t : Table 16) (j : Fin 8) (xs : List Nat) :
    (xs.flatMap (t.rows j)).length ≤ 2*xs.length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have both := Nat.add_le_add (t.size j (i,false)) (t.size j (i,true))
    have cap : Scalar.width (t.form i) false + Scalar.width (t.form i) true ≤ 2 := by
      cases t.form i <;> decide
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    dsimp only at both
    rw [rows,List.length_append]
    omega
end Table

variable {S : Type} {t : Table 16} {x : Record} {e : Wire S (Fin 8)}
    {k d f : Nat}

theorem origin (jobs : Issued t f k) (rate : k ≤ 4)
    (early : e.ready t.reply ≤ 10)
    (full : ¬Puncture.Free (e.fence x t.served 0)) : generated e := by
  cases e with
  | gate => trivial
  | lit =>
    apply full
    exact no_support jobs rate (by rw [Expr.ready]; omega)
  | read p a b l r =>
    rw [Expr.ready] at early
    apply full
    intro j
    apply Classical.byContradiction
    intro no
    have all : List.finRange 16 ⊆ t.visible j p ++ t.first j 3 := by
      intro i _
      have hit : (Expr.read p a b l r).fence x t.served 0 j i :=
        Classical.byContradiction fun h => no ⟨_,h⟩
      obtain ⟨z,seen,yes⟩ := (Expr.reach ..).mp hit
      simp only [Expr.exposed,List.mem_cons,List.mem_append] at seen
      rcases seen with rfl|left|right
      · exact List.mem_append_left _ yes
      · exact List.mem_append_right _ (covered (e := a) jobs (by omega)
          (List.mem_flatMap.mpr ⟨_,left,yes⟩))
      exact List.mem_append_right _ (covered (e := b) jobs (by omega)
        (List.mem_flatMap.mpr ⟨_,right,yes⟩))
    have total := (List.nodup_finRange _).length_le_of_subset all
    rw [List.length_finRange,List.length_append] at total
    have := jobs.bound j (ticks := 3) (by decide)
    have cells := t.counted j p
    omega

abbrev first (p : Contender 16 S) (r : File S) (x : Record) (m : Nat) :=
  skim m x p 0 (Expr.lit ∘ r)

theorem payload_size {p : Contender 16 S} {r : File S} {m : Nat}
    (jobs : Issued t f k)
    (early : ((compile p r).output x).ready t.reply ≤ d)
    (late : ∀ i slot, t.slots[i]? = some slot → m ≤ i → d ≤ slot.start)
    (full : ¬Puncture.Free (((compile p r).output x).fence x t.served 0)) :
    ∃ j, 16 ≤ ((first p r x m).loads.flatMap (t.rows j)).length := by
  apply Classical.byContradiction
  intro short
  apply full
  intro j
  apply Classical.byContradiction
  intro no
  have all : List.finRange 16 ⊆ (first p r x m).loads.flatMap (t.rows j) := by
    intro i _
    have hit : ((compile p r).output x).fence x t.served 0 j i :=
      Classical.byContradiction fun h => no ⟨_,h⟩
    obtain ⟨port,seen,yes⟩ := (Expr.reach ..).mp hit
    rw [Cone.Tree.radius] at seen
    obtain ⟨slot,paid,stamp⟩ := Table.slot jobs (p := port) (j := j) yes
    have clock := Nat.le_trans (Expr.observed _ _ port seen) early
    have pos : 0 < Scalar.delay (t.form port.1) := by cases t.form port.1 <;> decide
    have soon : port.1 < m := Nat.lt_of_not_ge (fun more => by
      have := late port.1 slot paid more
      omega)
    have names : port.1 ∈ (first p r x m).loads := by
      rcases recorded (k := m) p seen with ⟨u,old⟩|after|member
      · contradiction
      · omega
      exact member
    refine List.mem_flatMap.mpr ⟨port.1,names,?_⟩
    cases port with
    | mk a z =>
      cases z
      · exact List.mem_append_left _ yes
      exact List.mem_append_right _ yes
  have count := (List.nodup_finRange _).length_le_of_subset all
  rw [List.length_finRange] at count
  exact short ⟨j,count⟩

theorem box {p : Contender 16 S} {r : File S} {m : Nat}
    (jobs : Issued t f k)
    (early : ((compile p r).output x).ready t.reply ≤ d)
    (late : ∀ i slot, t.slots[i]? = some slot → m ≤ i → d ≤ slot.start)
    (full : ¬Puncture.Free (((compile p r).output x).fence x t.served 0)) :
    8 ≤ (first p r x m).loads.length := by
  obtain ⟨j,count⟩ := payload_size jobs early late full
  have := t.cargo j (first p r x m).loads
  omega

end Accelerando.V3.Anvil
