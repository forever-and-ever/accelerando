import Accelerando.Models.V3.Gallery
import Accelerando.Models.V3.Sale

namespace Accelerando.V3.Anvil.Gallery
open AArch64.Anvil Words

/-- Deliberately slow resolution: one job every eight ticks. -/
def timer : Scalar.Plan :=
  (List.range 73).map fun i =>
    ⟨8*i,if i < 8 then route 6 [.load,.address,.result] else route 1 [.branch]⟩

theorem slot {i : Nat} {s : Joint.Slot V3.Unit} (ticket : timer[i]? = some s) :
    s.start = 8*i := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp ticket
  simp [timer]

def desk (value : Nat) : Table 16 := ⟨script value,timer⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem ordered : Issued (desk 0) 577 3 := by
  have valid : Joint.Legal (supply 3) .single
      ((backend .ports).model.lower (desk 0).path) timer := by decide +kernel
  refine ⟨⟨⟨valid.valid,valid.covers,?_⟩,?_⟩,fun t => valid.resources .result t⟩
  · intro r t
    refine Nat.le_trans (valid.resources r t) ?_
    unfold supply
    split
    · next e => subst r; exact (by decide : 3 ≤ 4)
    exact Nat.le_refl _
  decide +kernel

theorem schedule (u : Nat) {k : Nat} (enough : 3 ≤ k) : Issued (desk u) 577 k := by
  have same : (desk u).path = (desk 0).path := by simp [desk,Table.path,script,leave]
  refine ⟨?_,fun t => Nat.le_trans (ordered.results t) enough⟩
  rw [same]
  exact ordered.jobs

def only (e : Job) :=
  (∀ j ∈ e.dst, j = 0) ∧ (e.form = .ret → ∀ j ∈ e.args, j ≠ 0)

theorem protected_cells (u : Nat) : ∀ e ∈ script u, only e := by
  intro e mem
  simp only [script,List.mem_append,List.mem_map,List.mem_replicate,List.mem_singleton] at mem
  rcases mem with ⟨v,_,rfl⟩|⟨_,rfl⟩|rfl
  · simp [only,observe,Read.event,Load.form]
  · simp [only,decision]
  simp [only,leave]

private theorem feed {es : List Job} {i : Nat} {st : File Nat}
    (u : Nat) (size : i+es.length ≤ 73)
    (clean : ∀ e ∈ es, only e) (age : ∀ j, st j ≤ 8*i)
    (steady : ∀ j, j ≠ 0 → st j = 0) :
    (desk u).allows 0 i st es := by
  induction es generalizing i st with
  | nil => trivial
  | cons e es ih =>
    rw [List.length_cons] at size
    have start : (desk u).issued i = 8*i := by
      have lt : i < timer.length := by simp [timer]; omega
      simp only [Table.issued,show (desk u).slots = timer from rfl,
        List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some]
      exact slot (List.getElem?_eq_getElem lt)
    rw [List.forall_mem_cons] at clean
    refine ⟨?_,ih (by omega) clean.2 ?_ ?_⟩
    · intro j mem
      rw [Table.need,start]
      split
      · next ret => exact Nat.le_of_eq (steady j (clean.1.2 ret j mem))
      exact Nat.le_add_right_of_le (age j)
    · intro j
      have bound : latency e.form ≤ 8 := by cases e.form <;> decide
      have := age j
      rw [Table.advance,start]
      split <;> omega
    intro j ne
    rw [Table.advance,if_neg (fun h => ne (clean.1.1 j h)),steady j ne]

theorem admits (u w k : Nat) (width : 0 < w) (cap : 3 ≤ k) :
    Aperture w k (script u) (depth w) := by
  refine ⟨?_,timer,577,schedule u cap,Table.later (feed (i := 0) (st := fun _ => 0) (es := script u) u
    (by simp [script,views]) (protected_cells u) (fun _ => Nat.le_refl _)
    (fun _ _ => rfl)) (Nat.zero_le _),?_⟩
  · have fits := (Nat.div_lt_iff_lt_mul width).mp (Nat.lt_succ_self (72/w))
    rw [Nat.mul_comm] at fits
    exact fits
  intro i s hit
  rw [slot hit]
  exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ width)

theorem optimal {w k : Nat} (front : 7 ≤ w) (slots : 3 ≤ k) (limit : k ≤ 4)
    (f : Record → Word) (useful : Puncture.Recovers f) :
    (∀ x, (run x (strategy f) initial).value.1 = f x ∧
      Aperture w k (run x (strategy f) initial).path (depth w)) ∧
    (∀ {S : Type} (p : Contender 16 S) (r : File S) (answer : S → Word) (d : Nat),
      (∀ x, answer (run x p r).value = f x) →
      (∀ x, Aperture w k (run x p r).path d) → depth w ≤ d) := by
  refine ⟨fun x => ⟨(computed f x).1,?_⟩,
    ?_⟩
  · rw [(computed f x).2]
    exact admits _ w k (by omega) slots
  intro _ p r answer d ok win
  rcases Nat.eq_or_lt_of_le front with rfl|wider
  · exact seven useful p r answer ok (by omega) win
  exact minimum useful p r answer ok win wider limit

theorem reversal (op : Words.Op) (k : Nat) (band : k = 3 ∨ k = 4) :
    (∀ x, (run x (strategy (result op)) initial).value.1 = result op x ∧
      Aperture 10 k (run x (strategy (result op)) initial).path 7) ∧
    (∀ {S : Type} (p : Contender 16 S) (r : File S) (answer : S → Word) (d : Nat),
      (∀ x, answer (run x p r).value = result op x) →
      (∀ x, Aperture 10 k (run x p r).path d) → 7 ≤ d) :=
  optimal (w := 10) (by decide) (by omega) (by omega) _ (recovers op 16)

end Accelerando.V3.Anvil.Gallery
