import Accelerando.Models.V3.Passage

namespace Accelerando.V3.Anvil
open AArch64.Anvil

/-- The right path is present in full at time zero. Only the result
    has a deadline. Branches, including return, may resolve later. -/
def Oracle (cap : Nat) (es : List (Op 16)) (d : Nat) :=
  ∃ plan finish, let t : Table 16 := ⟨es,plan⟩
    Issued t finish cap ∧ t.allows d 0 (fun _ => 0) es

/-- Union of the three ways to refute the frontier on one input. -/
def Hit (es : List (Op 16)) :=
  Oracle 4 es 9 ∨ Oracle 3 es 10 ∨ (Oracle 4 es 10 ∧ Oracle 3 es 11)

abbrev Record := Scalar.Input 16
abbrev Population := (256^16)^8

variable {S Y : Type} {target : Record → Y} {p : Contender 16 S} {r : File S}
    {records paths : Nat}

theorem stress {A B : Type} {p : Machine 16 S A B} {x : Record} (hit : Hit (run x p r).path) :
    ∃ k u, (compile p r).Deficit x 11 k u := by
  rcases hit with ⟨a,d,h,ok⟩|⟨a,d,h,ok⟩|⟨⟨a,d,h,ok⟩,b,e,j,go⟩
  · have endAt := execute h.jobs ok
    have short := Scalar.deficit (by decide) (d := 9) (by decide +kernel)
      h.jobs (Table.fits ⟨_,a⟩) endAt.reads (Nat.le_refl _) endAt.deadline
    exact ⟨_,_,short.pad (by decide) (Nat.le_refl _)⟩
  · have short := Hedge.alone h (execute h.jobs ok) (Nat.le_refl _) (Nat.le_refl _)
    exact ⟨_,_,short.pad (by decide) (Nat.le_refl _)⟩
  exact ⟨_,_,Hedge.together h j rfl (execute h.jobs ok) (execute j.jobs go)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)⟩

/-- Count distinct wins even with unlimited front-end width. A label
    needs to identify the answer expression, not the entire trace. -/
theorem reach {h : Nat} (useful : Puncture.Recovers target)
    (p : Machine 16 S (Fin (h+1)) (Fin 2)) (r : File S) (answer : S → Y)
    (read : Fin records → Record) (unique : ∀ i j, read i = read j → i = j)
    (correct : ∀ i, answer (run (read i) p r).value = target (read i))
    (hit : ∀ i, Hit (run (read i) p r).path)
    (label : Fin records → Fin paths)
    (classified : ∀ i j, label i = label j →
      (compile p r).output (read i) = (compile p r).output (read j)) :
    records*(256^8) ≤ Population*(paths*(h+1)^14) := by
  let q := compile p r
  let rows := fun i => Classical.choose (Classical.choose_spec (stress (hit i)))
  let note := fun i => (label i, ((q.output (read i)).wire (read i)).broadcast 16 11)
  have billed : records * ((2^8)^8) ≤ ((2^8)^16)^8*(paths*(h+1)^14) := by
    refine Spur.Program.volume (Census.Code.index _) (Census.Code.bits 8)
      ((Census.Code.index paths).pair ((Census.Code.index (h+1)).array 14))
      (q := q) (d := 11) answer useful read unique ?_ rows ?_ note ?_
    · intro i; rw [AArch64.Anvil.correct,correct]
    · exact fun i => ⟨_,Classical.choose_spec (Classical.choose_spec (stress (hit i)))⟩
    intro i j same
    exact ⟨classified i j (Prod.mk.inj same).1,(Prod.mk.inj same).2⟩
  exact billed

theorem density (useful : Puncture.Recovers target)
    (p : Contender 16 S) (r : File S) (answer : S → Y)
    (read : Fin records → Record) (unique : ∀ i j, read i = read j → i = j)
    (correct : ∀ i, answer (run (read i) p r).value = target (read i))
    (hit : ∀ i, Hit (run (read i) p r).path)
    (label : Fin records → Fin paths)
    (classified : ∀ i j, label i = label j →
      (compile p r).output (read i) = (compile p r).output (read j)) :
    records*4194304 ≤ Population*paths := by
  have billed := reach (h := 7) useful p r answer read unique correct hit label classified
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8^14 by decide)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact billed

/-- On a four-wide front at least half of all inputs must resist
    the union, even if the winning schedule differs on every input. -/
theorem majority (useful : Puncture.Recovers target)
    (p : Contender 16 S) (r : File S) (answer : S → Y)
    (correct : ∀ x, answer (run x p r).value = target x)
    (read : Fin records → Record) (unique : ∀ i j, read i = read j → i = j)
    (fast : ∀ i, (run (read i) p r).path.length ≤ 44 ∧ Hit (run (read i) p r).path) :
    records*2 ≤ Population := by
  have recover : Puncture.Recovers (fun x => answer (run x p r).value) := by
    simpa only [correct] using useful
  have count := occupied (Census.Code.index _) (Census.Code.index _) p r (d := 11)
    (Census.Code.index _) (Census.Code.bits 8) answer useful read unique
    (fun i => correct (read i)) (fun i => ⟨spare p r answer recover (by decide) _ (fast i).1,
      stress (fast i).2⟩)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^63 by decide +kernel)
  rw [Nat.mul_assoc]
  exact count

end Accelerando.V3.Anvil
