import Accelerando.Models.V3.Horizon

namespace Accelerando.V3.Anvil
open AArch64.Anvil Spur

variable {S Y : Type} {target : Record → Y} {p : Contender 16 S} {r : File S}
    {w d cap : Nat}

def Aperture (w cap : Nat) (es : List (Op 16)) (d : Nat) :=
  es.length ≤ w*(d+1) ∧
  ∃ plan finish, let t : Table 16 := ⟨es,plan⟩
    Issued t finish cap ∧ t.allows d 0 (fun _ => 0) es ∧
    ∀ i s, plan[i]? = some s → i < w*(s.start+1)

theorem four (es : List (Op 16)) :
    Aperture 4 cap es d ↔ Passage .ports cap es d := by
  constructor
  · rintro ⟨len,p,t,jobs,ok,posted⟩
    exact ⟨len,p,t,jobs.jobs,jobs.results,ok,posted⟩
  rintro ⟨len,p,t,legal,slots,ok,posted⟩
  exact ⟨len,p,t,⟨legal,slots⟩,ok,posted⟩

def depth (w : Nat) := 72 / w

theorem absent (ok : ∀ x, Aperture w cap (run x p r).path d)
    (early : d ≤ 8) (limit : cap ≤ 4) (x : Record) :
    ∃ u, let e := (compile p r).output x
         e.served x u ∧ Puncture.Free (e.fence x u 0) := by
  obtain ⟨_,plan,finish,jobs,live,_⟩ := ok x
  have h := execute jobs.jobs live
  exact ⟨_,Program.reads h.reads,no_support jobs limit (Nat.le_trans h.deadline early)⟩

/-- With one row missing in each column of the entire expression,
    all information in the puncture has to come through control. -/
theorem excluded (useful : Puncture.Recovers target)
    (p : Contender 16 S) (r : File S) (answer : S → Y)
    (correct : ∀ x, answer (run x p r).value = target x)
    (fast : ∀ x, Aperture w cap (run x p r).path d)
    (early : d ≤ 8) (limit : cap ≤ 4) :
    73 ≤ w*(d+1) := by
  apply Nat.le_of_not_gt
  intro small
  let q := compile p r
  let rows := fun x => Classical.choose (absent fast early limit x)
  let held := fun x => (q.output x).fence x (rows x) 0
  have ready := fun x => Classical.choose_spec (absent fast early limit x)
  have law : Puncture.Recovers (fun x => answer (run x p r).value) := by
    simpa only [correct] using useful
  let keys := Census.Code.index 2
  have budget (x) : keys.pack (report x p r).choices 0 < 2^63 := by
    have mass := compulsory p r 0 changeByte answer law x
    have length := (fast x).1
    have size : (report x p r).choices.length ≤ 63 := by dsimp only at mass; omega
    have fits := keys.capacity (show 0 < 1 by decide) (report x p r).choices
    rw [Nat.mul_one] at fits
    exact Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) size)
  let note := fun x => (⟨_,budget x⟩ : Fin (2^63))
  refine Nat.not_le_of_gt (by decide +kernel : 2^63 < (2^8)^8)
    (Puncture.cylinder (Census.Code.bits 8) (Census.Code.index _) useful (by decide)
      note held (fun x => (ready x).2) ?_)
  intro x y same agree
  have eq : q.output x = q.output y :=
    (sync (i := 0) keys p (s := Expr.lit ∘ r) (x := x) (y := y)
      (r := r) (t := r) (fun _ => rfl) (fun _ => rfl)
      (l := 0) (h := 0) (congrArg Fin.val same)).output
  have right := (ready y).1
  change (q.output y).served y (rows y) at right
  have forAll (z) : answer (q.run z) = target z := by
    unfold q
    rw [AArch64.Anvil.correct,correct]
  rw [← forAll,← forAll]
  dsimp only [held,Program.run] at agree ⊢
  rw [← eq] at agree right ⊢
  refine And.imp_right (congrArg answer) (Expr.identify (ready x).1 right agree ?_)
  have silent (tree : Cone.Tree Ports (Fin 8)) : tree.broadcast 16 0 = fun _ => default := by
    cases tree <;> rfl
  rw [silent,silent]

theorem minimum (useful : Puncture.Recovers target)
    (p : Contender 16 S) (r : File S) (answer : S → Y)
    (correct : ∀ x, answer (run x p r).value = target x)
    (fast : ∀ x, Aperture w cap (run x p r).path d)
    (wide : 8 ≤ w) (limit : cap ≤ 4) :
    depth w ≤ d := by
  by_cases large : 9 ≤ d
  · have : depth w ≤ 9 := Nat.le_trans (Nat.div_le_div_left (a := 72) wide (by decide)) (by decide)
    omega
  have must := excluded useful p r answer correct fast (by omega) limit
  have paid : 72 / w < d+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact must)
  exact Nat.le_of_lt_succ paid

end Accelerando.V3.Anvil
