import Accelerando.Models.V3.Silence
import Accelerando.Models.V3.Aperture
import Accelerando.Models.V3.Flight

namespace Accelerando.V3.Anvil
open AArch64.Anvil Spur

variable {S Y : Type} {target : Record → Y} {k w d : Nat} {es : List (Op 16)}

theorem unavoidable (useful : Puncture.Recovers target) (p : Contender 16 S)
    (r : File S) (answer : S → Y) (ok : ∀ x, answer (run x p r).value = target x)
    (rate : k = 3 ∨ k = 4) (quick : d ≤ horizon k)
    (instant : ∀ x, Oracle k (run x p r).path d) :
    ∃ x, 256^8 ≤ toll 5 2 8 (report x p r) := by
  let q := compile p r
  let notes := Census.Code.index 8
  let keys := Census.Code.index 2
  apply Classical.byContradiction
  intro no
  have short (x : Record) : toll 5 2 8 (report x p r) < 256^8 :=
    Nat.lt_of_not_ge (fun h => no ⟨x,h⟩)
  let value := fun x => message keys notes p r 5 x 4
  have fits (x : Record) : value x < 256^8-1 := by
    have a : value x < toll 5 2 8 (report x p r) := affordable keys notes p r 5 x 4
    have := short x
    omega
  let note := fun x => (⟨value x,fits x⟩ : Fin (256^8-1))
  have existsAt (x : Record) : ∃ u,
      (q.output x).served x u ∧ Puncture.Free ((q.output x).screen x u 5 4) := by
    obtain ⟨t,f,jobs,ready⟩ := instant x
    have paid := execute jobs.jobs ready
    exact ⟨_,Program.reads paid.reads,silence jobs rate (Nat.le_trans paid.deadline quick)⟩
  let rows := fun x => Classical.choose (existsAt x)
  let field := fun x => (q.output x).screen x (rows x) 5 4
  have cert (x) := Classical.choose_spec (existsAt x)
  have right x : answer (q.run x) = target x := by unfold q; rw [AArch64.Anvil.correct,ok]
  refine Nat.not_le_of_gt (by decide +kernel : 256^8-1 < (2^8)^8)
    (Puncture.cylinder (Census.Code.bits 8) (Census.Code.index _) useful (by decide)
      note field (fun x => (cert x).2) ?_)
  intro x y same agree
  obtain ⟨eq,hints⟩ := unpack keys notes p r 5 (x := x) (y := y) (d := 4) (congrArg Fin.val same)
  have second : (q.output y).served y (rows y) := (cert y).1
  rw [← right,← right]
  change q.output x = q.output y at eq
  dsimp only [field,Program.run] at agree ⊢
  rw [← eq] at second agree ⊢
  refine And.imp_right (congrArg answer) (Expr.pin (cert x).1 second agree ?_)
  unfold q at eq
  rw [← eq] at hints
  exact hints

theorem six (useful : Puncture.Recovers target) (p : Contender 16 S) (r : File S)
    (answer : S → Y) (ok : ∀ x, answer (run x p r).value = target x)
    (rate : k = 3 ∨ k = 4) (front : w ≤ 6)
    (attain : ∀ x, Aperture w k (run x p r).path d) : cost k ≤ d := by
  apply Nat.le_of_not_gt
  intro fast
  unfold cost at fast
  obtain ⟨x,need⟩ := unavoidable useful p r answer ok rate (d := d) (by omega) (fun x => by
    obtain ⟨_,plan,f,jobs,live,_⟩ := attain x
    exact ⟨plan,f,jobs,live⟩)
  have units := (attain x).1
  have maximum : (run x p r).path.length ≤ 66 :=
    Nat.le_trans units (Nat.mul_le_mul front (show d+1 ≤ 11 by unfold horizon at fast; split at fast <;> omega))
  have unitsUsed := compulsory p r 0 changeByte answer (by simpa only [ok] using useful) x
  have cap : toll 5 2 8 (report x p r) ≤ 2^63 := by
    unfold toll
    conv => lhs; rhs; lhs; rw [show (8 : Nat) = 2^3 by decide]
    rw [← Nat.pow_mul,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp only at unitsUsed
    omega
  exact Nat.not_le_of_gt (by decide +kernel : 2^63 < 256^8) (Nat.le_trans need cap)

theorem choices (p : Contender 16 S) (r : File S) (x : Record) :
    (report x p r).choices.length+1 = controls (run x p r).path := by
  induction p generalizing r with
  | ret a => simp [report,run,controls,Joint.Ingress.tokens,control]
  | load g next ih =>
    have one : control (g.event r) = 0 := by
      cases e : g.kind <;> simp [control,Read.event,e,Load.form]
    simp only [report,run,Execution.prepend,controls,Joint.Ingress.tokens,one,Nat.zero_add]
    exact ih _
  | op g next ih =>
    have one : control (g.event 16 8) = 0 := by
      cases e : g.vector <;> simp [control,Gate.event,e]
    simp only [report,Report.gate,run,Execution.prepend,controls,Joint.Ingress.tokens,one,Nat.zero_add]
    exact ih _
  | fuse g next ih =>
    simp [report,run,Execution.prepend,controls,Joint.Ingress.tokens,control,Compound.event]
    exact ih _
  | test a b pick next ih =>
    have tail := ih (pick (r a) (r b)) r
    simp [report,Report.fork,run,Execution.prepend,controls,Joint.Ingress.tokens,control] at tail ⊢
    omega

theorem four_targets (useful : Puncture.Recovers target) (p : Contender 16 S)
    (r : File S) (answer : S → Y) (ok : ∀ x, answer (run x p r).value = target x)
    (rate : k = 3 ∨ k = 4) (attain : ∀ x, Flight .ports 4 k (run x p r).path d) :
    cost k ≤ d := by
  apply Nat.le_of_not_gt
  intro fast
  unfold cost at fast
  obtain ⟨x,need⟩ := unavoidable useful p r answer ok rate (d := d) (by omega) (fun x => by
    obtain ⟨plan,f,h,slots,live,_⟩ := attain x
    exact ⟨plan,f,⟨h,slots⟩,live⟩)
  obtain ⟨plan,f,_,_,_,supply⟩ := attain x
  have count := Joint.Ingress.volume supply
  have num := choices p r x
  unfold controls at num
  have limit : toll 5 2 8 (report x p r) ≤ 2^52 := by
    unfold toll
    conv => lhs; rhs; lhs; rw [show (8 : Nat) = 2^3 by decide]
    rw [← Nat.pow_mul,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold horizon at fast
    split at fast <;> omega
  exact Nat.not_le_of_gt (by decide +kernel : 2^52 < 256^8) (Nat.le_trans need limit)

end Accelerando.V3.Anvil
