import Accelerando.Models.V3.Timetable
import Accelerando.Models.V3.Mirage
import Accelerando.Models.V3.Mutiny
import Accelerando.Results.Fold.Herald

namespace Accelerando.Fold.Hedge
open AArch64 Words V3.Anvil

/-- A single strategy is chosen for both back ends. -/
def Together (op : Words.Op) (front : Nat → List (V3.Anvil.Op 16) → Nat → Prop) (u v : Nat) :=
  ∃ (S : Type) (p : Contender 16 S) (initial : Anvil.File S) (answer : S → Word),
    ∀ x, let out := Anvil.run x p initial
         answer out.value = result op x ∧ front 4 out.path u ∧ front 3 out.path v

variable {u v w k d : Nat} {es : List (V3.Anvil.Op 16)}

theorem wider {m e : Nat} (ok : Aperture w k es d) (extra : w ≤ m) (wait : d ≤ e) :
    Aperture m k es e := by
  obtain ⟨len,p,f,placed,live,posted⟩ := ok
  exact ⟨Nat.le_trans len (Nat.mul_le_mul extra (Nat.succ_le_succ wait)),
    p,f,placed,Table.later live wait,fun i s h =>
      Nat.lt_of_lt_of_le (posted i s h) (Nat.mul_le_mul_right _ extra)⟩

theorem later {e : Nat} (ok : Flight .ports w k es d) (wait : d ≤ e) :
    Flight .ports w k es e := by
  obtain ⟨p,f,placed,slots,live,posted⟩ := ok
  exact ⟨p,f,placed,slots,Table.later live wait,Joint.Ingress.later posted wait⟩

theorem six (op : Words.Op) (u v : Nat) :
    Together op (Aperture 6) u v ↔ 10 ≤ u ∧ 11 ≤ v := by
  constructor
  · rintro ⟨_,p,r,f,all⟩
    have ok := fun x => (all x).1
    exact ⟨V3.Anvil.six (recovers op 16) p r f ok (.inr rfl) (Nat.le_refl _) (fun x => (all x).2.1),
      V3.Anvil.six (recovers op 16) p r f ok (.inl rfl) (Nat.le_refl _) (fun x => (all x).2.2)⟩
  rintro ⟨a,b⟩
  refine ⟨Split.State,Split.program op,fun _ => {},Split.answer op,fun x => ?_⟩
  obtain ⟨ok,fast,_⟩ := Split.victory op 4 (.inr rfl) x
  have slow := (Split.victory op 3 (.inl rfl) x).2.1
  exact ⟨ok,wider fast (Nat.le_refl _) a,wider slow (Nat.le_refl _) b⟩

theorem four_controls (op : Words.Op) (u v : Nat) :
    Together op (Flight .ports 4) u v ↔ 10 ≤ u ∧ 11 ≤ v := by
  constructor
  · rintro ⟨_,p,r,f,all⟩
    have ok := fun x => (all x).1
    exact ⟨four_targets (recovers op 16) p r f ok (.inr rfl) (fun x => (all x).2.1),
      four_targets (recovers op 16) p r f ok (.inl rfl) (fun x => (all x).2.2)⟩
  rintro ⟨a,b⟩
  refine ⟨Split.State,Split.program op,fun _ => {},Split.answer op,fun x => ?_⟩
  obtain ⟨ok,_,fast⟩ := Split.victory op 4 (.inr rfl) x
  have slow := (Split.victory op 3 (.inl rfl) x).2.2
  exact ⟨ok,later fast a,later slow b⟩

theorem wide (op : Words.Op) (width : 7 ≤ w) (u v : Nat) :
    Together op (Aperture w) u v ↔ depth w ≤ u ∧ depth w ≤ v := by
  constructor
  · rintro ⟨_,p,r,f,all⟩
    have floor (k) (lo : 3 ≤ k) (hi : k ≤ 4) :=
      (Gallery.optimal width (k := k) lo hi _ (recovers op 16)).2 p r f
    exact ⟨floor 4 (by decide) (by decide) _ (fun x => (all x).1) (fun x => (all x).2.1),
      floor 3 (by decide) (by decide) _ (fun x => (all x).1) (fun x => (all x).2.2)⟩
  rintro ⟨a,b⟩
  refine ⟨Gallery.Register,Gallery.strategy (result op),Gallery.initial,Prod.fst,fun x => ?_⟩
  obtain ⟨correct,paid⟩ := (Gallery.optimal width (k := 4) (by decide)
    (by decide) _ (recovers op 16)).1 x
  have cap := ((Gallery.optimal width (k := 3) (by decide) (by decide) _ (recovers op 16)).1 x).2
  exact ⟨correct,wider paid (Nat.le_refl _) a,wider cap (Nat.le_refl _) b⟩

def spectrum (w u v : Nat) :=
  if w ≤ 5 then (10 ≤ u ∧ 12 ≤ v) ∨ (11 ≤ u ∧ 11 ≤ v)
  else if w = 6 then 10 ≤ u ∧ 11 ≤ v
  else depth w ≤ u ∧ depth w ≤ v

/-- Change only peak delivery. The three pieces have different
    witnesses: two linked functions, a split message and a decision tree. -/
theorem Frontier.spectrum {op : Words.Op} {rake brace : List Nat}
    (win : Frontier op rake brace) (width : 4 ≤ w) (u v : Nat) :
    Together op (Aperture w) u v ↔ Hedge.spectrum w u v := by
  rw [Hedge.spectrum]
  split
  · next small =>
    constructor
    · rintro ⟨_,p,r,f,all⟩
      have ok := fun x => (all x).1
      have fast : 10 ≤ u := V3.Anvil.six (recovers op 16) p r f ok (.inr rfl)
        (by omega) (fun x => (all x).2.1)
      have quick : 11 ≤ v := V3.Anvil.six (recovers op 16) p r f ok (.inl rfl)
        (by omega) (fun x => (all x).2.2)
      by_cases done : 12 ≤ v
      · exact .inl ⟨fast,done⟩
      refine .inr ⟨Nat.le_of_not_gt (fun high => ?_),quick⟩
      apply V3.Anvil.five (recovers op 16) p r f ok
        (fun x => wider (all x).2.1 small (by omega))
      intro x
      obtain ⟨_,p,t,jobs,ready,_⟩ := (all x).2.2
      exact ⟨p,t,jobs,Table.later ready (by omega)⟩
    intro limits
    obtain ⟨S,p,r,f,all⟩ := (win.crossing u v).mpr limits
    exact ⟨S,p,r,f,fun x => ⟨(all x).1,
      wider ((four _).mpr (all x).2.1) width (Nat.le_refl _),
      wider ((four _).mpr (all x).2.2) width (Nat.le_refl _)⟩⟩
  split
  · next eq => subst w; exact six op u v
  exact wide op (by omega) u v

end Accelerando.Fold.Hedge
