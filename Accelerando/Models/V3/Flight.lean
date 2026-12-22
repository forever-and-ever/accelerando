import Accelerando.Models.V3.Collision
import Accelerando.Schedule.Ingress

namespace Accelerando.V3.Anvil
open AArch64.Anvil

variable {n w d : Nat} {S A B : Type}

def control (e : Op n) : Nat := if e.form = .choice ∨ e.form = .ret then 1 else 0
abbrev controls (es : List (Op n)) := Joint.Ingress.tokens control es

abbrev Table.delivers (t : Table n) := Joint.Ingress.sent (@control n) t.issued

theorem notice (p : Machine n S A B) (r : File S) (x : Scalar.Input n)
    (s : Terms n 8 (BitVec 8) S A) (i : Nat) (eq : holds s x r) :
    ((lower p i s).path x).length + 1 ≤ controls (run x p r).path := by
  induction p generalizing r s i with
  | ret => simp [lower,Spur.Program.path,controls,Joint.Ingress.tokens,control,run]
  | load g next ih =>
    exact Nat.le_add_left_of_le (ih _ _ _ (eq.load g i))
  | op g next ih =>
    exact Nat.le_add_left_of_le (ih _ _ _ (eq.op g))
  | fuse g next ih =>
    exact Nat.le_add_left_of_le (ih _ _ _ (eq.fuse g))
  | test a b choose next ih =>
    simp only [lower,Spur.Program.path,run,Execution.prepend,controls,Joint.Ingress.tokens,control,List.length_append]
    rw [eq a,eq b]
    have tail := ih (choose (r a) (r b)) r s (i+1) eq
    unfold controls at tail
    simp only [true_or,if_true]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

def Flight (m : Issue) (w cap : Nat) (events : List (Op n)) (d : Nat) :=
  ∃ plan finish, let t : Table n := ⟨events,plan⟩
    (backend m).Run t.path plan finish ∧ Quota plan cap ∧
    t.allows d 0 (fun _ => 0) events ∧ t.delivers w d 0 0 events

theorem control_bound {limit : Nat} {p : Machine n S A B} {r : File S} {x : Scalar.Input n}
    {plan : Scalar.Plan}
    (ok : Table.delivers ⟨(run x p r).path,plan⟩ w d 0 0 (run x p r).path)
    (short : d ≤ limit) :
    ((compile p r).path x).length ≤ (limit+1)*w-1 := by
  have a := notice p r x (Spur.Expr.lit ∘ r) 0 fun _ => rfl
  have b := Nat.le_trans (Joint.Ingress.volume ok) (Nat.mul_le_mul_left w (show d+1 ≤ limit+1 from Nat.succ_le_succ short))
  rw [Nat.mul_comm w] at b
  unfold controls at a
  unfold compile
  omega

theorem first_use {h : Nat} {Y : Type} {target : Scalar.Input n → Y} {m : Issue}
    (useful : Puncture.Recovers target)
    (gap : 2^((d+1)*w-1)*(h+1)^(n-2) < 256^8)
    (p : Machine n S (Fin (h+1)) (Fin 2)) (initial : File S) (answer : S → Y)
    (ok : ∀ x, answer (run x p initial).value = target x)
    (small : n ≤ 16) (mass : 2^d < Scalar.demand m n) :
    ∃ x, ∀ t, Flight m w (rate m .result) (run x p initial).path t → d+1 ≤ t := by
  have right (x) : answer ((compile p initial).run x) = target x := by
    rw [AArch64.Anvil.correct,ok]
  have no := Scalar.blocks (d := d) (Census.Code.index _) (Census.Code.index _)
    useful answer right gap
  obtain ⟨x,resists⟩ := Classical.not_forall.mp no
  refine ⟨x,fun t plan => Nat.le_of_not_gt fun early => resists ?_⟩
  obtain ⟨slots,finish,jobs,_,live,front⟩ := plan
  let table : Table n := ⟨(run x p initial).path,slots⟩
  have endAt := execute jobs live
  exact ⟨_,Scalar.deficit small mass jobs table.fits endAt.reads
    (control_bound (plan := slots) front (by omega)) (Nat.le_trans endAt.deadline (by omega))⟩

theorem pursuit {h : Nat} {Y : Type} {target : Scalar.Input 16 → Y}
    (useful : Puncture.Recovers target)
    (gap : 2^(11*w-1)*(h+1)^14 < 256^8)
    (p : Machine 16 S (Fin (h+1)) (Fin 2)) (initial : File S) (answer : S → Y)
    (ok : ∀ x, answer (run x p initial).value = target x) :
    ∃ x, ∀ four three, Flight .ports w 4 (run x p initial).path four →
      Flight .ports w 3 (run x p initial).path three → pair four three := by
  have recover : Puncture.Recovers (fun x => answer ((compile p initial).run x)) := by
    simpa only [correct,ok] using useful
  obtain ⟨x,deny⟩ := Spur.Program.resist (k := 11*w-1) (Census.Code.bits 8)
    (Census.Code.index _) (Census.Code.index _) (by decide) answer recover gap
  refine ⟨x,fun four three base slow => ?_⟩
  obtain ⟨a,d,fast,limit,go,left⟩ := base
  obtain ⟨b,e,price,quota,ok,right⟩ := slow
  apply Hedge.resist deny ⟨fast,limit⟩ ⟨price,quota⟩ rfl (execute fast go) (execute price ok)
  rintro (short|short)
  · exact control_bound (plan := a) left short
  exact control_bound (plan := b) right short

end Accelerando.V3.Anvil
