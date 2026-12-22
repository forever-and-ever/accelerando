import Accelerando.Models.V3.Weights
import Accelerando.Bounds.Spur

namespace Accelerando.V3.Scalar
open Spur

abbrev Rival (n : Nat) (S A B : Type) := Program n 8 (BitVec 8) S Port A B

variable {n a f d k : Nat} {m : Issue} {Y S A B : Type}
    {q : Rival n S A B} {x : Input n}

/-- A rival rents the replies of an arbitrary legal job calendar.
    Gates, fan-out and speculation have no resource cost. -/
def rents (m : Issue) (q : Rival n S A B) (x : Input n) (d : Nat) :=
  ∃ path plan, ∃ rows : Rows n, (V3.backend m).Run path plan d ∧ Width path rows ∧
    q.served x (fun p j => rows j p) ∧ q.finish x (due path plan) 0 ≤ d

theorem deficit {finish : Nat} {path : V3.Trace} {plan : Plan} {rows : Rows n}
    (small : n ≤ 16) (mass : 2^d < demand m n)
    (h : (V3.backend m).Run path plan finish) (fits : Width path rows)
    (served : q.served x (fun p j => rows j p)) (len : (q.path x).length ≤ k)
    (time : (q.output x).ready (due path plan) ≤ d) :
    q.Deficit x d k (fun p j => rows j p) :=
  ⟨served,len,fun j => ⟨_,Cone.Tree.paid (tariff_valid small h fits j)
      (((q.output x).available x _).weaken time),
    Nat.lt_of_lt_of_le mass (threshold h fits j)⟩⟩

theorem serial (small : n ≤ 16) (mass : 2^d < demand m n) (h : rents m q x d) :
    ∃ rows, q.Deficit x d (d-5) rows := by
  obtain ⟨path,plan,rows,run,fit,served,done⟩ := h
  obtain ⟨t,_,live⟩ := q.budget x (due path plan) 0
  exact ⟨_,deficit small mass run fit served (by omega) (Nat.le_trans t done)⟩

theorem blocks [Inhabited A] [Inhabited B]
    (hint : Census.Code A a) (fan : Census.Code B f)
    {target : Input n → Y} (recovers : Puncture.Recovers target)
    (read : S → Y) (ok : ∀ x, read (q.run x) = target x)
    (narrow : f^k * a^(n-2) < 256^8) :
    ¬ ∀ x, ∃ rows, q.Deficit x d k rows := by
  have useful : Puncture.Recovers (fun x => read (q.run x)) := funext ok ▸ recovers
  exact fun cheap => Nat.not_le_of_gt narrow
    (Program.converse (Census.Code.bits 8) hint fan (by decide) read useful cheap)

theorem ban [Inhabited A] [Inhabited B]
    (hint : Census.Code A a) (fan : Census.Code B f)
    {target : Input n → Y} (recovers : Puncture.Recovers target)
    (read : S → Y) (ok : ∀ x, read (q.run x) = target x)
    (small : n ≤ 16) (mass : 2^d < demand m n)
    (narrow : f^(d-5)*a^(n-2) < 256^8) :
    ∃ x, ¬ rents m q x d :=
  Classical.not_forall.mp (fun h =>
    blocks hint fan recovers read ok narrow (fun x => serial small mass (h x)))

end Accelerando.V3.Scalar
