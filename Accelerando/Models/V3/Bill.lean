import Accelerando.Models.V3.Rotor

namespace Accelerando.V3.Rotor
open AArch64.Anvil Joint.Rotor

abbrev Notices := Phase → Option Bool
def idle : Notices := fun _ => none

def schedule (t : Nat) (now next : Notices) (xs : List Load) (i : Phase) :=
  issue i t (now i) (next i) (xs.map pair)

def bill (t : Nat) (now next : Notices) (xs : List Load) :=
  let times := schedule t now next xs
  (price xs (rates xs (times 0) (times 1) (times 2))).sum

def warn (t : Nat) (now : Notices) (xs : List Load) : Notices :=
  match xs with
  | x::y::z::_ => fun i => (turn i t (now i) (pair x) (pair y) (pair z)).replay
  | _ => idle

def wave (t : Nat) (now : Notices) (xs : List Load) := bill t now idle (xs.take 3)

/-- Only the wave two positions earlier sends this wave any signal. -/
theorem advance (t : Nat) (now next : Notices) (xs : List Load) :
    bill t now next xs = wave t now xs + bill (t+1) next (warn t now xs) (xs.drop 3) := by
  match xs with
  | [] | [_] | [_,_] => exact (Nat.add_zero _).symm
  | a::b::c::xs =>
    simp only [wave,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
      bill,schedule,List.map_cons,List.map_nil,issue,rates,price,List.sum_append,warn,
      List.sum_nil,Nat.add_zero,Nat.add_assoc]

theorem starts (p : Phase) (t : Nat) (now next : Option Bool) (xs : List Bool) :
    ∀ s ∈ issue p t now next xs, t ≤ s := by
  have good (t : Nat) (u : Option Bool) (x y z : Bool) :
      let w := turn p t u x y z
      t ≤ w.a ∧ t ≤ w.b ∧ t ≤ w.c := by
    unfold turn
    split <;> cases u <;> simp only [grant] <;> split <;> simp
  induction t,now,next,xs using issue.induct p with
  | case1 => simp [issue]
  | case2 => simp [issue]
  | case3 t _ _ x y =>
    obtain ⟨a,b,_⟩ := good t none x y false
    simp [issue,a,b]
  | case4 t u _ x y z _ _ ih =>
    obtain ⟨a,b,c⟩ := good t u x y z
    simp only [issue,List.forall_mem_cons]
    exact ⟨a,b,c,fun _ h => Nat.le_of_succ_le (ih _ h)⟩

theorem floor (t : Nat) (now next : Notices) (xs : List Load) :
    2^(t+4)*places xs ≤ bill t now next xs := by
  let times := schedule t now next xs
  have lower : ∀ ys u v w, (u : List Nat).length = (ys : List Load).length →
      (v : List Nat).length = ys.length → (w : List Nat).length = ys.length →
      (∀ i ∈ u, t ≤ i) → 2^(t+4)*places ys ≤ (price ys (rates ys u v w)).sum := by
    intro ys
    induction ys with
    | nil => simp [places]
    | cons l ys ih =>
      intro u v w
      cases u <;> cases v <;> cases w <;> simp only [List.length_cons,List.length_nil,
        Nat.succ.injEq] <;> try (intros; contradiction)
      next a as' b bs c cs =>
        intro eu ev ew ge
        obtain ⟨paid,later⟩ := List.forall_mem_cons.mp ge
        have small := ih _ _ _ eu ev ew later
        rw [show places (l::ys) = space l.form + places ys from rfl,Nat.mul_add,
          rates,price,List.sum_append,List.sum_replicate_nat,Nat.mul_comm _ (space _)]
        refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) small
        cases l <;> simp only [sticker] <;> apply Nat.pow_le_pow_right (by decide) <;> omega
  refine lower xs (times 0) (times 1) (times 2) ?_ ?_ ?_ (starts _ _ _ _ _)
  all_goals simp [times,schedule,same_size]

end Accelerando.V3.Rotor
