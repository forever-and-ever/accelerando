import Accelerando.Models.Afterglow
import Accelerando.Models.V3.Crucible

namespace Accelerando.StoreMode
open Joint V3.Conveyor
variable {K : Type}

/-- Store history is measured in normalized transfers. Only write
    transfers advance the counter. Keep the exact program order. -/
def toll (H : Nat) : Accountant (Stamped K) Nat where
  next s op := if op.writes = 0 then s else Afterglow.next (2*H) s op.paired
  fee s op := if op.writes = 0 then 0 else Afterglow.tick s op.paired - 1

def extra (t : Stamped K) (n : Nat) : Instruction K Port :=
  let o := t.op.expand
  if n = 0 then o else
    {o with execute := {o.execute with uses := ⟨.write,0,n⟩ :: o.execute.uses}}

def history (H : Nat) (tr : List (Stamped K)) := (toll H).run 0 tr

def lower (H : Nat) (tr : List (Stamped K)) := (toll H).issue extra (history H tr) tr

def clock (H : Nat) (K : Type) [DecidableEq K] : Model (List (Stamped K)) Port :=
  ⟨supply,fun tr => Scoreboard.jobs (lower H tr)⟩

variable (H : Nat)

theorem stationary (tr : List (Stamped K)) : (toll H).run (history H tr) tr = history H tr := by
  have idem (xs : List (Stamped K)) (s) :
      (toll H).run s xs = history H xs ∨ history H xs = 0 := by
    induction xs generalizing s with
    | nil => exact .inr rfl
    | cons t xs ih =>
      simp only [history,Accountant.run,List.foldl_cons] at *
      by_cases free : t.writes = 0
      · simpa only [toll,free,if_true] using ih s
      cases tag : t.paired
      · simpa only [toll,free,tag,if_false,Afterglow.next,Bool.false_eq_true,
          Nat.zero_sub] using ih (s-1)
      left
      simp [toll,free,tag,Afterglow.next]
  rcases idem tr (history H tr) with same | zero
  · exact same
  conv => lhs;arg 2;rw [zero]
  rfl

theorem charge (t : Stamped K) (n) :
    Scoreboard.fee .write (extra t n) = t.writes + n := by
  rcases t with ⟨⟨f,x,y⟩,b,h⟩
  cases f <;> cases n <;> first | rfl |
    simp [Scoreboard.fee,extra,Op.expand,Stamped.writes,Op.writes,front,issue,
      route,meter,demand,Nat.add_comm]

theorem cost (tr : List (Stamped K)) :
    demand (Scoreboard.fee .write) (lower H tr) =
      demand Stamped.writes tr + (toll H).cost (history H tr) tr :=
  (toll H).debit extra (Scoreboard.fee .write) Stamped.writes
    (fun _ _ => charge ..) _ tr

theorem pressure [DecidableEq K] {tr : List (Stamped K)} {w k : Nat} {plans : Train Port}
    (ok : Repeats supply ((clock H K).lower tr) w plans)
    (bill : 2*k ≤ demand (Scoreboard.fee .write) (lower H tr)) : plans.length*k ≤ w := by
  have count := ok.capacity .write 2 (2*k) (fun _ => Nat.le_refl _)
    (fun p hp => Nat.le_trans bill (Scoreboard.debit (code:=lower H tr) (ok.copies p hp) _))
  rw [Nat.mul_comm 2,← Nat.mul_assoc] at count
  omega


theorem clear [DecidableEq K] (i : Nat) (tr : List (Stamped K)) :
    ∀ j ∈ Scoreboard.jobs ((toll H).issue extra i tr), Trails .write 0 j := by
  apply Scoreboard.trail
  have one (t : Stamped K) (n : Nat) :
      ∀ u ∈ [(extra t n).front,(extra t n).execute], ∀ x ∈ u.uses,
        x.unit = .write → x.tick + 0 < u.duration := by
    rcases t with ⟨⟨f,x,y⟩,b,h⟩
    cases f <;> cases n <;> simp [extra,Op.expand,front,issue,route]
  induction tr generalizing i with
  | nil => simp [Accountant.issue]
  | cons x xs ih =>
    rw [Accountant.issue,List.forall_mem_cons]
    exact ⟨one _ _,ih _⟩

end Accelerando.StoreMode
