import Accelerando.Results.Widen.Adversary
import Accelerando.Models.V3.Stores

namespace Accelerando.Widen
open Joint V3.Conveyor
open AArch64.Extend (Insn)
open AArch64.Tile (Entry)

variable {K : Type} {x : Slice} {b : Behavior Entry (List (Op K))}
  {s t : Entry} {ops : List (Op K)}

/-- Any number of private names; arbitrary computation. No implicit
    output edits. Charge each changed sector at least once. -/
def Accounts (x : Slice) (b : Behavior Entry (List (Op K))) :=
  ∀ s t ops, (contract x).pre s → b.returns s t ops →
    Written (sector 16 s.data) (sector 16 t.data) 1 Op.writes ops

def hard (x : Slice) (s : Entry) :=
  Marked 16 x.d (x.n*x.mode.dst) s.data (x.render s.data x.n)

theorem mandatory (paid : Accounts x b) (right : Implements b (contract x))
    (legal : (contract x).pre s) (hostile : hard x s) (ran : b.returns s t ops) :
    x.units ≤ demand Op.writes ops := by
  have before := paid _ _ _ legal ran
  rw [(right.result legal ran).2] at before
  rw [← x.charged]
  exact Marked.work hostile before

def writes (z : List Insn) := demand Op.writes (price z)

theorem volume (x : Slice) : demand Op.writes (path x.turns x.rest) = x.units := by
  have plus (a b : List Insn) : writes (a++b) = writes a + writes b := by
    rw [writes,price,List.flatMap_append,demand_append]; rfl
  have regular (n : Nat) : writes (List.replicate n (turn canonical)).flatten = 8*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,plus,ih,show writes (turn canonical) = 8 by rfl]
      omega
  have tail : writes (exit canonical x.rest) = x.rest+1 :=
    (show ∀ r : Fin 8, writes (exit canonical r.val) = r.val+1 by decide +kernel) ⟨_,x.small⟩
  change writes (trace canonical _ _) = _
  rw [trace,plus,plus,regular,tail,show writes (entry canonical) = 1 by rfl]
  have := x.shape
  omega

theorem covers (x : Slice) {b : Behavior Entry (List (Op AArch64.Stencil.Reg))}
    (ok : Uniform b (contract x) (path x.turns x.rest)) :
    Accounts x b := by
  intro s t ops legal ran
  cases ok.only legal ran
  apply Written.frame (b:=x.d) (n:=x.n*x.mode.dst) _ (by decide)
    (by rw [x.charged,volume]; exact Nat.le_refl _)
  intro a outside
  rw [(ok.result legal ran).2,Slice.render,ByteBank.write,if_neg (by omega)]

theorem accounted (x : Slice) : Accounts x (function x (program x.mode)) :=
  covers x (correct x)

variable [DecidableEq K]

theorem lower (paid : Accounts x b) (right : Implements b (contract x))
    (legal : (contract x).pre s) (hostile : hard x s) (ran : b.returns s t ops)
    {period : Nat} {schedule : Train Port}
    (ok : Repeats supply ((clock K).lower ops) period schedule) :
    schedule.length*x.units ≤ period*2 :=
  ok.capacity .write _ _ (fun _ => Nat.le_refl _)
    fun _ h => Nat.le_trans (mandatory paid right legal hostile ran) (written _ (ok.copies _ h))

/-- Even granting a transaction an arbitrary set of sixteen bytes
    cannot save more than one store per call. -/
theorem loose (right : Implements b (contract x))
    (legal : (contract x).pre s)
    (hostile : Dirty x.d (x.n*x.mode.dst) s.data (x.render s.data x.n))
    (ran : b.returns s t ops) (paid : Written s.data t.data 16 Op.writes ops)
    {period : Nat} {schedule : Train Port}
    (ok : Repeats supply ((clock K).lower ops) period schedule) :
    schedule.length*((x.n*x.mode.dst+15)/16) ≤ period*2 ∧
      x.units ≤ (x.n*x.mode.dst+15)/16 + 1 := by
  rw [(right.result legal ran).2] at paid
  have h := Dirty.flat hostile paid
  refine ⟨ok.capacity .write _ _ (fun _ => Nat.le_refl _) ?_,by unfold Slice.units; omega⟩
  intro p hp
  exact Nat.le_trans (by omega) (written _ (ok.copies p hp))

end Accelerando.Widen
