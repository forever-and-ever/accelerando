import Accelerando.Results.Falx.Saturated

namespace Accelerando.Falx
open Widen (Slice contract)
open AArch64.Scalable
open AArch64.Tile (Entry)
open AArch64.Stencil (Reg)
open Joint Joint.Scoreboard V3.Conveyor

variable {T : Type} {l : Length} (x : Slice) (f : Fabric l) {k t : Nat}

/-- Only the endpoint and the bill matter. Every legal schedule
    must account for changed sectors, including on alternate routes. -/
def Accounts (lower : T → List (Job Port)) (b : Behavior Entry T) :=
  ∀ s u tr, (contract x).pre s → b.returns s u tr → ∀ a, Legal supply .single (lower tr) a →
    Written (sector 16 s.data) (sector 16 u.data) 1 (fun e => f.width * meter .write e) a

def hostile := x.arms (x.poison fun _ => 0)

theorem legal : (contract x).pre (hostile x) := x.entry _

def lowerWitness := (Ribbon.clock f.depth f.live Reg).lower

theorem admitted (h : Fit x l k t) :
    Accounts x f (lowerWitness f) (function x l k (program x.mode k)) := by
  intro s u tr allowed ran a ok
  have best := correct x l h
  cases best.only allowed ran
  have fee := debit (code:=f.code x.mode k t) ok .write
  apply Written.frame (b:=x.d) (n:=x.n*x.mode.dst) _ (by decide)
    (by rw [x.charged,f.charged h,demand_mul]; exact Nat.mul_le_mul_left _ fee)
  intro j outside
  rw [(best.result allowed ran).2,Slice.render,ByteBank.write,if_neg (by omega)]

def Rival (tasks : List (Job Port)) :=
  ∃ (T : Type) (bill : T → List (Job Port)) (b : Behavior Entry T),
    Accounts x f bill b ∧ Implements b (contract x) ∧
      ∃ u tr, b.returns (hostile x) u tr ∧ bill tr = tasks

theorem mandatory {tasks : List (Job Port)} (h : Rival x f tasks) (a : Plan Port)
    (ok : Legal supply .single tasks a) : x.units ≤ f.width * demand (meter .write) a := by
  obtain ⟨T,bill,b,paid,right,u,tr,ran,rfl⟩ := h
  have covered := paid _ _ _ (legal x) ran a ok
  rw [(right.result (legal x) ran).2] at covered
  rw [← x.charged,← demand_mul]
  exact Marked.work ((x.hostile _).marked (by decide)) covered

structure Certificate (k t : Nat) (bytes : List Nat) : Prop where
  correct : Uniform (function x l k bytes) (contract x) ((trace x.mode k t).map Insn.op)
  admitted : Accounts x f (lowerWitness f) (function x l k bytes)
  eligible : Rival x f (jobs (f.code x.mode k t))
  period : x.units = (2*f.width)*cost k t f.depth
  attained : Repeats supply (jobs (f.code x.mode k t)) (cost k t f.depth) [plan (f.witness k t)]
  excludes : ∀ {tasks d ps}, Rival x f tasks → Repeats supply tasks d ps →
      ps.length * cost k t f.depth ≤ d

/-- The same bytes for every factorization and every vector length.
    Rivals may specialize independently at every point. -/
theorem optimal (h : Fit x l k t) : Certificate x f k t (program x.mode k) := by
  have best := correct x l h
  have priced := admitted x f h
  have ticket := f.fits x.mode k t h.trips
  refine ⟨best,priced,?_,?_,ticket.attained,?_⟩
  · obtain ⟨u,tr,ran⟩ := (best.total _ (legal x)).2
    cases best.only (legal x) ran
    exact ⟨_,_,_,priced,best.toImplements,u,_,ran,rfl⟩
  · rw [f.charged h,ticket.tight]; ac_rfl
  intro tasks d ps good fits
  apply ticket.excludes fits
  intro a ok
  apply Nat.le_of_mul_le_mul_left _ f.positive
  rw [← f.charged h]
  exact mandatory x f good a ok

end Accelerando.Falx
