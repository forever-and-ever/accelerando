import Accelerando.Results.Prep.Function
import Accelerando.Results.Prep.Charge
import Accelerando.Validation.Collision

namespace Accelerando.Prep
open Joint AArch64.Shove V3.Conveyor
open AArch64.Tile (Entry)
open AArch64.Stencil (Reg)
open Pipeline (ops press line)

/-- Match the lap, including all flag and address dependencies,
    before lifting it to arbitrarily long instruction streams. -/
theorem normalized (mask : Nat) :
    price (kernel 2 mask).trace = ops := by
  rw [split_blind]
  have lap (n : Nat) :
      price (List.replicate n (kernel 2 0).lap).flatten =
      (Scoreboard.switches 2 n).flatMap Pipeline.row := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatten_cons,price_append,ih]
      unfold Scoreboard.switches
      rw [List.replicate_succ (n:=n),List.flatten_cons,List.flatMap_append]
      rfl
  rw [Kernel.trace,price_append,price_append,lap]
  rfl

def run (t : Tract) (mask : Nat) (code : List Nat) :=
  (decoder t.rights).routine price (kernel 2 mask).image code

/-- Universal over legal memory contents and caller state. A joint
    schedule for the returned path and a cut for every projected
    opponent, including a hard instance at every legal placement. -/
structure Certificate (t : Tract) (mask : Nat) (code : List Nat) : Prop where
  linked : code = bytes (kernel 2 mask).image
  function : Uniform (run t mask code) (contract t) ops
  admitted : Accounts t (run t mask code)
  ready : ∀ m, (contract t).pre (t.entry m)
  hostile : ∀ s, (contract t).pre s → ∃ u, (contract t).pre u ∧ u.regs = s.regs ∧
      (∀ j, j < t.d ∨ t.d+8192 ≤ j → u.data j = s.data j) ∧ hard t u
  launch : ∀ xs, Batch supply (fun _ => (clock Reg).lower ops) line.atSlot
    (line.bookings id xs) (line.target id xs + 9)
  tight : Slope press.Runs (press.Rival .write 512) 256 1 9 0
  enter : ∀ {K : Type} [DecidableEq K] {xs : List (Trial K)} {d : Nat},
    Batch supply Trial.jobs Trial.plan xs d → press.Rival .write 512 xs.length d

theorem certify (t : Tract) {mask : Nat} (small : mask < 256) :
    Certificate t mask (bytes (kernel 2 mask).image) := by
  have proof := correct small t price
  rw [normalized] at proof
  refine ⟨rfl,proof,covers proof,t.ready,?_,Pipeline.attained,Pipeline.optimal,paid⟩
  intro s ok
  obtain ⟨u,leg,regs,frame,changed⟩ := t.adversary s ok
  exact ⟨u,leg,regs,frame,changed.marked (by decide)⟩

theorem optimal (t : Tract) : Certificate t 0 prep64 :=
  linked ▸ certify t (by decide : 0 < 256)

/-- Every admitted implementation can be run on an input forcing
    512 payments. No dependence on the implementation's branch choices. -/
theorem unavoidable (t : Tract) {K : Type} (f : Behavior Entry (List (Op K)))
    (acc : Accounts t f) (right : Implements f (contract t)) (s : Entry)
    (legal : (contract t).pre s) :
    ∃ v, (contract t).pre v ∧ hard t v ∧ f.Total v ∧
      ∀ u z, f.returns v u z → 512 ≤ demand Op.writes z := by
  obtain ⟨v,leg,_,_,forced⟩ := (optimal t).hostile s legal
  exact ⟨v,leg,forced,right.total _ leg,fun _ _ ran => mandatory acc right leg forced ran⟩

/-- A faster sustained rate, even on a subsequence of adversarial
    batches and with an arbitrary constant start-up credit, is impossible. -/
theorem excludes (a b k : Nat)
    (win : ∀ n, ∃ (K : Type) (inst : DecidableEq K) (xs : List (Trial K)) (d : Nat),
      n ≤ xs.length ∧ Batch supply (@Trial.jobs K inst) Trial.plan xs d ∧ d*b ≤ xs.length*a + k) :
    256*b ≤ a := by
  have h := Pipeline.optimal.excludes a b k
  rw [Nat.one_mul] at h
  apply h
  intro n
  obtain ⟨K,inst,xs,d,long,fit,cheap⟩ := win n
  exact ⟨_,_,long,paid fit,cheap⟩

/-- The measured totals are external inputs. If their ratio exceeds
    the squared tolerance, no later estimator using only this trace
    can meet both observations, even with arbitrary rational prices. -/
theorem blind {t : Tract} {mask mask' : Nat} {a b : List Nat}
    (left : Certificate t mask a) (right : Certificate t mask' b)
    {s u v w : Entry} {x y} (valid : (contract t).pre s) (legal : (contract t).pre u)
    (one : (run t mask a).returns s v x) (two : (run t mask' b).returns u w y)
    (estimate : List Pipeline.Micro → Nat)
    {p q lo hi scale : Nat} (gap : p*p*lo < q*q*hi) (positive : 0 < scale) :
    ¬ (Validation.Fits p q (estimate x) (scale*lo) ∧
       Validation.Fits p q (estimate y) (scale*hi)) := by
  rw [left.function.only valid one,right.function.only legal two]
  exact Validation.incompatible gap positive _

end Accelerando.Prep
