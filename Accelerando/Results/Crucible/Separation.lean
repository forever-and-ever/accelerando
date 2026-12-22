import Accelerando.Results.Crucible.Premium

namespace Accelerando.Crucible
open Joint V3.Conveyor
open Widen (contract)
open AArch64.Extend
open AArch64.Stencil (initial)

def retired (ops : List (Stamped AArch64.Stencil.Reg)) :=
  (2*ops.length + demand Stamped.single ops - demand Stamped.writes ops)/2

private theorem halves (xs : List Insn) :
    2*(enrich xs).length + demand Stamped.single (enrich xs) =
      2*xs.length + demand Stamped.writes (enrich xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have one : 2*(tag i).length + demand Stamped.single (tag i) =
        2 + demand Stamped.writes (tag i) := by
      cases i <;> rfl
    rw [show enrich (i::xs) = tag i ++ enrich xs from rfl]
    simp only [List.length_append,List.length_cons,demand,List.map_append,List.sum_append] at one ih ⊢
    omega

theorem count (xs : List Insn) : retired (enrich xs) = xs.length := by
  rw [retired,halves]
  omega

variable (r : Request)

theorem leanCount : retired r.path = 10+(13*r.g+3)*r.t := by
  rw [Request.path,through,count,executed]

theorem splitCount : retired (Split.path r) = 10+(17*r.g+3)*r.t := by
  have h := halves (trace Widen.canonical r.g r.t)
  rw [executed] at h
  change 2*(through _ _).length + demand Stamped.single (through _ _) =
    _ + demand Stamped.writes (through _ _) at h
  rw [paired,writes,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm r.g] at h
  have a : demand Stamped.writes (Split.path r) = r.slice.units := by
    rw [Split.path,demand,List.map_map]
    exact (writes ..).trans r.fit.sectors.symm
  rw [retired,a,Split.solo,Split.path,List.length_map,Request.path,
    Nat.add_mul,Nat.mul_assoc,Nat.mul_comm r.g]
  omega

def nominal : Tariff := ⟨3,6,1,by decide,by decide⟩
def refill : Refill nominal.peak := Refill.constant (r:=16) (by decide) (by decide)
def paced : Refill (Split.raised nominal).peak :=
  Refill.constant (r:=16) (by decide) (by decide)

theorem lattice : Lattice refill paced 4 :=
  Lattice.constant _ _ _ (by decide) (by decide) (by decide) (by decide)

def fast (n d : Nat) :=
  line.Regulated supply (amounts nominal) refill Request.tick (stream r n) d
def slow (n d : Nat) :=
  line.Regulated supply (amounts (Split.raised nominal)) paced Request.tick (stream r n) d

theorem pairedRate :
    Slope (fast r) (fun n d => Nonempty (Offer nominal refill (stream r n) d))
      (9*r.slice.units) 16 162 17 := by
  rw [r.price,← Nat.mul_assoc,Nat.mul_comm (9*2)]
  exact sustained nominal r (by decide) (by decide)

theorem splitRate :
    Slope (slow r) (fun n d => Split.entry nominal refill (stream r n) d)
      (10*r.slice.units) 16 180 17 := by
  rw [r.price,← Nat.mul_assoc,Nat.mul_comm (10*2)]
  exact Split.sustained nominal r (by decide) (by decide) _ lattice

/-- Finite-batch separation, even against every legal rescheduling.
    No assumption of periodicity. -/
theorem race (n : Nat) :
    ∃ d, fast r n d ∧ ∀ k, Split.entry nominal refill (stream r n) k →
      16*d + n*r.slice.units ≤ 16*k + 179 := by
  obtain ⟨d,h,win⟩ := (pairedRate r).attain n
  refine ⟨_,h,?_⟩
  intro k legal
  have lose := (splitRate r).lower legal
  rw [← Nat.mul_assoc,Nat.mul_comm n, Nat.mul_assoc] at win lose
  omega

structure Duet (x : Request) (a b : List Nat) : Prop where
  optimal : Certificate x a
  same : Uniform (Split.call x.slice x.g b) (contract x.slice) (Split.path x)
  paid : Accounts x.slice (Split.call x.slice x.g b)
  equal : tickets (Split.path x) = tickets x.path
  tax : ∀ p, (fees p (Split.path x)).sum =
      (fees p x.path).sum + x.slice.units*p.single
  best : Slope (fast x) (fun n d => Nonempty (Offer nominal refill (stream x n) d))
    (9*x.slice.units) 16 162 17
  solo : Slope (slow x) (fun n d => Split.entry nominal refill (stream x n) d)
    (10*x.slice.units) 16 180 17

theorem duet : Duet r (program r.slice.mode r.g) (Split.code r.slice.mode r.g) :=
  ⟨optimal r,Split.correct r,Split.admitted r,Split.structural r,
   fun p => Split.price p r,pairedRate r,splitRate r⟩

end Accelerando.Crucible
