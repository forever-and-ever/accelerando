import Accelerando.Results.Widen.Limit
import Accelerando.Results.Widen.Queue
import Accelerando.Schedule.Duel

namespace Accelerando.Widen
open Joint V3.Conveyor
open AArch64.Tile (Entry)

structure Certificate (x : Slice) (img : List AArch64.Extend.Insn) (code : List Nat) : Prop where
  correct : Uniform (interpret x img code) (contract x) (path x.turns x.rest)
  admitted : Accounts x (interpret x img code)
  attained : Repeats supply (work x) x.units (train x)
  copies : (train x).length = 2
  nonempty : ∀ m, (contract x).pre (x.arms m)
  opponent : ∀ s, (contract x).pre s → ∃ v, (contract x).pre v ∧ v.regs = s.regs ∧
    (∀ j, j < x.d ∨ x.d+x.n*x.mode.dst ≤ j → v.data j = s.data j) ∧ hard x v
  minimum : ∀ {K : Type} [DecidableEq K] {b : Behavior Entry (List (Op K))}
    {s t : Entry} {ops : List (Op K)}, Accounts x b → Implements b (contract x) →
    (contract x).pre s → hard x s → b.returns s t ops →
    ∀ {period : Nat} {schedule : Train Port},
      Repeats supply ((clock K).lower ops) period schedule → schedule.length*x.units ≤ period*2

theorem certify (x : Slice) {img : List AArch64.Extend.Insn} {code : List Nat}
    (ok : Uniform (interpret x img code) (contract x) (path x.turns x.rest)) :
    Certificate x img code := by
  refine ⟨ok,covers x ok,repeats x,rfl,x.entry,?_,fun paid right legal hostile ran =>
    lower paid right legal hostile ran⟩
  intro s legal
  obtain ⟨v,a,b,c,d⟩ := x.dirty s legal
  exact ⟨v,a,b,c,d.marked (by decide)⟩

abbrev Frontier (x : Slice) := Certificate x (image x.mode)

theorem optimal (x : Slice) : Frontier x (program x.mode) := certify x (correct x)

/-- Rivals need not repeat even when public requests coincide. The
    only time enforced across calls is the common release calendar. -/
structure Trial (K : Type) where
  request : Request
  code : Behavior Entry (List (Op K))
  admitted : Accounts request.slice code
  correct : Implements code (contract request.slice)
  input : Entry
  output : Entry
  ops : List (Op K)
  legal : (contract request.slice).pre input
  hostile : hard request.slice input
  ran : code.returns input output ops
  plan : Plan Port
  release : Service.From request.tick plan

variable {K : Type} [DecidableEq K] {xs : List (Trial K)} {d : Nat}

def Trial.jobs (y : Trial K) := (clock K).lower y.ops

theorem contest (order : Service.Ordered Request.tick (xs.map Trial.request))
    (ok : Batch supply Trial.jobs Trial.plan xs d) :
    line.Contest Request.tick 0 (xs.map Trial.request) d := by
  refine Service.Stage.duel valid .write Trial.request ok (fun _ => Nat.le_refl _) order
    (fun y _ => y.release) (fun y _ => clear y.ops) ?_
  intro y hy
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 26) y.request.slice.large,
    Nat.le_trans (mandatory y.admitted y.correct y.legal y.hostile y.ran)
      (written _ (ok.localFit y hy))⟩

theorem limit (order : Service.Ordered Request.tick (xs.map Trial.request))
    (ok : Batch supply Trial.jobs Trial.plan xs d) : frontier (xs.map Trial.request) ≤ d :=
  (contest order ok).lower

/-- Relative to the release of the indicated request, not tick zero. -/
theorem tenth (order : Service.Ordered Request.tick (xs.map Trial.request))
    (ok : Batch supply Trial.jobs Trial.plan xs d) {x : Request} (mem : x ∈ xs.map Trial.request)
    (long : 219 ≤ x.slice.units) :
    10*(frontier (xs.map Trial.request) + 11 - x.tick) ≤ 11*(d-x.tick) := by
  apply (contest order ok).tenth mem
  change 10*(11-0) ≤ pressure x.slice.units 2 + 0
  unfold pressure
  omega

end Accelerando.Widen
