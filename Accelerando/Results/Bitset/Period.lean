import Accelerando.Results.Bitset.Surface
import Accelerando.Schedule.Slack

namespace Accelerando.Bitset.Spatial
open Joint Palette V3 V3.Packets

inductive Body where
  | scalar | paired
  deriving DecidableEq, Repr

namespace Body

def kernel : Body → Kernel
  | .scalar => .scalar
  | .paired => .stock

def per (p : Phase) : Body → Nat
  | .scalar => cycle p
  | .paired => (tier p).period

def copies (p : Phase) : Body → Nat
  | .scalar => 1
  | .paired => (tier p).calls

def stream (p : Phase) : Body → List Assignment
  | .scalar => scalarTrain p
  | .paired => stockTrain p

def plan (p : Phase) (b : Body) : Train V3.Unit :=
  batch ((machine .ports p).lower (track b.kernel)) (stream p b)

def inner (b : Body) : Track :=
  let tr := track b.kernel
  {tr with ops := tr.ops.dropLast}

theorem readback (b : Body) :
    work loads b.inner.ops = 4 ∧ (b = .scalar → work pairs b.inner.ops = 4) ∧
    ∀ x ∈ tags, x ∈ Packet.labels (bookings b.inner) := by
  cases b <;> decide +kernel

/-- Omit returns, loop controls and inter-call dispatch order from the
    lower side. The body still demands all the colors. -/
theorem minimum (p : Phase) (b : Body) {t : Nat} {ps : Train V3.Unit}
    (h : Repeats (machine .ports p).supply ((machine .ports p).lower b.inner) t ps) :
    per p b * ps.length ≤ t * copies p b := by
  obtain ⟨other,len,repeated⟩ := (strip .ports (color p)).train b.inner t ps h
  obtain ⟨load,_,results⟩ := memory repeated
  obtain ⟨count,packed,tagsPaid⟩ := b.readback
  rw [count,len] at load results
  have limit (n : Nat) (hot : busy p n) : n * ps.length ≤ t := by
    obtain ⟨idx,_,le⟩ := List.any_eq_true.mp hot
    have holds : ps.length * Packet.tally (color p) (.bank idx) tags ≤ t * 1 :=
      Packet.capacity (by decide +kernel : tags.Nodup) (fun _ mem => tagsPaid _ mem)
        (.bank idx) 1 (m := Packets.base .ports) (color := color p)
        (bills := bookings) (t := b.inner) (fun _ => Nat.le_refl _) h
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (of_decide_eq_true le)) (by simpa using holds)
  cases b with
  | scalar =>
    rw [packed rfl] at results
    by_cases jam : busy p 3
    · simpa [per,copies,cycle,tier,jam] using limit 3 jam
    change ps.length * (4 + 4) ≤ t * 4 at results
    by_cases touch : busy p 2 <;> simp [per,copies,cycle,tier,jam,touch] <;> omega
  | paired =>
    by_cases jam : busy p 3
    · simpa [per,copies,tier,jam,Class.period,Class.calls] using limit 3 jam
    by_cases touch : busy p 2
    · simpa [per,copies,tier,jam,touch,Class.period,Class.calls] using limit 2 touch
    simpa [per,copies,tier,jam,touch,Class.period,Class.calls,Nat.mul_comm] using load

def tailJobs : List (Job V3.Unit) :=
  [{routes := [dispatch .integer]},
   {routes := [dispatch .choice],needs := [{source := 0,anchor := .start}]},
   {routes := routes .integer, needs := [{source := 0,anchor := .start},{source := 2,back := 1}]},
   {routes := routes .choice, needs := [{source := 1,anchor := .start},{source := 2}]}]

def tail (period : Nat) :=
  assign tailJobs [(period-1,0),(period-1,0),(period-1,1),(period,0)]

def queue (train : Train V3.Unit) :=
  train.flatten.filterMap fun s =>
    if s.route.uses.any (·.unit == .dispatch) then some s.start else none

def reserve (p : Phase) (b : Body) :=
  let ps := plan p b
  let times := queue ps
  let t := per p b
  let w := Workload.periodic t
  times.Pairwise (· ≤ ·) ∧ (∀ i ∈ times, i < t) ∧
    headroom (machine .ports p).supply (footprint w ps.flatten) (footprint w (tail t))

instance {p : Phase} {b : Body} : Decidable (reserve p b) := by unfold reserve; infer_instance

theorem core (p : Phase) (b : Body) :
    (plan p b).length = copies p b ∧
    Repeats (machine .ports p).supply ((machine .ports p).lower (track b.kernel))
      (per p b) (plan p b) := by
  have both := certified p.1 p.2
  constructor
  · unfold plan batch
    rw [List.length_map]
    cases b
    · exact both.1.2.2.1
    exact both.2.2.2.1
  cases b
  · exact both.1.2.2.2
  exact both.2.2.2.2

theorem control (p : Phase) (b : Body) :
    12 % copies p b = 0 ∧
    Legal (machine .ports p).supply (.periodic (per p b)) tailJobs (tail (per p b)) := by
  change 12 % copies p b = 0 ∧ Legal (Packets.core .ports).supply _ _ _
  cases b <;> unfold per copies <;> try unfold cycle
  all_goals cases tier p <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem slots : ∀ a b : Fin 8, reserve (a,b) .scalar ∧ reserve (a,b) .paired := by
  repeat refine Fin.forall_fin_succ.mpr ⟨by decide +kernel, ?_⟩
  exact fun i => Fin.elim0 i

theorem head (p : Phase) (b : Body) : reserve p b := by
  cases b
  · exact (slots p.1 p.2).1
  exact (slots p.1 p.2).2

/-- The controller fits even if used once per template rather than
    once per twelve outputs. The actual code consumes a sublist. -/
theorem allowance (p : Phase) (b : Body) (n : Nat) {draws : List (Draw V3.Unit)}
    (thinning : draws.Sublist (tile (per p b) n
      (footprint .single ((plan p b).flatten ++ tail (per p b))))) :
    Fits (machine .ports p).supply draws :=
  (core p b).2.allowance _ (head p b).2.2 (fun _ _ => rfl) n thinning

end Body
end Accelerando.Bitset.Spatial
