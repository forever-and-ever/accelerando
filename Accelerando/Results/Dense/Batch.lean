import Accelerando.Results.Dense.Armed
import Accelerando.Schedule.Batch

namespace Accelerando.Dense.Fork
open AArch64.Block V3.Weave Joint

structure Request where
  op : Logic
  panels : Nat
  positive : 0 < panels
  small : panels < 65536

def Request.spec (x : Request) := contract (512*x.panels) (eval x.op)

/-- The list can vary even the code and calling state at every position.
    Coverage and termination for every conforming entry are in correct. -/
structure Invocation extends Request where
  binary : List Nat
  checked : Checked op panels binary
  initial : Entry
  last : Entry
  trace : Stream Label
  legal : toRequest.spec.pre initial
  ran : (route binary).returns initial last trace

def admitCall (x : Invocation) :=
  ticket (order x.binary x.initial.regs) (phase x.initial.regs) x.panels

theorem mixed (xs : List Invocation) :
    Batch supply (fun x : Nat × Invocation => (model Label).lower x.2.trace)
      (Rail.placedAt admitCall) (Rail.number admitCall 0 xs)
      ((64*demand (fun x => x.panels) xs + 2)/3 + 38) := by
  have sequence (x : Invocation) : (order x.binary x.initial.regs).Perm sweep :=
    (x.checked.2 (select x.initial.regs)).2.1
  apply Rail.Valid.batch (jobs := fun x => (model Label).lower x.trace)
    admitCall guaranteed (by decide) (fun x => honored (sequence x) _ x.positive)
  · intro x a
    rw [emitted x.checked x.positive x.small x.legal.2 x.ran]
    exact (delay (sequence x) (phase x.initial.regs) x.panels a).sound.placed
  intro x a endIndex s hs
  have finish := (delay (sequence x) (phase x.initial.regs) x.panels a).ends s hs
  have count : Rail.volume (xs.map admitCall) = demand (fun x => x.panels) xs := by
    simp only [Rail.volume,demand,List.map_map,Function.comp_def,admitCall,ticket]
  rw [count] at endIndex
  change a + x.panels ≤ _ at endIndex
  unfold response beginAt at finish
  omega

structure Rival extends Request where
  program : Behavior Entry (Stream Label)
  included : admits op small program
  implements : Implements program toRequest.spec

def trialJobs (hard : Rival → Stream Label) (x : Rival × Plan V3.Unit) :=
  (model Label).lower (hard x.1)

/-- Pick the hard paths before the scheduler chooses a batch,
    interleaving, unroll factor or duration. No periodicity premise. -/
theorem limit :
    ∃ hard : Rival → Stream Label, (∀ q : Rival, q.program.Run q.toRequest.spec (hard q)) ∧
      ∀ xs : List (Rival × Plan V3.Unit), 0 < xs.length → ∀ d,
      Batch supply (trialJobs hard) Prod.snd xs d →
      (64*demand (fun x => x.1.panels) xs+2)/3 + 3 ≤ d := by
  have select (q : Rival) := bottleneck (pivot q.op) q.included q.implements
  let choose := fun q => Classical.choose (select q)
  have spec (q : Rival) := Classical.choose_spec (select q)
  refine ⟨choose,fun q => (spec q).1,?_⟩
  intro xs busy d ok
  have bound := ok.cut .load 3 3 (fun x => 64*x.1.panels) (fun _ => Nat.le_refl _)
    (fun x _ => tail (choose x.1)) (fun x _ => (spec x.1).2 x.2)
  have mass (ys : List (Rival × Plan V3.Unit)) :
      demand (fun x => 64*x.1.panels) ys = 64*demand (fun x => x.1.panels) ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [demand,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
      rw [ih]
  rw [mass] at bound
  have nz : 0 < demand (fun x => x.1.panels) xs := by
    cases xs with
    | nil => contradiction
    | cons x xs => exact Nat.add_pos_left x.1.positive _
  omega

end Accelerando.Dense.Fork
