import Accelerando.Results.Bitset.Frontier
import Accelerando.Schedule.Exclude

namespace Accelerando.Bitset
open Joint Palette V3

private def neonCut : Refutation V3.Unit :=
  .pull 6 (.pull 7 (.pull 4 (.pull 5
    (.cut [⟨.load,0,1⟩] [1,1,1,1,0,0,0,0,0]))))

private def mixedCut : Refutation V3.Unit :=
  .propagate (.propagate (.cut [] [0,0,0,0,0,0,0,1,0,0]))

def latencyOf : Kernel → Nat
  | .scalar | .split => 7
  | .mixed => 10
  | .neon | .stock => 11

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem blocked {k : Kernel} (which : k = .mixed ∨ k = .neon ∨ k = .stock) :
    (if k = .mixed then mixedCut else neonCut).verify (backend .openPipe).supply
      ((backend .openPipe).model.lower k.trace)
      (boxes ((backend .openPipe).model.lower k.trace) (latencyOf k - 1)) := by
  rcases which with rfl | rfl | rfl <;> decide +kernel

theorem latencyOf.floor (k : Kernel) {p : Issue} {d : Nat}
    (hit : (V3.clock p).clock.meets k.trace d) : latencyOf k ≤ d := by
  have inc : (V3.clock p).Refines (V3.clock .openPipe) := by
    cases p with
    | openPipe => exact Model.relax rfl (fun _ _ => Nat.le_refl _)
    | pairs => exact pairs_open
    | ports => exact ports_pairs.trans pairs_open
  have fit := (inc.trans (erase _)).latency _ _ hit
  by_cases slow : k = .mixed ∨ k = .neon ∨ k = .stock
  · apply Nat.le_of_not_lt
    intro short
    obtain ⟨plan,ok,_,done⟩ := fit
    exact Refutation.excludes (blocked slow) ok fun s mem =>
      Nat.le_trans (done s mem) (by omega)
  have small : latencyOf k = 7 := by cases k <;> simp_all [latencyOf]
  rw [small]
  obtain ⟨t,tr,ran⟩ := (k.correct.total _ (experiment.legal full)).2
  rw [k.correct.only (experiment.legal full) ran] at ran
  exact latency k.admitted k.correct.toImplements ran fit

def forecast : Issue → Kernel → Point
  | .openPipe, .scalar => free
  | .ports, .split => scalar
  | _, .scalar => scalar
  | _, .split => split
  | _, .mixed => mixed
  | _, .stock => Witness.stock.point
  | _, .neon => Witness.neon.point

private theorem canSplit : (V3.clock .ports).attains Kernel.split.trace scalar := by
  have joint : Repeats (V3.clock .ports).supply ((V3.clock .ports).lower Kernel.split.trace)
      2 [Witness.split.single] := by decide +kernel
  exact ⟨⟨_,joint.copies _ List.mem_cons_self,trivial,Witness.split.single_ok.2⟩,
    _,rfl,joint⟩

theorem forecast.fits (p : Issue) (k : Kernel) :
    (V3.clock p).attains k.trace (forecast p k) := by
  have upper : (V3.clock .ports).Refines (V3.clock p) := by
    cases p with
    | openPipe => exact ports_pairs.trans pairs_open
    | pairs => exact ports_pairs
    | ports => exact Model.relax rfl (fun _ _ => Nat.le_refl _)
  cases k with
  | scalar =>
    cases p with
    | openPipe => exact Witness.relaxed.achieved
    | pairs | ports => exact upper.attains Witness.scalar.achieved
  | split =>
    cases p with
    | openPipe => exact pairs_open.attains Witness.split.achieved
    | pairs => exact Witness.split.achieved
    | ports => exact canSplit
  | stock => cases p <;> exact upper.attains Witness.stock.achieved
  | neon => cases p <;> exact upper.attains Witness.neon.achieved
  | mixed => cases p <;> exact upper.attains Witness.mixed.achieved

private def profile : Kernel → Nat × Nat × Nat
  | .scalar => (4,2,4)
  | .split => (5,2,3)
  | .mixed => (4,2,2)
  | .neon | .stock => (4,2,0)

private theorem usage (k : Kernel) :
    (work loads k.trace,work stores k.trace,work pairs k.trace) = profile k := by
  cases k <;> decide +kernel

theorem forecast.floor (p : Issue) (k : Kernel) (z : Point)
    (hit : (V3.clock p).attains k.trace z) : (forecast p k).dominates z := by
  have delay := latencyOf.floor k hit.1
  obtain ⟨_,batch,len,ok⟩ := (erase p).attains hit
  obtain ⟨_,addr,pr,res⟩ := limits ok
  have use := usage k
  have ⟨r,w,x⟩ : work loads k.trace = (profile k).1 ∧
      work stores k.trace = (profile k).2.1 ∧ work pairs k.trace = (profile k).2.2 :=
    ⟨congrArg Prod.fst use,congrArg (fun u => u.2.1) use,congrArg (fun u => u.2.2) use⟩
  rw [len,r,w] at addr
  rw [len,x] at pr
  rw [len,r,x] at res
  cases p <;> cases k <;>
    simp [Point.dominates,forecast,free,scalar,mixed,split,Witness.point,latencyOf,rate,
      profile] at addr pr res delay ⊢ <;> omega

end Accelerando.Bitset
