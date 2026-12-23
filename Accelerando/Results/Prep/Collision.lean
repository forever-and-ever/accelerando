import Accelerando.Results.Prep.Optimal
import Accelerando.Results.Prep.Padding

namespace Accelerando.Prep
open AArch64.Shove

/-- Keep every operand except store displacement, including the
    branch displacement, shift amount, and register choices. -/
def kind : Insn → Insn
  | .str a n _ => .str a n 0
  | .stp a b n _ => .stp a b n 0
  | i => i

abbrev fast := kernel 2 0x55
abbrev slow := kernel 2 0xc6

theorem counts : (fast.trace.map kind).Perm (slow.trace.map kind) := by
  have body : (fast.lap.map kind).Perm (slow.lap.map kind) := by decide +kernel
  have reps (n : Nat) : ((List.replicate n fast.lap).flatten.map kind).Perm
      ((List.replicate n slow.lap).flatten.map kind) := by
    induction n with
    | zero => exact List.Perm.nil
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons,
        List.map_append,List.map_append]
      exact body.append ih
  rw [Kernel.trace,Kernel.trace,List.map_append,List.map_append,List.map_append,List.map_append]
  exact ((reps 32).cons _).append_right _

theorem dimensions :
    (bytes fast.image).length = 156 ∧ (bytes slow.image).length = 156 ∧
    fast.trace.length = 1186 ∧ slow.trace.length = 1186 := by
  have length (k : Kernel) : k.trace.length = 2 + k.trips*k.lap.length := by
    simp [Kernel.trace,Kernel.front,List.length_flatten,List.sum_replicate_nat]
    <;> omega
  rw [length,length]
  decide +kernel

/-- The observation is a parameter, never an axiom of the machine.
    A downstream scheduler may use the entire normalized DAG and
    *any* order-insensitive statistic on the instructions above. -/
theorem indistinguishable {F : Type} (extract : List Insn → F)
    (symmetric : ∀ a b : List Insn, a.Perm b → extract a = extract b)
    (estimate : List Pipeline.Micro → F → Nat)
    {p q lo hi scale : Nat} (gap : p*p*lo < q*q*hi) (positive : 0 < scale) :
    ¬ (Validation.Fits p q (estimate (price fast.trace) (extract (fast.trace.map kind))) (scale*lo) ∧
        Validation.Fits p q (estimate (price slow.trace) (extract (slow.trace.map kind))) (scale*hi)) := by
  rw [symmetric _ _ counts,normalized,normalized]
  exact Validation.incompatible gap positive _

/-- A pair of equally long windows. Values come from the native TSVs.
    Event order in the machine is not inferred from timings. -/
structure Comparison where
  fastCycles : Nat
  slowCycles : Nat
  fastTime : Nat
  slowTime : Nat

def Comparison.gap (c : Comparison) :=
  126*c.fastCycles < 100*c.slowCycles ∧ 126*c.fastTime < 100*c.slowTime ∧
    114*114*c.fastCycles < 100*100*c.slowCycles

instance (c : Comparison) : Decidable c.gap := by unfold Comparison.gap; infer_instance

/-- In the cut panel the fast body has more instructions. These are
    retrospective obstructions, not the protocol's decision thresholds. -/
def Comparison.inversion (c : Comparison) :=
  107*107*c.fastCycles < 100*100*c.slowCycles ∧
  107*107*c.fastTime < 100*100*c.slowTime

instance (c : Comparison) : Decidable c.inversion := by
  unfold Comparison.inversion
  infer_instance

theorem Comparison.noMonotone {c : Comparison} (hit : c.inversion)
    {d old padded : Nat} (den : 0 < d) (order : old ≤ padded) :
    ¬ (Validation.Fits 107 100 padded (d*c.fastCycles) ∧
        Validation.Fits 107 100 old (d*c.slowCycles)) ∧
    ¬ (Validation.Fits 107 100 padded (d*c.fastTime) ∧
        Validation.Fits 107 100 old (d*c.slowTime)) :=
  ⟨Validation.reversal hit.1 den order,Validation.reversal hit.2 den order⟩

/-- In particular, no monotone estimator of the ordered instruction
    trace with the loop branch relocated can fit these cycle totals. -/
theorem paddedMiss {c : Comparison} (hit : c.inversion)
    (estimate : List Insn → Nat) (mono : Respects List.Sublist estimate)
    {form d : Nat} (h : form < 3) (den : 0 < d) :
    ¬ (Validation.Fits 107 100 (estimate ((Padding.trace form).map Padding.relocate))
        (d*c.fastCycles) ∧
      Validation.Fits 107 100 (estimate (Padding.trace 0)) (d*c.slowCycles)) :=
  (Comparison.noMonotone hit den (mono (Padding.insertion form h))).1

/-- Match the same normalized program and even any symmetric valuation
    of its instruction list. An arbitrary rational estimator cannot
    fit both sets of measured cycles within 1.14×. -/
theorem mismatch {samples : List Comparison} (verified : ∀ c ∈ samples, c.gap)
    {c : Comparison} (mem : c ∈ samples)
    {F : Type} (extract : List Insn → F)
    (symmetric : ∀ a b : List Insn, a.Perm b → extract a = extract b)
    (estimate : List Pipeline.Micro → F → Nat) {scale : Nat} (positive : 0 < scale) :
    ¬ (Validation.Fits 114 100 (estimate (price fast.trace) (extract (fast.trace.map kind)))
         (scale*c.fastCycles) ∧
       Validation.Fits 114 100 (estimate (price slow.trace) (extract (slow.trace.map kind)))
         (scale*c.slowCycles)) :=
  indistinguishable extract symmetric estimate (verified c mem).2.2 positive

end Accelerando.Prep
